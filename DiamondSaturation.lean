import Std

/-!
# Induced saturation of a diamond and one isolated point

This standalone file uses Lean 4.32.1 and only its standard library.
The final section contains the minimum and the main theorem.
The full five-set predicate is Induced in the Poset section.
-/

/-! ## Base -/

/-!
Elementary finite sets and counting, using only Lean's standard library.
A set of elements of type α is represented by its membership predicate.
-/

namespace Saturation
open Classical
noncomputable section

macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

abbrev Set (α : Type) := α → Prop

variable {α β : Type}

def Included (A B : Set α) : Prop := ∀ ⦃x⦄, A x → B x
infix:50 " ⊑ " => Included

def Proper (A B : Set α) : Prop := A ⊑ B ∧ ¬ B ⊑ A
infix:50 " ⊏ " => Proper

def Incomp (A B : Set α) : Prop := ¬ A ⊑ B ∧ ¬ B ⊑ A
infix:50 " ⋈ " => Incomp

def Hits (A B : Set α) : Prop := ∃ x, A x ∧ B x

def compl (A : Set α) : Set α := fun x => ¬ A x
postfix:max "ᶜ" => compl

def meet (A B : Set α) : Set α := fun x => A x ∧ B x
infixl:74 " ∩ₛ " => meet

def join (A B : Set α) : Set α := fun x => A x ∨ B x
infixl:72 " ∪ₛ " => join

def diff (A B : Set α) : Set α := fun x => A x ∧ ¬ B x
infixl:74 " ∖ₛ " => diff

def full : Set α := fun _ => True
def empty : Set α := fun _ => False
def single (x : α) : Set α := fun y => y = x
def add (A : Set α) (x : α) : Set α := fun y => A y ∨ y = x

variable {A B C : Set α}

theorem setext (h : ∀ x, A x ↔ B x) : A = B := funext (fun x => propext (h x))

theorem refl (A : Set α) : A ⊑ A := fun _ h => h
theorem Included.trans (h : A ⊑ B) (g : B ⊑ C) : A ⊑ C := fun _ hx => g (h hx)
theorem Included.anti (h : A ⊑ B) (g : B ⊑ A) : A = B :=
  setext fun _ => ⟨fun hx => h hx, fun hx => g hx⟩
theorem Included.strict (h : A ⊑ B) (g : A ≠ B) : A ⊏ B := ⟨h, fun q => g (h.anti q)⟩
theorem Included.eq_or (h : A ⊑ B) : A = B ∨ A ⊏ B :=
  or_iff_not_imp_left.mpr h.strict
theorem Proper.ne (h : A ⊏ B) : A ≠ B := fun e => h.2 (e ▸ refl A)
theorem Proper.trans (h : A ⊏ B) (g : B ⊏ C) : A ⊏ C :=
  ⟨h.1.trans g.1, fun p => h.2 (g.1.trans p)⟩
theorem Incomp.symm (h : A ⋈ B) : B ⋈ A := ⟨h.2, h.1⟩
theorem Incomp.ne (h : A ⋈ B) : A ≠ B := fun e => h.1 (e ▸ refl A)
theorem Incomp.false_of (h : A ⋈ B) (g : A ⊑ B ∨ B ⊑ A) : False := g.elim h.1 h.2

theorem empty_sub (A : Set α) : empty ⊑ A := fun _ h => False.elim h
theorem sub_full (A : Set α) : A ⊑ full := fun _ _ => trivial
theorem meet_left (A B : Set α) : A ∩ₛ B ⊑ A := fun _ h => h.1
theorem meet_right (A B : Set α) : A ∩ₛ B ⊑ B := fun _ h => h.2
theorem Included.meet (h : A ⊑ B) (g : A ⊑ C) : A ⊑ B ∩ₛ C :=
  fun _ hx => ⟨h hx, g hx⟩
theorem diff_left (A B : Set α) : A ∖ₛ B ⊑ A := fun _ h => h.1
theorem exists_diff (h : ¬ A ⊑ B) : ∃ x, A x ∧ ¬ B x := by
  by_contra e
  exact h fun x hx => Classical.byContradiction fun hb => e ⟨x, hx, hb⟩
theorem not_sub {x : α} (h : A x) (k : ¬ B x) : ¬ A ⊑ B := fun g => k (g h)
theorem Hits.symm (h : Hits A B) : Hits B A :=
  let ⟨x, ha, hb⟩ := h
  ⟨x, hb, ha⟩
theorem Hits.mono (h : Hits A B) (g : A ⊑ C) : Hits C B :=
  let ⟨x, ha, hb⟩ := h
  ⟨x, g ha, hb⟩

@[simp] theorem compl_compl (A : Set α) : Aᶜᶜ = A :=
  setext fun _ => not_not
@[simp] theorem compl_empty : (empty : Set α)ᶜ = full := by
  apply setext
  simp [compl, empty, full]
@[simp] theorem compl_full : (full : Set α)ᶜ = empty := by
  apply setext
  simp [compl, empty, full]
theorem Included.flip (h : A ⊑ B) : Bᶜ ⊑ Aᶜ := fun _ p q => p (h q)
@[simp] theorem compl_sub : Aᶜ ⊑ Bᶜ ↔ B ⊑ A :=
  ⟨fun h => by simpa using h.flip, Included.flip⟩
@[simp] theorem compl_strict : Aᶜ ⊏ Bᶜ ↔ B ⊏ A := by simp [Proper]
@[simp] theorem compl_inc : Aᶜ ⋈ Bᶜ ↔ A ⋈ B := by simp [Incomp, and_comm]
theorem compl_inj {A B : Set α} (h : Aᶜ = Bᶜ) : A = B := by
  simpa using congrArg compl h
theorem hit_iff : Hits Aᶜ B ↔ ¬ B ⊑ A := by
  constructor
  · rintro ⟨x, hn, hx⟩
    exact not_sub hx hn
  · intro h
    obtain ⟨x, hx, hn⟩ := exists_diff h
    exact ⟨x, hn, hx⟩
theorem miss_iff : (¬ B ⊑ Aᶜ) ↔ Hits A B := by
  simpa using (hit_iff (A := Aᶜ) (B := B)).symm

/-! A finite enumeration is part of the data of a ground type. -/
class Listing (α : Type) where
  all : List α
  nodup : all.Nodup
  complete : ∀ x, x ∈ all

theorem nodup_fin (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero a ha
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (Fin.succ_inj.mp e)) ih

instance (n : Nat) : Listing (Fin n) where
  all := List.finRange n
  complete := List.mem_finRange
  nodup := nodup_fin n

private def powers : List α → List (Set α)
  | [] => [empty]
  | x :: xs => powers xs ++ (powers xs).map (fun A => add A x)

private theorem mem_powers (xs : List α) (A : Set α) (h : ∀ x, A x → x ∈ xs) :
    A ∈ powers xs := by
  induction xs generalizing A with
  | nil =>
    have g : A = empty := setext fun x => ⟨fun hx => by simpa using h x hx, False.elim⟩
    simp [g, powers]
  | cons x xs ih =>
    rw [powers, List.mem_append]
    by_cases hx : A x
    · right
      apply List.mem_map.mpr
      refine ⟨A ∖ₛ single x, ih _ ?_, ?_⟩
      · intro y hy
        exact (List.mem_cons.mp (h _ hy.1)).resolve_left hy.2
      · apply setext
        intro y
        change ((A y ∧ y ≠ x) ∨ y = x) ↔ A y
        grind
    · left
      refine ih _ ?_
      intro y hy
      exact (List.mem_cons.mp (h _ hy)).resolve_left fun e => hx (e ▸ hy)

private theorem exists_nodup (l : List α) :
    ∃ k : List α, k.Nodup ∧ ∀ x, x ∈ l → x ∈ k := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hn, hm⟩ := ih
    by_cases ha : a ∈ k
    · refine ⟨k, hn, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | g
      · exact ha
      · exact hm _ g
    · refine ⟨a :: k, List.nodup_cons.mpr ⟨ha, hn⟩, ?_⟩
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hm _))

instance [Listing α] : Listing (Set α) :=
  let h := exists_nodup (powers (Listing.all (α := α)))
  ⟨choose h, (choose_spec h).1, fun A =>
    (choose_spec h).2 A (mem_powers _ A (fun x _ => Listing.complete x))⟩

/-! Counting by injections into lists. The target need not be duplicate-free. -/

theorem length_le_of_rel {l : List α} {k : List β} (R : α → β → Prop)
    (hn : l.Nodup) (ex : ∀ x, x ∈ l → ∃ y, y ∈ k ∧ R x y)
    (uniq : ∀ x, x ∈ l → ∀ z, z ∈ l → ∀ y, R x y → R z y → x = z) :
    l.length ≤ k.length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    obtain ⟨b, hb, hab⟩ := ex a (List.mem_cons_self ..)
    have e : ∀ x, x ∈ l → ∃ y, y ∈ k.erase b ∧ R x y := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := ex x (List.mem_cons_of_mem _ hx)
      have ne : y ≠ b := by
        intro eq
        subst y
        have u := uniq x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) b hxy hab
        exact ha (u ▸ hx)
      exact ⟨y, (List.mem_erase_of_ne ne).mpr hy, hxy⟩
    have bound := ih hl e fun x hx z hz =>
      uniq x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz)
    rw [List.length_erase_of_mem hb] at bound
    have hk : 0 < k.length := List.length_pos_of_mem hb
    rw [List.length_cons]
    omega

theorem length_le {l k : List α} (hn : l.Nodup) (h : ∀ x, x ∈ l → x ∈ k) :
    l.length ≤ k.length :=
  length_le_of_rel Eq hn (fun x hx => ⟨x, h x hx, rfl⟩)
    fun _ _ _ _ _ e f => e.trans f.symm

variable [Listing α]

def elems (A : Set α) : List α :=
  Listing.all.filter fun x => decide (A x)
def card (A : Set α) : Nat := (elems A).length

@[simp] theorem mem_elems {x : α} : x ∈ elems A ↔ A x := by
  simp [elems, Listing.complete]

theorem nodup_elems (A : Set α) : (elems A).Nodup :=
  Listing.nodup.sublist (List.filter_sublist ..)

theorem card_le_rel {k : List β} (R : α → β → Prop)
    (ex : ∀ x, A x → ∃ y, y ∈ k ∧ R x y)
    (uniq : ∀ x, A x → ∀ z, A z → ∀ y, R x y → R z y → x = z) :
    card A ≤ k.length :=
  length_le_of_rel R (nodup_elems A) (fun x h => ex x (mem_elems.mp h))
    fun x h z g => uniq x (mem_elems.mp h) z (mem_elems.mp g)

theorem card_le_list {k : List α} (h : ∀ x, A x → x ∈ k) : card A ≤ k.length :=
  length_le (nodup_elems A) fun x hx => h x (mem_elems.mp hx)

theorem card_mono (h : A ⊑ B) : card A ≤ card B :=
  card_le_list fun _ hx => mem_elems.mpr (h hx)

theorem card_lt (h : A ⊏ B) : card A < card B := by
  obtain ⟨b, hb, hn⟩ := exists_diff h.2
  have nod : (b :: elems A).Nodup :=
    List.nodup_cons.mpr ⟨fun z => hn (mem_elems.mp z), nodup_elems A⟩
  apply length_le (k := elems B) nod
  intro x hx
  rcases List.mem_cons.mp hx with rfl | g
  · exact mem_elems.mpr hb
  · exact mem_elems.mpr (h.1 (mem_elems.mp g))

theorem eq_of_size (h : A ⊑ B) (hc : card B ≤ card A) : A = B := by
  by_contra e
  exact Nat.not_le_of_lt (card_lt (h.strict e)) hc

theorem card_cover (h : A ⊑ B ∪ₛ C) : card A ≤ card B + card C := by
  unfold card
  rw [← List.length_append]
  apply card_le_list
  intro x hx
  exact List.mem_append.mpr ((h hx).imp mem_elems.mpr mem_elems.mpr)

theorem card_split (A B : Set α) : card A ≤ card (A ∩ₛ B) + card (A ∖ₛ B) := by
  apply card_cover
  intro x hx
  exact (em (B x)).imp (And.intro hx) (And.intro hx)

theorem card_remove (A B : Set α) : card A ≤ card (A ∖ₛ B) + card B := by
  apply card_cover
  intro x hx
  exact or_iff_not_imp_right.mpr fun h => ⟨hx, h⟩

@[simp] theorem card_zero : card (empty : Set α) = 0 := by
  simp [card, elems, empty]

theorem card_pos : 0 < card A ↔ ∃ x, A x := by
  constructor
  · intro h
    by_contra g
    have : A = empty := setext fun x => ⟨fun hx => g ⟨x, hx⟩, False.elim⟩
    simp [this] at h
  · rintro ⟨x, hx⟩
    exact List.length_pos_of_mem (mem_elems.mpr hx)

theorem card_one (x : α) : card (single x) ≤ 1 :=
  card_le_list (k := [x]) fun _ h => List.mem_singleton.mpr h

theorem card_add (A : Set α) (x : α) : card (add A x) ≤ card A + 1 := by
  exact card_le_list (k := x :: elems A) fun _ h =>
    List.mem_cons.mpr (h.symm.imp_right mem_elems.mpr)

@[simp] theorem card_full : card (full : Set α) = (Listing.all (α := α)).length := by
  simp [card, elems, full]

@[simp] theorem card_fin (n : Nat) : card (full : Set (Fin n)) = n := by
  rw [card_full]
  exact List.length_finRange

/-! Choice and optimization over a nonempty finite set. -/
omit [Listing α] in
theorem choose_on [Nonempty β] (P : Set α) (R : α → β → Prop)
    (h : ∀ x, P x → ∃ y, R x y) : ∃ f : α → β, ∀ x, P x → R x (f x) := by
  have g : ∀ x, ∃ y, P x → R x y := by
    intro x
    by_cases w : P x
    · obtain ⟨y, hy⟩ := h x w
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.ofNonempty, fun hw => (w hw).elim⟩
  exact ⟨fun x => choose (g x), fun x => choose_spec (g x)⟩

omit [Listing α] in
private theorem best_list (l : List α) (le : α → α → Prop)
    (total : ∀ a b, le a b ∨ le b a)
    (tr : ∀ a b c, le a b → le b c → le a c)
    (h : ∃ x, x ∈ l) : ∃ x, x ∈ l ∧ ∀ y, y ∈ l → le x y := by
  have r (x) : le x x := (total x x).elim id id
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hp : ∃ x, x ∈ l
    · obtain ⟨b, hb, opt⟩ := ih hp
      rcases total a b with u | v
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | g
        · exact r _
        · exact tr a b y u (opt y g)
      · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | g
        · exact v
        · exact opt y g
    · refine ⟨a, List.mem_cons_self .., ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | g
      · exact r _
      · exact (hp ⟨y, g⟩).elim

theorem argmin (A : Set α) (score : α → Nat) (h : ∃ x, A x) :
    ∃ x, A x ∧ ∀ y, A y → score x ≤ score y := by
  simpa using best_list (elems A) (fun a b => score a ≤ score b)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ => Nat.le_trans)
    (by simpa using h)

theorem argmax (A : Set α) (score : α → Nat) (h : ∃ x, A x) :
    ∃ x, A x ∧ ∀ y, A y → score y ≤ score x := by
  simpa using best_list (elems A) (fun a b => score b ≤ score a)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ h g => Nat.le_trans g h)
    (by simpa using h)

end
end Saturation

/-! ## Charges -/

/-! Finite sums used to charge coordinates to members. -/
namespace Saturation
open Classical
noncomputable section
variable {α β : Type} [Listing α] [Listing β] {A B : Set α} {D : Set β}

def total (A : Set α) (w : α → Nat) : Nat := ((elems A).map w).sum
def tick (P : Prop) : Nat := if P then 1 else 0

theorem tick_le (P : Prop) : tick P ≤ 1 := by unfold tick; split <;> decide

theorem total_add (A : Set α) (w v : α → Nat) :
    total A (fun x => w x + v x) = total A w + total A v := by
  unfold total
  induction elems A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem total_mul (A : Set α) (n : Nat) (w : α → Nat) :
    total A (fun x => n * w x) = n * total A w := by
  unfold total
  induction elems A with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem total_const (A : Set α) (n : Nat) : total A (fun _ => n) = n * card A := by
  unfold total card
  induction elems A with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
      Nat.mul_succ, Nat.add_comm]

theorem total_mono {w v : α → Nat} (le : ∀ x, A x → w x ≤ v x) : total A w ≤ total A v := by
  suffices ∀ l : List α, (∀ x, x ∈ l → A x) → (l.map w).sum ≤ (l.map v).sum from
    this (elems A) (fun _ g => mem_elems.mp g)
  intro l
  induction l with
  | nil => exact fun _ => Nat.le_refl _
  | cons x xs ih =>
    intro sub
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le x (sub x (List.mem_cons_self ..)))
      (ih fun i hi => sub i (List.mem_cons_of_mem _ hi))

theorem total_bound {w : α → Nat} {n : Nat} (le : ∀ x, A x → w x ≤ n) :
    total A w ≤ n * card A := by
  rw [← total_const]
  exact total_mono le

theorem total_tick (A B : Set α) : total A (fun x => tick (B x)) = card (A ∩ₛ B) := by
  unfold total card elems
  induction Listing.all (α := α) with
  | nil => rfl
  | cons x xs ih =>
    by_cases ax : A x <;> by_cases bx : B x <;>
      simp [meet, ax, bx, tick, Nat.add_comm] at ih ⊢ <;> omega

theorem total_sub (sub : B ⊑ A) : total A (fun x => tick (B x)) = card B := by
  have e : A ∩ₛ B = B := setext fun _ => ⟨And.right, fun b => ⟨sub b, b⟩⟩
  rw [total_tick, e]

theorem total_cover {E : α → Set β} (cover : ∀ i, D i → ∃ x, A x ∧ E x i) :
    card D ≤ total A (fun x => card (E x)) := by
  have le : card D ≤ ((elems A).flatMap fun x => elems (E x)).length := by
    apply card_le_list
    intro i hi
    obtain ⟨x, ax, ex⟩ := cover i hi
    exact List.mem_flatMap.mpr ⟨x, mem_elems.mpr ax, mem_elems.mpr ex⟩
  rw [List.length_flatMap] at le
  exact le

theorem card_add_eq {x : α} (h : ¬ A x) : card (add A x) = card A + 1 := by
  apply Nat.le_antisymm (card_add A x)
  have g : A ⊏ add A x := ⟨fun _ hi => .inl hi, fun sub => h (sub (.inr rfl))⟩
  exact card_lt g

theorem card_partition (A B : Set α) : card (A ∩ₛ B) + card (A ∖ₛ B) = card A := by
  have e : A ∖ₛ B = A ∩ₛ Bᶜ := rfl
  rw [e, ← total_tick, ← total_tick, ← total_add]
  have eq : (fun x => tick (B x) + tick (Bᶜ x)) = fun _ => 1 := by
    funext x
    by_cases bx : B x <;> simp [tick, compl, bx]
  rw [eq, total_const, Nat.one_mul]

theorem card_inc {G : Set α} (ag : A ⊑ G) (bg : B ⊑ G) :
    card A + card B ≤ card G + card (A ∩ₛ B) := by
  have s : total G (fun x => tick (A x) + tick (B x)) ≤
      total G (fun x => 1 + tick ((A ∩ₛ B) x)) := by
    apply total_mono
    intro x _
    by_cases a : A x <;> by_cases b : B x <;> simp [a, b, tick, meet]
  rw [total_add, total_add, total_sub ag, total_sub bg,
    total_sub ((meet_left A B).trans ag), total_const, Nat.one_mul] at s
  exact s

end
end Saturation

/-! ## Poset -/

/-!
Forbidden configurations, order duality and witnesses.
All relations are inclusion relations on the original Boolean lattice.
-/

namespace Saturation
open Classical
noncomputable section
variable {α : Type}
abbrev Family (α : Type) := Set (Set α)

variable {F : Family α} {A B C D E L T U X Y : Set α}

/-- Two incomparable members between the indicated endpoints. -/
structure Fork (F : Family α) (A T B C : Set α) : Prop where
  fb : F B
  fc : F C
  ab : A ⊑ B
  ac : A ⊑ C
  bt : B ⊑ T
  ct : C ⊑ T
  inc : B ⋈ C

structure Diamond (F : Family α) (A T : Set α) : Prop where
  bot : F A
  top : F T
  arms : ∃ B C, Fork F A T B C

def HasP (F : Family α) : Prop :=
  ∃ A T Y, Diamond F A T ∧ F Y ∧ ¬ A ⊑ Y ∧ ¬ Y ⊑ T

structure Saturated (F : Family α) : Prop where
  free : ¬ HasP F
  sat : ∀ ⦃X⦄, ¬ F X → HasP (add F X)

/-- Explicit five-set version with strict inclusions and all incomparable pairs. -/
def Induced (F : Family α) : Prop :=
  ∃ A B C T Y, F A ∧ F B ∧ F C ∧ F T ∧ F Y ∧
    A ⊏ B ∧ A ⊏ C ∧ B ⊏ T ∧ C ⊏ T ∧ A ⊏ T ∧ B ⋈ C ∧
    A ⋈ Y ∧ B ⋈ Y ∧ C ⋈ Y ∧ T ⋈ Y

theorem Fork.swap (p : Fork F A T B C) : Fork F A T C B :=
  ⟨p.fc, p.fb, p.ac, p.ab, p.ct, p.bt, p.inc.symm⟩

theorem Fork.left (p : Fork F A T B C) : A ⊏ B :=
  ⟨p.ab, fun h => p.inc.1 (h.trans p.ac)⟩

theorem Fork.right (p : Fork F A T B C) : B ⊏ T :=
  ⟨p.bt, fun h => p.inc.2 (p.ct.trans h)⟩

theorem Fork.endpoints (p : Fork F A T B C) : A ⊏ T := p.left.trans p.right

theorem Fork.diamond (p : Fork F A T B C) (a : F A) (t : F T) : Diamond F A T :=
  ⟨a, t, B, C, p⟩

theorem Diamond.strict (d : Diamond F A T) : A ⊏ T :=
  let ⟨_, _, f⟩ := d.arms
  f.endpoints

theorem hasP_iff : HasP F ↔ Induced F := by
  constructor
  · rintro ⟨A, T, Y, d, y, h, g⟩
    obtain ⟨B, C, p⟩ := d.arms
    have iso (Z : Set α) (l : A ⊑ Z) (u : Z ⊑ T) : Z ⋈ Y :=
      ⟨fun r => h (l.trans r), fun r => g (r.trans u)⟩
    exact ⟨A, B, C, T, Y, d.bot, p.fb, p.fc, d.top, y, p.left, p.swap.left, p.right,
      p.swap.right, d.strict, p.inc, iso A (refl A) d.strict.1, iso B p.ab p.bt,
      iso C p.ac p.ct, iso T d.strict.1 (refl T)⟩
  · rintro ⟨A, B, C, T, Y, a, b, c, t, y, ab, ac, bt, ct, _, inc, ay, _, _, ty⟩
    exact ⟨A, T, Y, ⟨a, t, B, C, b, c, ab.1, ac.1, bt.1, ct.1, inc⟩, y, ay.1, ty.2⟩

def dual (F : Family α) : Family α := fun X => F Xᶜ
postfix:max "ᵈ" => dual
@[simp] theorem dual_dual (F : Family α) : Fᵈᵈ = F := by
  apply setext
  simp [dual]
@[simp] theorem dual_compl : Fᵈ Xᶜ ↔ F X := by simp [dual]
theorem toDual (x : F X) : Fᵈ Xᶜ := dual_compl.mpr x

theorem Fork.flip (p : Fork F A T B C) : Fork Fᵈ Tᶜ Aᶜ Bᶜ Cᶜ :=
  ⟨toDual p.fb, toDual p.fc, p.bt.flip, p.ct.flip, p.ab.flip, p.ac.flip, compl_inc.mpr p.inc⟩

theorem Diamond.flip (d : Diamond F A T) : Diamond Fᵈ Tᶜ Aᶜ := by
  obtain ⟨B, C, p⟩ := d.arms
  exact p.flip.diamond (toDual d.top) (toDual d.bot)

theorem HasP.flip (h : HasP F) : HasP Fᵈ := by
  obtain ⟨A, T, Y, d, y, ay, yt⟩ := h
  exact ⟨Tᶜ, Aᶜ, Yᶜ, d.flip, toDual y, fun p => yt (compl_sub.mp p),
    fun p => ay (compl_sub.mp p)⟩

theorem Saturated.flip (h : Saturated F) : Saturated Fᵈ := by
  constructor
  · exact fun p => h.free (by simpa using p.flip)
  · intro X hx
    have e : (add F Xᶜ)ᵈ = add Fᵈ X := by
      apply setext
      intro D
      exact or_congr Iff.rfl ⟨compl_inj, congrArg compl⟩
    rw [← e]
    exact (h.sat (X := Xᶜ) hx).flip

/-! The diamond rule (1). -/
theorem Saturated.rule (h : Saturated F) (d : Diamond F A T) (y : F Y) :
    A ⊑ Y ∨ Y ⊑ T := by
  by_contra g
  exact h.free ⟨A, T, Y, d, y, fun l => g (.inl l), fun r => g (.inr r)⟩

def Chain (F : Family α) (A T : Set α) : Prop :=
  ∀ ⦃B C⦄, F B → F C → A ⊑ B → B ⊑ T → A ⊑ C → C ⊑ T → B ⊑ C ∨ C ⊑ B

theorem chain_of (a : F A) (t : F T) (h : ¬ Diamond F A T) : Chain F A T := by
  intro B C b c ab bt ac ct
  by_contra g
  exact h ⟨a, t, B, C, b, c, ab, ac, bt, ct, fun p => g (.inl p), fun p => g (.inr p)⟩

theorem Saturated.chain (h : Saturated F) (a : F A) (t : F T) (y : F Y)
    (ay : ¬ A ⊑ Y) (yt : ¬ Y ⊑ T) : Chain F A T :=
  chain_of a t fun d => h.free ⟨A, T, Y, d, y, ay, yt⟩

theorem Chain.shrink (ch : Chain F A T) (l : A ⊑ L) (u : U ⊑ T) : Chain F L U :=
  fun _ _ b c lb bu lc cu => ch b c (l.trans lb) (bu.trans u) (l.trans lc) (cu.trans u)

theorem Chain.flip (ch : Chain F A T) : Chain Fᵈ Tᶜ Aᶜ := by
  intro B C b c tb ba tc ca
  have q := ch (B := Bᶜ) (C := Cᶜ) b c (by simpa using ba.flip) (by simpa using tb.flip)
    (by simpa using ca.flip) (by simpa using tc.flip)
  simpa using q.symm

/-- The four ways a missing set can complete an induced copy.
In the middle case only the chain between the endpoints is retained. -/
inductive Witness (F : Family α) (X : Set α) : Prop
  | bottom {B C T Y : Set α} (fork : Fork F X T B C) (t : F T) (y : F Y)
      (xy : ¬ X ⊑ Y) (yt : ¬ Y ⊑ T)
  | top {A B C Y : Set α} (a : F A) (fork : Fork F A X B C) (y : F Y)
      (ay : ¬ A ⊑ Y) (yx : ¬ Y ⊑ X)
  | isolated {A T : Set α} (d : Diamond F A T) (ax : ¬ A ⊑ X) (xt : ¬ X ⊑ T)
  | middle {L U D : Set α} (l : F L) (u : F U) (d : F D)
      (lx : L ⊑ X) (xu : X ⊑ U) (ld : L ⊑ D) (du : D ⊑ U) (inc : X ⋈ D)
      (ch : Chain F L U)

theorem Saturated.witness (h : Saturated F) (x : ¬ F X) : Witness F X := by
  obtain ⟨A, T, Y, d, yy, ay, yt⟩ := h.sat x
  obtain ⟨B, C, p⟩ := d.arms
  have dis (Z : Set α) (l : A ⊑ Z) (_u : Z ⊑ T) : Z ≠ Y :=
    fun e => ay (e ▸ l)
  rcases d.bot with a | rfl
  · rcases d.top with t | rfl
    · rcases yy with y | rfl
      · rcases p.fb with b | rfl
        · rcases p.fc with c | rfl
          · exact (h.free ⟨A, T, Y, ⟨a, t, B, C, b, c, p.ab, p.ac, p.bt, p.ct, p.inc⟩,
              y, ay, yt⟩).elim
          · exact .middle a t b p.ac p.ct p.ab p.bt p.inc.symm (h.chain a t y ay yt)
        · exact .middle a t (p.fc.resolve_right p.inc.symm.ne) p.ab p.bt p.ac p.ct p.inc
            (h.chain a t y ay yt)
      · exact .isolated ⟨a, t, B, C, p.fb.resolve_right (dis _ p.ab p.bt),
          p.fc.resolve_right (dis _ p.ac p.ct), p.ab, p.ac, p.bt, p.ct, p.inc⟩ ay yt
    · exact .top a ⟨p.fb.resolve_right p.right.ne, p.fc.resolve_right p.swap.right.ne,
        p.ab, p.ac, p.bt, p.ct, p.inc⟩
        (yy.resolve_right fun e => yt (e ▸ refl _)) ay yt
  · exact .bottom ⟨p.fb.resolve_right (Ne.symm p.left.ne),
      p.fc.resolve_right (Ne.symm p.swap.left.ne), p.ab, p.ac, p.bt, p.ct, p.inc⟩
      (d.top.resolve_right (Ne.symm p.endpoints.ne))
      (yy.resolve_right fun e => ay (e ▸ refl _)) ay yt

theorem Saturated.empty (h : Saturated F) : F empty := by
  by_contra hx
  cases h.witness hx with
  | bottom p t y xy yt => exact xy (empty_sub _)
  | top a p y ay yx => exact p.endpoints.2 (empty_sub _)
  | isolated d ax xt => exact xt (empty_sub _)
  | middle l u d lx xu ld du inc ch => exact inc.1 (empty_sub _)

theorem Saturated.full (h : Saturated F) : F full := by
  simpa [dual] using h.flip.empty

/-! Carriers and avoiders. -/
variable {i j : α} {Q : Set α}

structure Carrier (F : Family α) (i : α) (C : Set α) : Prop where
  mem : F C
  has : C i
  minimal : ∀ ⦃L⦄, F L → L ⊏ C → ¬ L i

structure Avoider (F : Family α) (i : α) (Q : Set α) : Prop where
  mem : F Q
  lacks : ¬ Q i
  maximal : ∀ ⦃U⦄, F U → Q ⊏ U → U i

theorem Carrier.flip (c : Carrier F i C) : Avoider Fᵈ i Cᶜ := by
  refine ⟨toDual c.mem, fun h => h c.has, ?_⟩
  intro U u cu
  exact not_not.mp (c.minimal (L := Uᶜ) u (by simpa using
    (show Uᶜ ⊏ Cᶜᶜ from compl_strict.mpr cu)))

theorem Avoider.flip (q : Avoider F i Q) : Carrier Fᵈ i Qᶜ := by
  refine ⟨toDual q.mem, q.lacks, ?_⟩
  intro L l lq h
  exact (q.maximal (U := Lᶜ) l (by simpa using
    (show Qᶜᶜ ⊏ Lᶜ from compl_strict.mpr lq))) h

theorem Carrier.inc (c : Carrier F i C) (d : Carrier F i D) (ne : C ≠ D) :
    C ⋈ D :=
  ⟨fun u => d.minimal c.mem (u.strict ne) c.has,
   fun u => c.minimal d.mem (u.strict (Ne.symm ne)) d.has⟩

variable [Listing α]

theorem carrier_below (x : F X) (hx : X i) : ∃ C, Carrier F i C ∧ C ⊑ X := by
  obtain ⟨C, ⟨c, ci, cx⟩, opt⟩ := argmin (fun Z => F Z ∧ Z i ∧ Z ⊑ X) card
    ⟨X, x, hx, refl X⟩
  exact ⟨C, ⟨c, ci, fun L l lc li =>
    Nat.not_le_of_lt (card_lt lc) (opt L ⟨l, li, lc.1.trans cx⟩)⟩, cx⟩

theorem avoider_above (x : F X) (hx : ¬ X i) : ∃ Q, Avoider F i Q ∧ X ⊑ Q := by
  obtain ⟨Q, ⟨q, qi, xq⟩, opt⟩ := argmax (fun Z => F Z ∧ ¬ Z i ∧ X ⊑ Z) card
    ⟨X, x, hx, refl X⟩
  exact ⟨Q, ⟨q, qi, fun U u qu => byContradiction fun g =>
    Nat.not_le_of_lt (card_lt qu) (opt U ⟨u, g, xq.trans qu.1⟩)⟩, xq⟩

theorem Saturated.carrier (h : Saturated F) (i : α) : ∃ C, Carrier F i C :=
  let ⟨C, c, _⟩ := carrier_below h.full (i := i) trivial
  ⟨C, c⟩

theorem Saturated.avoider (h : Saturated F) (i : α) : ∃ Q, Avoider F i Q :=
  let ⟨Q, q, _⟩ := avoider_above h.empty (i := i) (fun h => h)
  ⟨Q, q⟩

end
end Saturation

/-! ## Partners -/

/-! Partners, edge coordinates, and the cost of a chain (Section 1). -/

namespace Saturation
open Classical
noncomputable section

variable {α : Type} {F : Family α} {C D Q P X Y L U R S : Set α} {i j : α}

structure Difference (i : α) (C Q : Set α) : Prop where
  has : C i
  lacks : ¬ Q i
  only : ∀ ⦃j⦄, C j → ¬ Q j → j = i

def Edge (F : Family α) (i : α) : Prop :=
  ∃ C Q, F C ∧ F Q ∧ Q ⊑ C ∧ Difference i C Q

def Clean (F : Family α) (S : Set α) : Prop := ∀ ⦃i⦄, S i → ¬ Edge F i

structure Partner (F : Family α) (i : α) (C Q : Set α) : Prop where
  c : Carrier F i C
  q : Avoider F i Q
  only : ∀ ⦃j⦄, C j → ¬ Q j → j = i

theorem Difference.flip (d : Difference i C Q) : Difference i Qᶜ Cᶜ :=
  ⟨d.lacks, fun h => h d.has, fun _ hn h => d.only (not_not.mp h) hn⟩

theorem Edge.flip (h : Edge F i) : Edge Fᵈ i :=
  let ⟨C, Q, c, q, qc, d⟩ := h
  ⟨Qᶜ, Cᶜ, toDual q, toDual c, qc.flip, d.flip⟩

theorem Clean.flip (h : Clean F S) : Clean Fᵈ S := by
  intro i hi e
  exact h hi (by simpa using e.flip)

theorem Partner.diff (p : Partner F i C Q) : Difference i C Q :=
  ⟨p.c.has, p.q.lacks, p.only⟩

theorem Partner.flip (p : Partner F i C Q) : Partner Fᵈ i Qᶜ Cᶜ :=
  ⟨p.q.flip, p.c.flip, p.diff.flip.only⟩

theorem Partner.inc (p : Partner F i C Q) (ne : ¬ Edge F i) : C ⋈ Q :=
  ⟨not_sub p.c.has p.q.lacks, fun qc => ne ⟨C, Q, p.c.mem, p.q.mem, qc, p.diff⟩⟩

theorem Partner.rest (p : Partner F i C Q) (h : C j) (ne : j ≠ i) : Q j :=
  byContradiction fun g => ne (p.only h g)

theorem Partner.below (p : Partner F i C Q) (l : F L) (lc : L ⊏ C) : L ⊑ Q := by
  intro j hj
  exact p.rest (lc.1 hj) fun e => p.c.minimal l lc (e ▸ hj)

theorem Partner.above (p : Partner F i C Q) (u : F U) (qu : Q ⊏ U) : C ⊑ U := by
  intro j hj
  by_cases eq : j = i
  · exact eq.symm ▸ p.q.maximal u qu
  · exact qu.1 (p.rest hj eq)

theorem Partner.diamond (p : Partner F i C Q) (ne : ¬ Edge F i)
    (l : F L) (u : F U) (lc : L ⊏ C) (qu : Q ⊏ U) : Diamond F L U :=
  ⟨l, u, C, Q, p.c.mem, p.q.mem, lc.1, p.below l lc, p.above u qu, qu.1, p.inc ne⟩

theorem Partner.inc_of_shared (p : Partner F i C Q) (q : Partner F j D Q)
    (ne : i ≠ j) : C ⋈ D :=
  ⟨fun h => ne (q.only (h p.c.has) p.q.lacks),
   fun h => ne.symm (p.only (h q.c.has) q.q.lacks)⟩

/-- Adding a coordinate just above an avoider cannot produce a twin. -/
theorem Avoider.exists_member (q : Avoider F i Q) (h : Saturated F) :
    ∃ C, F C ∧ C i ∧ C ⊑ add Q i := by
  let X := add Q i
  have qx : Q ⊑ X := fun _ hx => .inl hx
  have xi : X i := .inr rfl
  by_contra no
  have nx : ¬ F X := fun x => no ⟨X, x, xi, refl X⟩
  have lo {D : Set α} (d : F D) (dx : D ⊑ X) : D ⊑ Q := by
    intro j hj
    rcases dx hj with r | rfl
    · exact r
    · exact (no ⟨D, d, hj, dx⟩).elim
  have hi {D : Set α} (d : F D) (qd : Q ⊏ D) : X ⊑ D := by
    intro j hj
    rcases hj with r | rfl
    · exact qd.1 r
    · exact q.maximal d qd
  cases h.witness nx with
  | @bottom B C T Y p t y xy yt =>
    have d : Diamond F Q T :=
      ⟨q.mem, t, B, C, p.fb, p.fc, qx.trans p.ab, qx.trans p.ac, p.bt, p.ct, p.inc⟩
    have qy := (h.rule d y).resolve_right yt
    exact xy (hi y ⟨qy, fun yq => yt (yq.trans d.strict.1)⟩)
  | @top A B C Y a p y ay yx =>
    have d : Diamond F A Q :=
      ⟨a, q.mem, B, C, p.fb, p.fc, p.ab, p.ac, lo p.fb p.bt, lo p.fc p.ct, p.inc⟩
    exact yx (((h.rule d y).resolve_left ay).trans qx)
  | isolated d ax xt =>
    have qt := (h.rule d q.mem).resolve_left fun aq => ax (aq.trans qx)
    exact xt (hi d.top ⟨qt, fun tq => ax ((d.strict.1.trans tq).trans qx)⟩)
  | middle l u d lx xu ld du inc ch =>
    rcases ch q.mem d (lo l lx) (qx.trans xu) ld du with qd | dq
    · exact inc.1 (hi d ⟨qd, fun dq => inc.2 (dq.trans qx)⟩)
    · exact inc.2 (dq.trans qx)

/-! Cost and duality. -/
def Part (F : Family α) (S : Set α) : Family α :=
  fun X => F X ∧ Hits X S ∧ ¬ S ⊑ X

@[simp] theorem dual_part : (Part F S)ᵈ = Part Fᵈ S := by
  apply setext
  intro Z
  change (Fᵈ Z ∧ Hits Zᶜ S ∧ ¬ S ⊑ Zᶜ) ↔ (Fᵈ Z ∧ Hits Z S ∧ ¬ S ⊑ Z)
  rw [hit_iff, miss_iff, and_comm (a := Hits Z S)]

def IsChain (M : Family α) : Prop := ∀ ⦃X Y⦄, M X → M Y → X ⊑ Y ∨ Y ⊑ X

theorem IsChain.flip {M : Family α} (ch : IsChain M) : IsChain Mᵈ := by
  intro X Y x y
  simpa using (ch (X := Xᶜ) (Y := Yᶜ) x y).symm

variable [Listing α]

/-- Lemma 1. -/
theorem Avoider.partner (q : Avoider F i Q) (h : Saturated F) :
    ∃ C, Partner F i C Q := by
  obtain ⟨D, d, di, dx⟩ := q.exists_member h
  obtain ⟨C, c, cd⟩ := carrier_below d di
  exact ⟨C, c, q, fun _ hj hn => (dx (cd hj)).resolve_left hn⟩

theorem Carrier.partner (c : Carrier F i C) (h : Saturated F) :
    ∃ Q, Partner F i C Q := by
  obtain ⟨D, p⟩ := c.flip.partner h.flip
  exact ⟨Dᶜ, by simpa using p.flip⟩

theorem Saturated.separate (h : Saturated F) {i j : α} (ne : i ≠ j) :
    ∃ X, F X ∧ (X i ↔ ¬ X j) := by
  obtain ⟨C, c⟩ := h.carrier i
  obtain ⟨Q, p⟩ := c.partner h
  by_cases g : C j
  · exact ⟨Q, p.q.mem, iff_of_false p.q.lacks (not_not.mpr (p.rest g ne.symm))⟩
  · exact ⟨C, c.mem, iff_of_true c.has g⟩

def cost (F : Family α) (S : Set α) : Nat := card (Part F S) + 1

theorem cost_pos (F : Family α) (S : Set α) : 0 < cost F S := Nat.succ_pos _

theorem card_dual_le (F : Family α) : card F ≤ card Fᵈ := by
  refine card_le_rel (k := elems Fᵈ) (fun X Y => Xᶜ = Y) ?_ ?_
  · exact fun X x => ⟨Xᶜ, mem_elems.mpr (toDual x), rfl⟩
  · exact fun _ _ _ _ _ e f => compl_inj (e.trans f.symm)

@[simp] theorem card_dual (F : Family α) : card Fᵈ = card F :=
  Nat.le_antisymm (by simpa using card_dual_le Fᵈ) (card_dual_le F)

@[simp] theorem cost_dual (F : Family α) (S : Set α) : cost Fᵈ S = cost F S := by
  unfold cost
  rw [← dual_part, card_dual]

/-- List of traces of partial members with one extra trace. -/
def traces (F : Family α) (S Z : Set α) : List (Set α) :=
  Z :: (elems (Part F S)).map (fun D => D ∩ₛ S)

@[simp] theorem traces_length (F : Family α) (S Z : Set α) :
    (traces F S Z).length = cost F S := by simp [traces, cost, card]

theorem mem_trace_miss (x : F X) (m : ¬ S ⊑ X) :
    X ∩ₛ S ∈ traces F S empty := by
  apply List.mem_cons.mpr
  by_cases e : Hits X S
  · exact .inr (List.mem_map.mpr ⟨X, mem_elems.mpr ⟨x, e, m⟩, rfl⟩)
  · exact .inl (setext fun i => ⟨fun q => e ⟨i, q⟩, False.elim⟩)

theorem mem_trace_hit (x : F X) (e : Hits X S) :
    X ∩ₛ S ∈ traces F S S := by
  apply List.mem_cons.mpr
  by_cases m : S ⊑ X
  · exact .inl (setext fun _ => ⟨And.right, fun z => ⟨m z, z⟩⟩)
  · exact .inr (List.mem_map.mpr ⟨X, mem_elems.mpr ⟨x, e, m⟩, rfl⟩)

omit [Listing α] in
theorem Partner.eq_of_trace (p : Partner F i C Q) (q : Partner F j D P)
    (si : S i) (cd : C ⊑ D) (e : Q ∩ₛ S = P ∩ₛ S) : i = j := by
  apply q.only (cd p.c.has)
  intro hi
  have m : (Q ∩ₛ S) i := e.symm ▸ (show (P ∩ₛ S) i from ⟨hi, si⟩)
  exact p.q.lacks m.1

theorem chain_carriers {M : Family α} (h : Saturated F) (rs : R ⊑ S) (ch : IsChain M)
    (ex : ∀ i, R i → ∃ C, Carrier F i C ∧ M C) : card R ≤ cost F S := by
  rw [← traces_length F S empty]
  refine card_le_rel (fun i t => ∃ C Q, Partner F i C Q ∧ M C ∧ Q ∩ₛ S = t) ?_ ?_
  · intro i hi
    obtain ⟨C, c, mc⟩ := ex i hi
    obtain ⟨Q, p⟩ := c.partner h
    exact ⟨_, mem_trace_miss p.q.mem (not_sub (rs hi) p.q.lacks), C, Q, p, mc, rfl⟩
  · rintro i hi j hj t ⟨C, Q, p, mc, e⟩ ⟨D, P, q, md, f⟩
    rcases ch mc md with cd | dc
    · exact p.eq_of_trace q (rs hi) cd (e.trans f.symm)
    · exact (q.eq_of_trace p (rs hj) dc (f.trans e.symm)).symm

theorem chain_avoiders {M : Family α} (h : Saturated F) (rs : R ⊑ S) (ch : IsChain M)
    (ex : ∀ i, R i → ∃ Q, Avoider F i Q ∧ M Q) : card R ≤ cost F S := by
  rw [← cost_dual]
  apply chain_carriers h.flip rs ch.flip
  intro i hi
  obtain ⟨Q, q, m⟩ := ex i hi
  exact ⟨Qᶜ, q.flip, toDual m⟩

theorem carrier_interval (h : Saturated F) (rs : R ⊑ S) (ch : Chain F L U)
    (ex : ∀ i, R i → ∃ C, Carrier F i C ∧ L ⊑ C ∧ C ⊑ U) : card R ≤ cost F S := by
  apply chain_carriers (M := fun D => F D ∧ L ⊑ D ∧ D ⊑ U) h rs
  · exact fun _ _ x y => ch x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
  intro i hi
  obtain ⟨C, c, g⟩ := ex i hi
  exact ⟨C, c, c.mem, g⟩

theorem avoider_interval (h : Saturated F) (rs : R ⊑ S) (ch : Chain F L U)
    (ex : ∀ i, R i → ∃ Q, Avoider F i Q ∧ L ⊑ Q ∧ Q ⊑ U) : card R ≤ cost F S := by
  apply chain_avoiders (M := fun D => F D ∧ L ⊑ D ∧ D ⊑ U) h rs
  · exact fun _ _ x y => ch x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2
  intro i hi
  obtain ⟨Q, q, g⟩ := ex i hi
  exact ⟨Q, q, q.mem, g⟩

theorem few_in (h : Saturated F) (rs : R ⊑ S) (x : F X)
    (lo : ∀ ⦃L⦄, F L → L ⊏ X → ¬ Hits L R) : card (X ∩ₛ R) ≤ cost F S := by
  apply chain_carriers (M := single X) h ((meet_right X R).trans rs)
  · exact fun _ _ g k => .inl ((show _ = X from g).trans (Eq.symm k) ▸ refl _)
  · intro i hi
    exact ⟨X, ⟨x, hi.1, fun _ l lt hl => lo l lt ⟨i, hl, hi.2⟩⟩, rfl⟩

theorem few_out (h : Saturated F) (rs : R ⊑ S) (x : F X)
    (hi : ∀ ⦃U⦄, F U → X ⊏ U → R ⊑ U) : card (R ∖ₛ X) ≤ cost F S := by
  apply chain_avoiders (M := single X) h ((diff_left R X).trans rs)
  · exact fun _ _ g k => .inl ((show _ = X from g).trans (Eq.symm k) ▸ refl _)
  · intro i ri
    exact ⟨X, ⟨x, ri.2, fun _ u xu => hi u xu ri.1⟩, rfl⟩

end
end Saturation

/-! ## Linear -/

/-!
An elementary, division-free version of the rank argument. Eliminate one
equation at a time, keeping a diagonal submatrix of free directions. Summing
the remaining directions produces one solution with many nonzero entries.
-/

namespace Saturation
open Classical
noncomputable section

variable {α : Type}
abbrev Vector (α : Type) := α → Int
def supp (w : Vector α) : Set α := fun i => w i ≠ 0

def isum (l : List α) (w : Vector α) : Int := (l.map w).sum

@[simp] theorem isum_nil (w : Vector α) : isum [] w = 0 := rfl
@[simp] theorem isum_cons (a : α) (l : List α) (w : Vector α) :
    isum (a :: l) w = w a + isum l w := by simp [isum]

theorem isum_zero {w : Vector α} {l : List α}
    (h : ∀ i, i ∈ l → w i = 0) : isum l w = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [isum_cons, h a (List.mem_cons_self ..), Int.zero_add]
    exact ih fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem isum_single {w : Vector α} {l : List α} {i : α}
    (n : l.Nodup) (hi : i ∈ l) (h : ∀ j, j ∈ l → j ≠ i → w j = 0) :
    isum l w = w i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨na, nl⟩ := List.nodup_cons.mp n
    rw [isum_cons]
    rcases List.mem_cons.mp hi with rfl | g
    · have : isum l w = 0 := isum_zero fun j hj =>
        h j (List.mem_cons_of_mem _ hj) (by intro e; subst j; exact na hj)
      rw [this, Int.add_zero]
    · have ne : a ≠ i := by intro e; subst a; exact na g
      rw [h a (List.mem_cons_self ..) ne, Int.zero_add]
      exact ih nl g fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem isum_nonneg {w : Vector α} {l : List α} (h : ∀ i, i ∈ l → 0 ≤ w i) :
    0 ≤ isum l w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [isum_cons]
    exact Int.add_nonneg (h _ (List.mem_cons_self ..))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem isum_zero_nonneg {w : Vector α} {l : List α} (h : ∀ i, i ∈ l → 0 ≤ w i)
    (z : isum l w = 0) : ∀ i, i ∈ l → w i = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl (i) (hi : i ∈ l) := h i (List.mem_cons_of_mem a hi)
    have n := isum_nonneg hl
    rw [isum_cons] at z
    intro i hi
    rcases List.mem_cons.mp hi with rfl | g
    · omega
    · exact ih hl (by omega) i g

def lin (a b : Int) (x y : Vector α) : Vector α := fun i => a * x i + b * y i

theorem isum_lin (l : List α) (a b : Int) (x y : Vector α) :
    isum l (lin a b x y) = a * isum l x + b * isum l y := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [isum_cons, isum_cons, isum_cons, ih]
    unfold lin
    grind

def mask (A : Set α) (w : Vector α) : Vector α := fun i => if A i then w i else 0

variable [Listing α]

def mass (w : Vector α) (A : Set α) : Int := isum Listing.all (mask A w)

variable {w x y : Vector α} {A B S R : Set α} {i : α}

theorem mass_lin (a b : Int) (A : Set α) (x y : Vector α) :
    mass (lin a b x y) A = a * mass x A + b * mass y A := by
  have e : mask A (lin a b x y) = lin a b (mask A x) (mask A y) := by
    funext i
    by_cases h : A i <;> simp [mask, lin, h]
  unfold mass
  rw [e, isum_lin]

theorem mass_eq (h : ∀ i, supp w i → (A i ↔ B i)) : mass w A = mass w B := by
  have e : mask A w = mask B w := by
    funext i
    by_cases g : w i = 0
    · simp [mask, g]
    · simp only [mask, h i g]
  unfold mass
  rw [e]

theorem mass_vanish (h : ∀ i, A i → w i = 0) : mass w A = 0 := by
  apply isum_zero
  intro i _
  by_cases g : A i
  · simp [mask, g, h i g]
  · simp [mask, g]

theorem mass_single (hi : A i) (h : ∀ j, A j → j ≠ i → w j = 0) : mass w A = w i := by
  have e : ∀ j, j ∈ Listing.all → j ≠ i → mask A w j = 0 := by
    intro j _ ne
    by_cases g : A j
    · simp [mask, g, h j g ne]
    · simp [mask, g]
  rw [mass, isum_single Listing.nodup (Listing.complete i) e]
  simp [mask, hi]

theorem mass_compl (w : Vector α) (A : Set α) :
    mass w Aᶜ = mass w full - mass w A := by
  have e : mask Aᶜ w = lin 1 (-1) (mask full w) (mask A w) := by
    funext i
    by_cases h : A i <;> simp [mask, full, compl, lin, h, Int.add_right_neg]
  unfold mass
  rw [e, isum_lin]
  omega

theorem mass_diff (w : Vector α) (h : B ⊑ A) :
    mass w (A ∖ₛ B) = mass w A - mass w B := by
  have e : mask (A ∖ₛ B) w = lin 1 (-1) (mask A w) (mask B w) := by
    funext i
    by_cases g : B i
    · simp [mask, diff, lin, g, h g, Int.add_right_neg]
    · simp [mask, diff, lin, g]
  unfold mass
  rw [e, isum_lin]
  omega

theorem mass_zero_nonneg (z : mass w A = 0) (pos : ∀ i, A i → 0 ≤ w i) :
    ∀ i, A i → w i = 0 := by
  have g : ∀ i, i ∈ Listing.all → 0 ≤ mask A w i := by
    intro i _
    by_cases h : A i
    · simpa [mask, h] using pos i h
    · simp [mask, h]
  intro i hi
  simpa [mask, hi] using isum_zero_nonneg g z i (Listing.complete i)

theorem mass_zero_nonpos (z : mass w A = 0) (neg : ∀ i, A i → w i ≤ 0) :
    ∀ i, A i → w i = 0 := by
  have u : mass (lin (-1) 0 w w) A = 0 := by simp [mass_lin, z]
  have nn : ∀ i, A i → 0 ≤ lin (-1) 0 w w i := by
    intro i hi
    simpa [lin] using neg i hi
  intro i hi
  simpa [lin] using mass_zero_nonneg u nn i hi

theorem other_weight (z : mass w A = 0) (hi : A i) (wi : supp w i) :
    ∃ j, A j ∧ supp w j ∧ j ≠ i := by
  by_contra h
  apply wi
  rw [← z, mass_single hi]
  intro j hj ne
  exact byContradiction fun g => h ⟨j, hj, g, ne⟩

private def pile (v : α → Vector α) (l : List α) : Vector α :=
  fun j => isum l (fun i => v i j)

omit [Listing α] in
private theorem pile_cons (v : α → Vector α) (i : α) (l : List α) :
    pile v (i :: l) = lin 1 1 (v i) (pile v l) := by
  funext j
  simp [pile, lin]

private theorem mass_pile {v : α → Vector α} {l : List α}
    (h : ∀ i, i ∈ l → mass (v i) A = 0) : mass (pile v l) A = 0 := by
  induction l with
  | nil => exact mass_vanish fun _ _ => rfl
  | cons i l ih =>
    rw [pile_cons, mass_lin, h i (List.mem_cons_self ..),
      ih (fun j g => h j (List.mem_cons_of_mem _ g))]
    simp

private theorem eliminate (S R : Set α) (old rows : List (Set α)) (v : α → Vector α)
    (outside : ∀ i, R i → supp (v i) ⊑ S)
    (diag : ∀ i, R i → v i i ≠ 0)
    (off : ∀ i, R i → ∀ j, R j → i ≠ j → v i j = 0)
    (prev : ∀ i, R i → ∀ A, A ∈ old → mass (v i) A = 0) :
    ∃ w : Vector α, supp w ⊑ S ∧ card R ≤ card (supp w) + rows.length ∧
      (∀ A, A ∈ old → mass w A = 0) ∧ (∀ A, A ∈ rows → mass w A = 0) := by
  induction rows generalizing old R v with
  | nil =>
    refine ⟨pile v (elems R), ?_, ?_, ?_, by simp⟩
    · intro j hj
      by_contra g
      apply hj
      exact isum_zero fun i hi => byContradiction fun w => g (outside i (mem_elems.mp hi) w)
    · apply card_mono
      intro i hi
      change isum (elems R) (fun j => v j i) ≠ 0
      rw [isum_single (nodup_elems R) (mem_elems.mpr hi)
        (fun j hj => off j (mem_elems.mp hj) i hi)]
      exact diag i hi
    · exact fun A ha => mass_pile fun i hi => prev i (mem_elems.mp hi) A ha
  | cons A rows ih =>
    by_cases ex : ∃ i, R i ∧ mass (v i) A ≠ 0
    · obtain ⟨i, ri, piv⟩ := ex
      let T := R ∖ₛ single i
      let u (j) := lin (mass (v i) A) (-mass (v j) A) (v j) (v i)
      have out : ∀ j, T j → supp (u j) ⊑ S := by
        intro j hj t ht
        by_contra g
        have zi : v i t = 0 := byContradiction fun p => g (outside i ri p)
        have zj : v j t = 0 := byContradiction fun p => g (outside j hj.1 p)
        exact ht (by simp [u, lin, zi, zj])
      have di : ∀ j, T j → u j j ≠ 0 := by
        intro j hj
        have ij : i ≠ j := Ne.symm hj.2
        simpa [u, lin, off i ri j hj.1 ij] using Int.mul_ne_zero piv (diag j hj.1)
      have ofd : ∀ j, T j → ∀ t, T t → j ≠ t → u j t = 0 := by
        intro j hj t ht ne
        simp [u, lin, off j hj.1 t ht.1 ne, off i ri t ht.1 (Ne.symm ht.2)]
      have pr : ∀ j, T j → ∀ B, B ∈ A :: old → mass (u j) B = 0 := by
        intro j hj B hB
        rw [show u j = _ from rfl, mass_lin]
        rcases List.mem_cons.mp hB with rfl | g
        · grind
        · simp [prev j hj.1 B g, prev i ri B g]
      obtain ⟨w, hw, bound, bot, top⟩ := ih T (A :: old) u out di ofd pr
      refine ⟨w, hw, ?_, fun B b => bot B (List.mem_cons_of_mem _ b), ?_⟩
      · have size : card R ≤ card T + 1 :=
          Nat.le_trans (card_remove R (single i)) (Nat.add_le_add_left (card_one i) _)
        rw [List.length_cons]
        omega
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | g
        · exact bot _ (List.mem_cons_self ..)
        · exact top B g
    · have pr : ∀ j, R j → ∀ B, B ∈ A :: old → mass (v j) B = 0 := by
        intro j hj B hB
        rcases List.mem_cons.mp hB with rfl | g
        · exact byContradiction fun w => ex ⟨j, hj, w⟩
        · exact prev j hj _ g
      obtain ⟨w, hw, bound, bot, top⟩ := ih R (A :: old) v outside diag off pr
      refine ⟨w, hw, ?_, fun B b => bot B (List.mem_cons_of_mem _ b), ?_⟩
      · rw [List.length_cons]
        omega
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | g
        · exact bot _ (List.mem_cons_self ..)
        · exact top B g

theorem solve_rows (R : Set α) (rows : List (Set α)) :
    ∃ w : Vector α, supp w ⊑ R ∧ card R ≤ card (supp w) + rows.length ∧
      ∀ A, A ∈ rows → mass w A = 0 := by
  let v (i : α) : Vector α := fun j => if i = j then 1 else 0
  have out (i) (hi : R i) : supp (v i) ⊑ R := by
    intro j hj
    by_cases eq : i = j
    · exact eq ▸ hi
    · exact (hj (by simp [v, eq])).elim
  obtain ⟨w, hw, bound, _, top⟩ := eliminate R R [] rows v out (by simp [v])
    (fun i _ j _ h => by simp [v, h]) (by simp)
  exact ⟨w, hw, bound, top⟩

end
end Saturation

/-! ## Balance -/

/-! Balanced vectors and the sets used to test saturation. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {R S V A B C D T L U X Y : Set α} {i : α}

/-- The order properties needed of a test set. -/
structure Test (F : Family α) (V D X : Set α) : Prop where
  put : ∀ ⦃L⦄, L ⊑ D → ¬ Hits L V → L ⊑ X
  take : ∀ ⦃U⦄, D ⊑ U → V ⊑ U → X ⊑ U
  lo : ∀ ⦃L⦄, F L → L ⊑ X → L ⊑ D ∧ ¬ Hits L V
  hi : ∀ ⦃U⦄, F U → X ⊑ U → D ⊑ U ∧ V ⊑ U

theorem Test.missing (t : Test F V D X) (pos : ∃ i, V i) : ¬ F X := by
  obtain ⟨i, hi⟩ := pos
  intro x
  exact (t.lo x (refl _)).2 ⟨i, (t.hi x (refl _)).2 hi, hi⟩

theorem Test.above (t : Test F V D X) (m : ¬ V ⊑ D) (u : F U) (xu : X ⊑ U) :
    D ⊏ U :=
  ⟨(t.hi u xu).1, fun ud => m ((t.hi u xu).2.trans ud)⟩

theorem Test.below (t : Test F V D X) (m : Hits D V) (l : F L) (lx : L ⊑ X) :
    L ⊏ D :=
  ⟨(t.lo l lx).1, fun dl => (t.lo l lx).2 (m.mono dl)⟩

theorem Test.top (t : Test F V D X) (p : Fork F A X B C) : Fork F A D B C :=
  ⟨p.fb, p.fc, p.ab, p.ac, (t.lo p.fb p.bt).1, (t.lo p.fc p.ct).1, p.inc⟩

theorem Test.bot (t : Test F V D X) (p : Fork F X T B C) : Fork F D T B C :=
  ⟨p.fb, p.fc, (t.hi p.fb p.ab).1, (t.hi p.fc p.ac).1, p.bt, p.ct, p.inc⟩

theorem Test.top_iso (t : Test F V D X) (h : Saturated F) (d : F D)
    (a : F A) (p : Fork F A X B C) (y : F Y)
    (ay : ¬ A ⊑ Y) (yx : ¬ Y ⊑ X) : Y ⊑ D ∧ Hits Y V := by
  have yd := (h.rule ((t.top p).diamond a d) y).resolve_left ay
  exact ⟨yd, byContradiction fun g => yx (t.put yd g)⟩

theorem Test.no_bot (t : Test F V D X) (h : Saturated F) (d : F D)
    (all : ∀ ⦃U⦄, F U → D ⊏ U → V ⊑ U)
    (p : Fork F X T B C) (ft : F T) (y : F Y)
    (xy : ¬ X ⊑ Y) (yt : ¬ Y ⊑ T) : False := by
  have dia := (t.bot p).diamond d ft
  have dy := (h.rule dia y).resolve_right yt
  exact xy (t.take dy (all y ⟨dy, fun yd => yt (yd.trans dia.strict.1)⟩))

variable [Listing α]

def Balanced (F : Family α) (V : Set α) : Prop :=
  ∃ w : Vector α, supp w = V ∧ ∀ D, F D → mass w D = 0

theorem Balanced.flip (b : Balanced F V) (h : Saturated F) : Balanced Fᵈ V := by
  obtain ⟨w, e, z⟩ := b
  refine ⟨w, e, ?_⟩
  intro X x
  have g := z Xᶜ x
  rw [mass_compl, z full h.full] at g
  omega

theorem Balanced.other (b : Balanced F V) (d : F D) (di : D i) (vi : V i) :
    ∃ j, D j ∧ V j ∧ j ≠ i := by
  obtain ⟨w, rfl, z⟩ := b
  exact other_weight (z D d) di vi

theorem Balanced.test (b : Balanced F V) (h : Saturated F) (D : Set α) :
    ∃ X, Test F V D X := by
  obtain ⟨w, rfl, z⟩ := b
  let X : Set α := fun i => (D i ∧ w i = 0) ∨ 0 < w i
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro L ld g i hi
    exact .inl ⟨ld hi, byContradiction fun ne => g ⟨i, hi, ne⟩⟩
  · intro U du vu i hi
    rcases hi with g | g
    · exact du g.1
    · exact vu (Int.ne_of_gt g)
  · intro L l lx
    have m : ∀ i, L i → w i = 0 := by
      apply mass_zero_nonneg (z L l)
      intro i hi
      rcases lx hi with g | g
      · exact Int.le_of_eq g.2.symm
      · exact Int.le_of_lt g
    constructor
    · intro i hi
      exact ((lx hi).resolve_right (by rw [m i hi]; omega)).1
    · exact fun ⟨i, hi, ne⟩ => ne (m i hi)
  · intro U u xu
    have zero : mass w Uᶜ = 0 := by rw [mass_compl, z full h.full, z U u]; rfl
    have m : ∀ i, Uᶜ i → w i = 0 := by
      apply mass_zero_nonpos zero
      intro i hi
      exact Int.le_of_not_gt (fun p => hi (xu (.inr p)))
    exact ⟨fun i di => byContradiction fun ne => ne (xu (.inl ⟨di, m i ne⟩)),
      fun i vi => byContradiction fun ne => vi (m i ne)⟩

/-- Partial rows and one total row suffice on any subset of S.
Additional equations are allowed for the one-sided lemma. -/
theorem balance_extra (F : Family α) (rs : R ⊑ S) (extra : List (Set α)) :
    ∃ w : Vector α, supp w ⊑ R ∧ card R ≤ card (supp w) + cost F S + extra.length ∧
      (∀ A, F A → mass w A = 0) ∧ (∀ A, A ∈ extra → mass w A = 0) := by
  let rows := (full :: elems (Part F S)) ++ extra
  obtain ⟨w, wr, bound, z⟩ := solve_rows R rows
  refine ⟨w, wr, ?_, ?_, fun A ha => z A (List.mem_append.mpr (.inr ha))⟩
  · simpa [cost, card, rows, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
  · intro A a
    by_cases m : S ⊑ A
    · have e : mass w A = mass w full :=
        mass_eq fun i hi => iff_of_true (m (rs (wr hi))) trivial
      rw [e]
      exact z full (List.mem_append.mpr (.inl (List.mem_cons_self ..)))
    by_cases e : Hits A S
    · exact z A (List.mem_append.mpr (.inl (List.mem_cons_of_mem _
        (mem_elems.mpr ⟨a, e, m⟩))))
    exact mass_vanish fun i hi => byContradiction fun ne => e ⟨i, hi, rs (wr ne)⟩

theorem balance (F : Family α) (rs : R ⊑ S) {b : Nat}
    (large : cost F S + b < card R) :
    ∃ V, V ⊑ R ∧ b < card V ∧ Balanced F V := by
  obtain ⟨w, wr, bound, z, _⟩ := balance_extra F rs []
  simp only [List.length_nil] at bound
  exact ⟨supp w, wr, by omega, w, rfl, z⟩

end
end Saturation

/-! ## Cycle -/

/-! Lemma 2. An inclusion-minimal set of vertices without a sink plays the
role of a shortest directed cycle. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {R S V A B C D T L U Q P X Y : Set α} {i : α}

def Carr (F : Family α) (V : Set α) (C : Set α) : Prop :=
  ∃ i, V i ∧ Carrier F i C
def Avoid (F : Family α) (V : Set α) (Q : Set α) : Prop :=
  ∃ i, V i ∧ Avoider F i Q

theorem Carr.mem (h : Carr F V C) : F C :=
  let ⟨_, _, c⟩ := h
  c.mem
theorem Avoid.mem (h : Avoid F V Q) : F Q :=
  let ⟨_, _, q⟩ := h
  q.mem
theorem Carr.hit (h : Carr F V C) : Hits C V :=
  let ⟨i, vi, c⟩ := h
  ⟨i, c.has, vi⟩
theorem Avoid.miss (h : Avoid F V Q) : ¬ V ⊑ Q :=
  let ⟨_, vi, q⟩ := h
  not_sub vi q.lacks
theorem Carr.flip (h : Carr F V C) : Avoid Fᵈ V Cᶜ :=
  let ⟨i, vi, c⟩ := h
  ⟨i, vi, c.flip⟩
theorem Avoid.flip (h : Avoid F V Q) : Carr Fᵈ V Qᶜ :=
  let ⟨i, vi, q⟩ := h
  ⟨i, vi, q.flip⟩

def Big (F : Family α) (V T : Set α) : Prop :=
  ∀ ⦃Y⦄, F Y → ¬ V ⊑ Y → Y ⊑ T

def High (F : Family α) (V Q : Set α) : Prop :=
  ∀ ⦃U⦄, F U → Q ⊏ U → V ⊑ U

def Strong (F : Family α) (V Q : Set α) : Prop :=
  ∀ ⦃U⦄, F U → Q ⊏ U → Big F V U

private structure Good (F : Family α) (V Q : Set α) : Prop where
  q : Avoid F V Q
  hit : Hits Q V
  high : High F V Q
  strong : Strong F V Q

private structure ArrowData (F : Family α) (V Q Y : Set α) : Prop where
  mem : F Y
  sub : Y ⊑ Q
  hit : Hits Y V
  arms : ∃ A B C, F A ∧ Fork F A Q B C ∧ ¬ Hits B V ∧ ¬ Hits C V ∧ ¬ A ⊑ Y

variable [Listing α]

private theorem data_for (h : Saturated F) (b : Balanced F V)
    (cover : ∀ i, V i → ∃ P, Good F V P ∧ ¬ P i)
    (g : Good F V Q) : ∃ Y, ArrowData F V Q Y := by
  obtain ⟨X, t⟩ := b.test h Q
  have ev : ∃ i, V i := let ⟨i, _, vi⟩ := g.hit; ⟨i, vi⟩
  cases h.witness (t.missing ev) with
  | bottom p ft y xy yt => exact (t.no_bot h g.q.mem g.high p ft y xy yt).elim
  | @top A B C Y a p y ay yx =>
    obtain ⟨yq, hy⟩ := t.top_iso h g.q.mem a p y ay yx
    exact ⟨Y, y, yq, hy, A, B, C, a, t.top p, (t.lo p.fb p.bt).2, (t.lo p.fc p.ct).2, ay⟩
  | @isolated A T d ax xt =>
    have l : ∀ ⦃P⦄, Good F V P → A ⊑ P := by
      intro P p
      rcases h.rule d p.q.mem with ap | pt
      · exact ap
      rcases pt.eq_or with e | e
      · exact d.strict.1.trans (e ▸ refl _)
      · exact (xt (t.take (p.strong d.top e g.q.mem g.q.miss) (p.high d.top e))).elim
    apply False.elim
    apply ax
    apply t.put (l g)
    rintro ⟨i, ai, vi⟩
    obtain ⟨P, p, np⟩ := cover i vi
    exact np (l p ai)
  | @middle L U D l u d lx xu ld du inc ch =>
    have lv := (t.lo l lx).2
    have qu := t.above g.q.miss u xu
    let M : Family α := fun P => Avoid F V P ∧ L ⊑ P ∧ P ⊑ U
    obtain ⟨P, ⟨⟨i, vi, pi⟩, lp, pu⟩, best⟩ := argmin M card
      ⟨Q, g.q, (t.lo l lx).1, qu.1⟩
    obtain ⟨C, p⟩ := pi.partner h
    obtain ⟨j, cj, vj, ne⟩ := b.other p.c.mem p.c.has vi
    obtain ⟨R, r, lr⟩ := avoider_above l (i := j) (fun lj => lv ⟨j, lj, vj⟩)
    have ru := g.strong u qu r.mem (not_sub vj r.lacks)
    have pr := not_sub (p.rest cj ne) r.lacks
    have rp : R ⊏ P := ⟨(ch pi.mem r.mem lp pu lr ru).resolve_left pr, pr⟩
    exact (Nat.not_le_of_lt (card_lt rp) (best R ⟨⟨j, vj, r⟩, lr, ru⟩)).elim

omit [Listing α] in
private theorem arrow_chain (h : Saturated F) (data : ArrowData F V Q Y)
    (dq : F Q) (p : F P) (yp : ¬ Y ⊑ P) : IsChain (fun D => F D ∧ D ⊑ P ∧ ¬ D ⊑ Q) := by
  obtain ⟨A, B, C, a, f, _, _, ay⟩ := data.arms
  intro D E d e
  have dia := f.diamond a dq
  exact h.chain a p data.mem ay yp d.1 e.1
    ((h.rule dia d.1).resolve_right d.2.2) d.2.1
    ((h.rule dia e.1).resolve_right e.2.2) e.2.1

omit [Listing α] in
private theorem arrow_arm (h : Saturated F) (data : ArrowData F V Q Y)
    (p : F P) (yp : ¬ Y ⊑ P) :
    ∃ B, F B ∧ B ⊑ Q ∧ ¬ B ⊑ P ∧ ¬ Hits B V ∧ ¬ B ⊑ Y := by
  obtain ⟨A, B, C, a, f, bv, cv, ay⟩ := data.arms
  by_cases bp : B ⊑ P
  · have cp : ¬ C ⊑ P :=
      fun g => f.inc.false_of (h.chain a p data.mem ay yp f.fb f.fc f.ab bp f.ac g)
    exact ⟨C, f.fc, f.ct, cp, cv, fun cy => ay (f.ac.trans cy)⟩
  · exact ⟨B, f.fb, f.bt, bp, bv, fun by' => ay (f.ab.trans by')⟩

/-- No sinkless graph of the indicated form can exist. -/
private theorem no_graph (h : Saturated F) (G : Family α) (Y : Set α → Set α)
    (ex : ∃ Q, G Q) (mem : ∀ Q, G Q → F Q)
    (data : ∀ Q, G Q → ArrowData F V Q (Y Q))
    (out : ∀ Q, G Q → ∃ P, G P ∧ ¬ Y Q ⊑ P) : False := by
  let runs (H : Family α) := ∀ Q, H Q → ∃ P, H P ∧ ¬ Y Q ⊑ P
  let ok (H : Family α) := H ⊑ G ∧ (∃ Q, H Q) ∧ runs H
  obtain ⟨H, ⟨hg, ⟨Q₁, h₁⟩, run⟩, opt⟩ := argmin ok card ⟨G, refl _, ex, out⟩
  have minH (J : Family α) (jh : J ⊏ H) (nj : ∃ Q, J Q) (rj : runs J) : False :=
    Nat.not_le_of_lt (card_lt jh) (opt J ⟨jh.1.trans hg, nj, rj⟩)
  have pred : ∀ Q, H Q → ∃ P, H P ∧ ¬ Y P ⊑ Q ∧
      ∀ D, H D → D ≠ Q → Y P ⊑ D := by
    intro Q hq
    by_contra no
    obtain ⟨T, ht, yt⟩ := run Q hq
    have tq : T ≠ Q := fun e => yt (e.symm ▸ (data _ (hg hq)).sub)
    apply minH (H ∖ₛ single Q) ⟨diff_left _ _, fun s => (s hq).2 rfl⟩ ⟨T, ht, tq⟩
    intro P hp
    by_contra sink
    have sub (D) (hd : H D) (ne : D ≠ Q) : Y P ⊑ D :=
      byContradiction fun e => sink ⟨D, ⟨hd, ne⟩, e⟩
    apply no
    refine ⟨P, hp.1, ?_, sub⟩
    obtain ⟨D, hd, e⟩ := run P hp.1
    by_cases eq : D = Q
    · exact eq ▸ e
    · exact (e (sub D hd eq)).elim
  obtain ⟨Q₀, h₀, edge, priv⟩ := pred Q₁ h₁
  obtain ⟨B, fb, b₀, b₁, bv, by₀⟩ :=
    arrow_arm h (data _ (hg h₀)) (mem _ (hg h₁)) edge
  let J : Family α := fun Q => H Q ∧ ¬ B ⊑ Q
  apply minH J ⟨fun _ z => z.1, fun s => (s h₀).2 b₀⟩ ⟨Q₁, h₁, b₁⟩
  intro Q q
  obtain ⟨D, hd, yd⟩ := run Q q.1
  refine ⟨D, ⟨hd, ?_⟩, yd⟩
  intro bd
  have dq : D ≠ Q := fun e => yd (e.symm ▸ (data _ (hg q.1)).sub)
  have prev : ∃ P, H P ∧ ¬ Y P ⊑ Q ∧ Y P ⊑ D ∧ ¬ B ⊑ Y P := by
    by_cases eq : Q = Q₁
    · subst Q
      exact ⟨Q₀, h₀, edge, priv D hd dq, by₀⟩
    obtain ⟨P, hp, yp, all⟩ := pred Q q.1
    exact ⟨P, hp, yp, all D hd dq, fun bp => b₁ (bp.trans (all Q₁ h₁ (Ne.symm eq)))⟩
  obtain ⟨P, hp, yp, pd, bp⟩ := prev
  have pdat := data _ (hg hp)
  have ch := arrow_chain h (data _ (hg q.1)) (mem _ (hg q.1)) (mem _ (hg hd)) yd
  have yb : Y P ⊑ B := (ch (X := B) (Y := Y P) ⟨fb, bd, q.2⟩ ⟨pdat.mem, pd, yp⟩).resolve_left bp
  exact bv (pdat.hit.mono yb)

/-- Reversed form of the same cycle argument. The two arms above
each vertex contain V, but an upper member outside their top misses
part of V and fails to contain another vertex. -/
theorem no_bottom_graph (h : Saturated F) (G : Family α) (ex : ∃ C, G C)
    (mem : ∀ ⦃C⦄, G C → F C)
    (data : ∀ ⦃C⦄, G C → ∃ Y T B D, F Y ∧ C ⊑ Y ∧ ¬ V ⊑ Y ∧ F T ∧
      Fork F C T B D ∧ V ⊑ B ∧ V ⊑ D ∧ ¬ Y ⊑ T ∧ ∃ E, G E ∧ ¬ E ⊑ Y) : False := by
  have witness (Q : Set α) (q : Gᵈ Q) :
      ∃ Y, ArrowData Fᵈ V Q Y ∧ ∃ P, Gᵈ P ∧ ¬ Y ⊑ P := by
    obtain ⟨Z, T, B, D, z, qz, vz, t, p, vb, vd, zt, E, e, ez⟩ := data (C := Qᶜ) q
    have fork : Fork Fᵈ Tᶜ Q Bᶜ Dᶜ := by simpa using p.flip
    exact ⟨Zᶜ, ⟨toDual z, by simpa using qz.flip, hit_iff.mpr vz,
      Tᶜ, Bᶜ, Dᶜ, toDual t, fork, fun g => hit_iff.mp g vb, fun g => hit_iff.mp g vd,
      fun g => zt (compl_sub.mp g)⟩, Eᶜ, toDual e, fun g => ez (compl_sub.mp g)⟩
  obtain ⟨Y, hy⟩ := choose_on Gᵈ
    (fun Q Z => ArrowData Fᵈ V Q Z ∧ ∃ P, Gᵈ P ∧ ¬ Z ⊑ P) witness
  obtain ⟨C, c⟩ := ex
  exact no_graph h.flip Gᵈ Y ⟨Cᶜ, toDual c⟩ (fun Q q => mem (C := Qᶜ) q)
    (fun _ q => (hy _ q).1) (fun _ q => (hy _ q).2)

/-- Lemma 2. -/
theorem no_strong_cover (h : Saturated F) (b : Balanced F V) (nv : ∃ i, V i)
    (cover : ∀ i, V i → ∃ Q, Avoider F i Q ∧ Hits Q V ∧ High F V Q ∧ Strong F V Q) : False := by
  have ex (i) (vi : V i) : ∃ P, Good F V P ∧ ¬ P i := by
    obtain ⟨Q, q, hit, high, big⟩ := cover i vi
    exact ⟨Q, ⟨⟨i, vi, q⟩, hit, high, big⟩, q.lacks⟩
  obtain ⟨Y, data⟩ := choose_on (Good F V) (ArrowData F V) (fun _ => data_for h b ex)
  obtain ⟨i, vi⟩ := nv
  obtain ⟨Q, q, _⟩ := ex i vi
  apply no_graph h (Good F V) Y ⟨Q, q⟩ (fun _ g => g.q.mem) data
  intro P p
  obtain ⟨j, yj, vj⟩ := (data P p).hit
  obtain ⟨D, d, gj⟩ := ex j vj
  exact ⟨D, d, not_sub yj gj⟩

end
end Saturation

/-! ## Arms -/

/-! The configuration behind (4), also used in the intersection argument. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α}
  {A B C D E H K L M T U W : Set α}

structure Anchor (F : Family α) (A T C : Set α) : Prop where
  d : Diamond F A T
  c : F C
  out : ¬ C ⊑ T
  chain : Chain F A C

theorem Anchor.base (a : Anchor F A T C) (h : Saturated F) : A ⊏ C :=
  ⟨(h.rule a.d a.c).resolve_right a.out, fun ca => a.out (ca.trans a.d.strict.1)⟩

theorem Anchor.across (a : Anchor F A T C) (b : Anchor F L U D)
    (h : Saturated F) (lc : ¬ L ⊑ C) : C ⊑ U :=
  (h.rule b.d a.c).resolve_left lc

theorem Anchor.cross_chain (a : Anchor F A T C) (b : Anchor F L U D)
    (h : Saturated F) (ad : ¬ A ⊑ D) : Chain F A U :=
  h.chain a.d.bot b.d.top b.c ad b.out

theorem Anchor.cross_inc (a : Anchor F A T C) (b : Anchor F L U D)
    (h : Saturated F) (ad : ¬ A ⊑ D) (lc : ¬ L ⊑ C) : T ⋈ U :=
  ⟨fun tu => b.out ((b.across a h ad).trans tu),
   fun ut => a.out ((a.across b h lc).trans ut)⟩

private theorem reach (a : Anchor F A T C) (b : Anchor F L U D)
    (h : Saturated F) (ad : ¬ A ⊑ D) (lc : ¬ L ⊑ C)
    (k : F H) (ah : A ⊑ H) (ht : H ⊑ T) (hc : ¬ H ⊑ C) : D ⊑ H := by
  have n : ¬ H ⊑ U := by
    intro hu
    have e := (a.cross_chain b h ad) k a.c ah hu (a.base h).1 (a.across b h lc)
    exact a.out ((e.resolve_left hc).trans ht)
  have lh := (h.rule b.d k).resolve_right n
  have e := (b.cross_chain a h lc) k b.c lh ht (b.base h).1 (b.across a h ad)
  exact e.resolve_left fun hd => ad (ah.trans hd)

structure Arms (F : Family α) (A T C B H : Set α) : Prop where
  fork : Fork F A T B H
  low : B ⊏ C
  out : ¬ C ⊑ H
  high : ∀ ⦃L U D⦄, Anchor F L U D → ¬ A ⊑ D → ¬ L ⊑ C → D ⊑ H

theorem Anchor.arms (a : Anchor F A T C) (b : Anchor F L U D)
    (h : Saturated F) (ad : ¬ A ⊑ D) (lc : ¬ L ⊑ C) :
    ∃ B H, Arms F A T C B H := by
  obtain ⟨X, Y, p⟩ := a.d.arms
  have ex : ∃ B H, Fork F A T B H ∧ ¬ H ⊑ C := by
    by_cases e : Y ⊑ C
    · exact ⟨Y, X, p.swap, fun g => p.inc.false_of (a.chain p.fb p.fc p.ab g p.ac e)⟩
    · exact ⟨X, Y, p, e⟩
  obtain ⟨B, H, f, n⟩ := ex
  have hi : ∀ ⦃L U D⦄, Anchor F L U D → ¬ A ⊑ D → ¬ L ⊑ C → D ⊑ H :=
    fun _ _ _ z az zc => reach a z h az zc f.fc f.ac f.ct n
  have bc : B ⊑ C := by
    by_contra g
    have db := reach a b h ad lc f.fb f.ab f.bt g
    have e := (b.cross_chain a h lc) f.fb f.fc
      ((b.base h).1.trans db) f.bt ((b.base h).1.trans (hi b ad lc)) f.ct
    exact f.inc.false_of e
  exact ⟨B, H, f, ⟨bc, fun cb => a.out (cb.trans f.bt)⟩, fun ch => a.out (ch.trans f.ct), hi⟩

theorem Arms.incomp (a : Arms F A T C B H) (b : Arms F L U D M K)
    (x : Anchor F A T C) (y : Anchor F L U D) (ad : ¬ A ⊑ D) (lc : ¬ L ⊑ C) :
    H ⋈ K :=
  ⟨fun hk => b.out ((a.high y ad lc).trans hk), fun kh => a.out ((b.high x lc ad).trans kh)⟩

/-- When the low arm lies in a carrier, the high arm is forced below
every strict upper member of a partner. -/
theorem Arms.forced {i : α} {Q : Set α} (a : Arms F A T C B H)
    (h : Saturated F) (p : Partner F i C Q) (ne : ¬ Edge F i)
    (u : F U) (qu : Q ⊏ U) : H ⊑ U :=
  (h.rule (p.diamond ne a.fork.fb u a.low qu) a.fork.fc).resolve_left a.fork.inc.1

end
end Saturation

/-! ## Anchors -/

/-! Lemma 3. A family of chains based at diamond bottoms. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} {F : Family α} {S R W V I Q U D : Set α}
  {a t c : α → Set α} {f g i j : α}

structure System (F : Family α) (R : Set α) (a t c : α → Set α) : Prop where
  car : ∀ ⦃i⦄, R i → Carrier F i (c i)
  dia : ∀ ⦃i⦄, R i → Diamond F (a i) (t i)
  out : ∀ ⦃i⦄, R i → ¬ c i ⊑ t i
  ch : ∀ ⦃i⦄, R i → Chain F (a i) (c i)
  apart : ∀ ⦃i j⦄, R i → R j → c i ⋈ c j → ¬ a i ⊑ c j
  above : ∀ ⦃l i j⦄, R l → R i → R j → c l ⊑ c i → c l ⊑ c j →
    c i ⊑ c j ∨ c j ⊑ c i

theorem System.anchor (s : System F R a t c) (ri : R i) : Anchor F (a i) (t i) (c i) :=
  ⟨s.dia ri, (s.car ri).mem, s.out ri, s.ch ri⟩

theorem System.across (s : System F R a t c) (h : Saturated F)
    (ri : R i) (rj : R j) (inc : c i ⋈ c j) : c i ⊑ t j :=
  (s.anchor ri).across (s.anchor rj) h (s.apart rj ri inc.symm)

theorem System.arms (s : System F R a t c) (h : Saturated F)
    (ri : R i) (rj : R j) (inc : c i ⋈ c j) :
    ∃ B H, Arms F (a i) (t i) (c i) B H :=
  (s.anchor ri).arms (s.anchor rj) h (s.apart ri rj inc) (s.apart rj ri inc.symm)

private def Leaf (R : Set α) (c : α → Set α) (f : α) : Prop :=
  R f ∧ ∀ ⦃i⦄, R i → c i ⊑ c f → c f ⊑ c i

private theorem leaf_inc (l : Leaf R c f) (ri : R i) (n : ¬ c f ⊑ c i) : c i ⋈ c f :=
  ⟨fun e => n (l.2 ri e), n⟩

variable [Listing α]

private theorem leaf_below (c : α → Set α) (ri : R i) :
    ∃ f, Leaf R c f ∧ c f ⊑ c i := by
  obtain ⟨f, ⟨rf, fi⟩, opt⟩ := argmin (fun j => R j ∧ c j ⊑ c i) (fun j => card (c j))
    ⟨i, ri, refl _⟩
  refine ⟨f, ⟨rf, ?_⟩, fi⟩
  intro j rj jf
  exact Or.resolve_right jf.eq_or (fun lt => Nat.not_le_of_lt (card_lt lt)
    (opt j ⟨rj, jf.trans fi⟩)) ▸ refl _


/-- The exceptional clusters are the whole set of minimal carriers and
the two parts of a partition into clusters, if that partition exists. -/
private def PairCover (R : Set α) (c : α → Set α) (i j : α) : Prop :=
  ∀ ⦃f⦄, Leaf R c f → c f ⊑ c i ∨ c f ⊑ c j

private def Exceptional (R : Set α) (c : α → Set α) (i : α) : Prop :=
  ∃ j, R j ∧ (i = j ∨ c i ⋈ c j) ∧ PairCover R c i j

omit [Listing α] in
private theorem regular_pick (ri : R i) (rj : R j) (n : ¬ Exceptional R c i)
    (test : i = j ∨ c i ⋈ c j) :
    ∃ f, Leaf R c f ∧ c i ⋈ c f ∧ c j ⋈ c f := by
  by_contra no
  apply n
  refine ⟨j, rj, test, ?_⟩
  intro f lf
  exact or_iff_not_imp_left.mpr fun fi => byContradiction fun fj =>
    no ⟨f, lf, leaf_inc lf ri fi, leaf_inc lf rj fj⟩

private theorem paired_cover (s : System F R a t c) (ri : R i) (rj : R j)
    (ei : Exceptional R c i) (ej : Exceptional R c j) (inc : c i ⋈ c j) :
    PairCover R c i j := by
  intro f lf
  by_contra no
  have fi : ¬ c f ⊑ c i := fun m => no (.inl m)
  have fj : ¬ c f ⊑ c j := fun m => no (.inr m)
  obtain ⟨x, rx, incx, coverx⟩ := ei
  obtain ⟨y, ry, incy, covery⟩ := ej
  have fx := (coverx lf).resolve_left fi
  have fy := (covery lf).resolve_left fj
  have ix := incx.resolve_left fun e => fi (e.symm ▸ fx)
  have jy := incy.resolve_left fun e => fj (e.symm ▸ fy)
  obtain ⟨u, lu, ui⟩ := leaf_below c ri
  obtain ⟨v, lv, vj⟩ := leaf_below c rj
  have uy := (covery lu).resolve_left (fun uj => inc.false_of (s.above lu.1 ri rj ui uj))
  have vx := (coverx lv).resolve_left (fun vi => inc.false_of (s.above lv.1 ri rj vi vj))
  have iy := (s.above lu.1 ri ry ui uy).resolve_right fun yi => fi (fy.trans yi)
  have jx := (s.above lv.1 rj rx vj vx).resolve_right fun xj => fj (fx.trans xj)
  exact (s.above lf.1 rx ry fx fy).elim (fun xy => jy.1 (jx.trans xy))
    (fun yx => ix.1 (iy.trans yx))

private theorem below_pair {l : α} (s : System F R a t c) (ri : R i) (rj : R j)
    (rl : R l) (cov : PairCover R c i j) (n : ¬ Exceptional R c l) :
    c l ⊑ c i ∨ c l ⊑ c j := by
  by_contra no
  have li : ¬ c l ⊑ c i := fun h => no (.inl h)
  have lj : ¬ c l ⊑ c j := fun h => no (.inr h)
  obtain ⟨f, lf, fl⟩ := leaf_below c rl
  have alt : c i ⊑ c l ∨ c j ⊑ c l :=
    (cov lf).imp (fun fi => (s.above lf.1 ri rl fi fl).resolve_right li)
      (fun fj => (s.above lf.1 rj rl fj fl).resolve_right lj)
  apply n
  by_cases il : c i ⊑ c l
  · by_cases jl : c j ⊑ c l
    · exact ⟨l, rl, .inl rfl, fun _ le => (cov le).imp (fun h => h.trans il) (fun h => h.trans jl)⟩
    · exact ⟨j, rj, .inr ⟨lj, jl⟩, fun _ le => (cov le).imp_left fun h => h.trans il⟩
  have jl := alt.resolve_left il
  exact ⟨i, ri, .inr ⟨li, il⟩, fun _ le => (cov le).symm.imp_left fun h => h.trans jl⟩

private def Shared (F : Family α) (R : Set α) (c : α → Set α) (i : α) (Q : Set α) : Prop :=
  ∃ j, R j ∧ i ≠ j ∧ Partner F j (c j) Q

private def Reserve (F : Family α) (S R : Set α) (c : α → Set α) (i : α) : Prop :=
  Exceptional R c i ∨ ∃ Q, Partner F i (c i) Q ∧ Part F S Q ∧ ¬ Shared F R c i Q

private structure Frame (F : Family α) (S R W : Set α) (a t c : α → Set α) : Prop where
  h : Saturated F
  clean : Clean F S
  rs : R ⊑ S
  s : System F R a t c
  wr : W ⊑ R
  keep : ∀ ⦃i⦄, W i → ¬ Reserve F S R c i

variable (z : Frame F S R W a t c)
include z

omit [Listing α] in
private theorem Frame.reg (wi : W i) : ¬ Exceptional R c i := fun e => z.keep wi (.inl e)

omit [Listing α] in
private theorem Frame.shared_above (wi : W i) (p : Partner F i (c i) Q)
    (sq : Shared F R c i Q) (u : F U) (qu : Q ⊏ U) : W ⊑ U ∧ Big F W U := by
  obtain ⟨j, rj, ne, q⟩ := sq
  have ri := z.wr wi
  have inc := p.inc_of_shared q ne
  obtain ⟨B, H, x⟩ := z.s.arms z.h ri rj inc
  obtain ⟨E, K, y⟩ := z.s.arms z.h rj ri inc.symm
  have hu := x.forced z.h p (z.clean (z.rs ri)) u qu
  have ku := y.forced z.h q (z.clean (z.rs rj)) u qu
  have hk := x.incomp y (z.s.anchor ri) (z.s.anchor rj)
    (z.s.apart ri rj inc) (z.s.apart rj ri inc.symm)
  have top (l : α) (rl : R l) (il : c i ⋈ c l) (jl : c j ⋈ c l) : t l ⊑ U := by
    have lh := x.high (z.s.anchor rl) (z.s.apart ri rl il) (z.s.apart rl ri il.symm)
    have lk := y.high (z.s.anchor rl) (z.s.apart rj rl jl) (z.s.apart rl rj jl.symm)
    have dia : Diamond F (c l) U :=
      ⟨(z.s.car rl).mem, u, H, K, x.fork.fc, y.fork.fc, lh, lk, hu, ku, hk⟩
    exact (z.h.rule dia (z.s.dia rl).top).resolve_left (z.s.anchor rl).out
  obtain ⟨f, lf, fi, fj⟩ := regular_pick ri rj (z.reg wi) (.inr inc)
  have rf := lf.1
  have fu := top f rf fi fj
  have leaf_top (g : α) (lg : Leaf R c g) : t g ⊑ U := by
    have rg := lg.1
    by_cases fg : c f ⊑ c g
    · have gf := lg.2 rf fg
      exact top g rg (show c i ⋈ c g from (fg.anti gf) ▸ fi)
        (show c j ⋈ c g from (fg.anti gf) ▸ fj)
    have gf := leaf_inc lf rg fg
    have gt := z.s.across z.h rg rf gf
    have d : Diamond F (c g) U := by
      by_cases gi : c g ⊑ c i
      · have gj := leaf_inc lg rj fun e => inc.false_of (z.s.above rg ri rj gi e)
        have gk := y.high (z.s.anchor rg) (z.s.apart rj rg gj) (z.s.apart rg rj gj.symm)
        have fk := y.high (z.s.anchor rf) (z.s.apart rj rf fj) (z.s.apart rf rj fj.symm)
        have jt := z.s.across z.h rj rf fj
        exact ⟨(z.s.car rg).mem, u, K, t f, y.fork.fc, (z.s.dia rf).top, gk, gt, ku, fu,
          fun kt => (z.s.anchor rf).out (fk.trans kt), fun tk => y.out (jt.trans tk)⟩
      · have ig := leaf_inc lg ri gi
        have gh := x.high (z.s.anchor rg) (z.s.apart ri rg ig) (z.s.apart rg ri ig.symm)
        have fh := x.high (z.s.anchor rf) (z.s.apart ri rf fi) (z.s.apart rf ri fi.symm)
        have it := z.s.across z.h ri rf fi
        exact ⟨(z.s.car rg).mem, u, H, t f, x.fork.fc, (z.s.dia rf).top, gh, gt, hu, fu,
          fun ht => (z.s.anchor rf).out (fh.trans ht), fun th => x.out (it.trans th)⟩
    exact (z.h.rule d (z.s.dia rg).top).resolve_left (z.s.anchor rg).out
  have dia (l : α) (wl : W l) : Diamond F (c l) U := by
    obtain ⟨r, lr, ilr, _⟩ := regular_pick (z.wr wl) (z.wr wl) (z.reg wl) (.inl rfl)
    obtain ⟨s, ls, ils, irs⟩ := regular_pick (z.wr wl) lr.1 (z.reg wl) (.inr ilr)
    have inc' := (z.s.anchor lr.1).cross_inc (z.s.anchor ls.1) z.h
      (z.s.apart lr.1 ls.1 irs) (z.s.apart ls.1 lr.1 irs.symm)
    exact ⟨(z.s.car (z.wr wl)).mem, u, t r, t s, (z.s.dia lr.1).top, (z.s.dia ls.1).top,
      z.s.across z.h (z.wr wl) lr.1 ilr, z.s.across z.h (z.wr wl) ls.1 ils,
      leaf_top r lr, leaf_top s ls, inc'⟩
  refine ⟨fun l wl => (dia l wl).strict.1 (z.s.car (z.wr wl)).has, ?_⟩
  intro Y fy miss
  obtain ⟨l, wl, ny⟩ := exists_diff miss
  exact (z.h.rule (dia l wl) fy).resolve_left (not_sub (z.s.car (z.wr wl)).has ny)

private theorem Frame.bound : card W ≤ cost F W := by
  by_contra no
  obtain ⟨V, vw, nv, b⟩ := balance F (refl W) (b := 0) (by omega)
  have vs := (vw.trans z.wr).trans z.rs
  have own (i) (vi : V i) (Q) (p : Partner F i (c i) Q) : Hits Q V ∧ Shared F R c i Q := by
    obtain ⟨j, cj, vj, ne⟩ := b.other p.c.mem p.c.has vi
    have qj := p.rest cj ne
    have ps : Part F S Q := ⟨p.q.mem, ⟨j, qj, vs vj⟩, not_sub (vs vi) p.q.lacks⟩
    exact ⟨⟨j, qj, vj⟩, byContradiction fun n => z.keep (vw vi) (.inr ⟨Q, p, ps, n⟩)⟩
  apply no_strong_cover z.h b (card_pos.mp nv)
  intro i vi
  obtain ⟨Q, p⟩ := (z.s.car (z.wr (vw vi))).partner z.h
  obtain ⟨qv, sq⟩ := own i vi Q p
  exact ⟨Q, p.q, qv,
    fun _ u qu => vw.trans (z.shared_above (vw vi) p sq u qu).1,
    fun _ u qu _ y n =>
      (z.shared_above (vw vi) p sq u qu).2 y (fun wy => n (vw.trans wy))⟩

omit z


/-- A removed index is charged to a partial partner or to the empty
trace. Nonexceptional removed indices use partners that serve no other
index. -/
private structure Charge (F : Family α) (S R : Set α) (c : α → Set α)
    (Y : Set α) (i : α) : Prop where
  ri : R i
  miss : ¬ Y i
  rest : ∀ ⦃j⦄, S j → c i j → j ≠ i → Y j
  part : Y = empty ∨ Partner F i (c i) Y
  kind : Exceptional R c i ∨ (Y ≠ empty ∧ ¬ Shared F R c i Y)

private def slots (F : Family α) (S : Set α) := add (Part F S) empty

private theorem slots_size (F : Family α) (S : Set α) : card (slots F S) = cost F S := by
  unfold slots cost
  apply card_add_eq
  rintro ⟨_, ⟨i, x, _⟩, _⟩
  exact x

private def needed (F : Family α) (W : Set α) : Family α :=
  fun Y => (∃ i, W i) ∧ slots F W Y

omit [Listing α] in
private theorem Charge.exceptional (b : Charge F S R c Q i) (d : Charge F S R c Q j)
    (ne : i ≠ j) : Exceptional R c i := by
  rcases b.kind with e | ⟨n, nn⟩
  · exact e
  exact (nn ⟨j, d.ri, ne, d.part.resolve_left n⟩).elim

omit [Listing α] in
private theorem Charge.inc (r : R ⊑ S) (s : System F R a t c)
    (b : Charge F S R c Q i) (d : Charge F S R c Q j) (ne : i ≠ j) :
    c i ⋈ c j :=
  ⟨fun ij => b.miss (d.rest (r b.ri) (ij (s.car b.ri).has) ne),
   fun ji => d.miss (b.rest (r d.ri) (ji (s.car d.ri).has) ne.symm)⟩

include z

private theorem Frame.two_charges (b : Charge F S R c Q i) (d : Charge F S R c Q j)
    (ne : i ≠ j) : ¬ needed F W Q ∧ Charge F S R c Q ⊑ add (single i) j := by
  have ei := b.exceptional d ne
  have ej := d.exceptional b ne.symm
  have cover := paired_cover z.s b.ri d.ri ei ej (Charge.inc z.rs z.s b d ne)
  have wq : W ⊑ Q := by
    intro l wl
    have rl := z.wr wl
    have sl := z.rs rl
    have cl := (z.s.car rl).has
    have reg := z.reg wl
    rcases below_pair z.s b.ri d.ri rl cover reg with li | lj
    · exact b.rest sl (li cl) (fun e => reg (e.symm ▸ ei))
    · exact d.rest sl (lj cl) (fun e => reg (e.symm ▸ ej))
  constructor
  · rintro ⟨⟨l, wl⟩, pq | rfl⟩
    · exact pq.2.2 wq
    · exact wq wl
  · intro l e
    by_contra no
    have li := Charge.inc z.rs z.s e b (fun h => no (.inl h))
    have lj := Charge.inc z.rs z.s e d (fun h => no (.inr h))
    obtain ⟨f, lf, fl⟩ := leaf_below c e.ri
    exact (cover lf).elim (fun fi => li.false_of (z.s.above lf.1 e.ri b.ri fl fi))
      (fun fj => lj.false_of (z.s.above lf.1 e.ri d.ri fl fj))

private theorem Frame.capacity (Q : Set α) :
    card (Charge F S R c Q) + tick (needed F W Q) ≤ 2 := by
  by_cases ex : ∃ i j, Charge F S R c Q i ∧ Charge F S R c Q j ∧ i ≠ j
  · obtain ⟨i, j, b, d, ne⟩ := ex
    obtain ⟨n, sub⟩ := z.two_charges b d ne
    have le := Nat.le_trans (card_mono sub) (card_add (single i) j)
    have ci := card_one i
    rw [tick, if_neg n]
    omega
  · have le : card (Charge F S R c Q) ≤ 1 := by
      by_cases nz : 0 < card (Charge F S R c Q)
      · obtain ⟨i, b⟩ := card_pos.mp nz
        have sub : Charge F S R c Q ⊑ single i :=
          fun j d => byContradiction fun ne => ex ⟨j, i, d, b, ne⟩
        exact Nat.le_trans (card_mono sub) (card_one i)
      · omega
    exact Nat.add_le_add le (tick_le _)

private theorem Frame.capacity_sep {H : Family α}
    (sep : ∀ ⦃i Q⦄, R i → Partner F i (c i) Q → ¬ H Q) (Q : Set α) :
    card (Charge F S R c Q) + tick (needed F W Q) + tick ((Part F S ∩ₛ H) Q) ≤ 2 := by
  by_cases hit : (Part F S ∩ₛ H) Q
  · have no : ¬ 0 < card (Charge F S R c Q) := by
      intro g
      obtain ⟨i, b⟩ := card_pos.mp g
      rcases b.part with rfl | p
      · obtain ⟨_, hi, _⟩ := hit.1.2.1
        exact hi
      · exact sep b.ri p hit.2
    have e := tick_le (needed F W Q)
    have f := tick_le ((Part F S ∩ₛ H) Q)
    omega
  · have cap := z.capacity Q
    have g : tick ((Part F S ∩ₛ H) Q) = 0 := if_neg hit
    omega

private theorem Frame.pay (ri : R i) (b : Reserve F S R c i) :
    ∃ Q, slots F S Q ∧ Charge F S R c Q i := by
  rcases b with e | ⟨Q, p, ps, unique⟩
  · obtain ⟨Q, p⟩ := (z.s.car ri).partner z.h
    by_cases hit : Hits Q S
    · exact ⟨Q, .inl ⟨p.q.mem, hit, not_sub (z.rs ri) p.q.lacks⟩, ri, p.q.lacks,
        fun _ _ cj ne => p.rest cj ne, .inr p, .inl e⟩
    · exact ⟨empty, .inr rfl, ri, fun g => g,
        fun j sj cj ne => hit ⟨j, p.rest cj ne, sj⟩, .inl rfl, .inl e⟩
  · obtain ⟨j, qj, _⟩ := ps.2.1
    have n : Q ≠ empty := fun eq => show (empty : Set α) j from eq ▸ qj
    exact ⟨Q, .inl ps, ri, p.q.lacks, fun _ _ cj ne => p.rest cj ne,
      .inr p, .inr ⟨n, unique⟩⟩

private theorem Frame.remaining : card W ≤ card (needed F W) := by
  by_cases ne : ∃ i, W i
  · have e : needed F W = slots F W := setext fun _ => ⟨And.right, fun h => ⟨ne, h⟩⟩
    rw [e, slots_size]
    exact z.bound
  have g := mt card_pos.mp ne
  omega

omit [Listing α] in
private theorem Frame.sub : needed F W ⊑ slots F S := by
  rintro Q ⟨_, p | e⟩
  · obtain ⟨q, ⟨j, qj, wj⟩, m⟩ := p
    exact .inl ⟨q, ⟨_, qj, z.rs (z.wr wj)⟩, fun sq => m ((z.wr.trans z.rs).trans sq)⟩
  · exact .inr e

omit z

/-- Lemma 3. Each partner slot pays for at most two coordinates,
and at most one if that slot is needed by the remaining set. -/
theorem anchor_bound_sep {H : Family α} (h : Saturated F) (clean : Clean F S) (rs : R ⊑ S)
    (sep : ∀ ⦃i Q⦄, R i → Partner F i (c i) Q → ¬ H Q)
    (s : System F R a t c) : card R + card (Part F S ∩ₛ H) ≤ 2 * cost F S := by
  let W := R ∖ₛ Reserve F S R c
  have z : Frame F S R W a t c := ⟨h, clean, rs, s, diff_left _ _, fun _ hi => hi.2⟩
  have sub : (Part F S ∩ₛ H) ⊑ slots F S := fun _ g => .inl g.1
  have le := total_bound (A := slots F S) (fun Q _ => z.capacity_sep sep Q)
  rw [total_add, total_add, total_sub z.sub, total_sub sub, slots_size] at le
  have paid : card (R ∩ₛ Reserve F S R c) ≤
      total (slots F S) (fun Q => card (Charge F S R c Q)) :=
    total_cover fun _ g => z.pay g.1 g.2
  have rem := z.remaining
  have count : card R ≤ card (R ∩ₛ Reserve F S R c) + card W := card_split _ _
  omega

end
end Saturation

/-! ## Low -/

/-! Application of Lemma 3 to a fixed upper member and to low tops. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} [Listing α] {F H : Family α} {R S W X G T E : Set α}

private theorem common_upper (h : Saturated F) (clean : Clean F S) (rs : R ⊑ S)
    (ex : ∀ i, R i → ∃ A T C, Carrier F i C ∧ C ⊑ G ∧ Diamond F A T ∧ ¬ C ⊑ T ∧
      Chain F A G ∧ ∀ Q, Partner F i C Q → ¬ H Q) :
    card R + card (Part F S ∩ₛ H) ≤ 2 * cost F S := by
  let choices (i : α) (p : Set α × Set α × Set α) :=
    Carrier F i p.2.2 ∧ p.2.2 ⊑ G ∧ Diamond F p.1 p.2.1 ∧ ¬ p.2.2 ⊑ p.2.1 ∧
      Chain F p.1 G ∧ ∀ Q, Partner F i p.2.2 Q → ¬ H Q
  obtain ⟨p, hp⟩ := choose_on R choices (by
    intro i ri
    obtain ⟨A, T, C, x⟩ := ex i ri
    exact ⟨(A,T,C), x⟩)
  let a (i : α) := (p i).1
  let t (i : α) := (p i).2.1
  let c (i : α) := (p i).2.2
  have car : ∀ i, R i → Carrier F i (c i) := fun i hi => (hp i hi).1
  have mem : ∀ i, R i → c i ⊑ G := fun i hi => (hp i hi).2.1
  have dia : ∀ i, R i → Diamond F (a i) (t i) := fun i hi => (hp i hi).2.2.1
  have miss : ∀ i, R i → ¬ c i ⊑ t i := fun i hi => (hp i hi).2.2.2.1
  have below : ∀ i, R i → a i ⊑ c i := fun i hi =>
    (h.rule (dia i hi) (car i hi).mem).resolve_right (miss i hi)
  have ch : ∀ i, R i → Chain F (a i) G := fun i hi => (hp i hi).2.2.2.2.1
  have sep : ∀ ⦃i Q⦄, R i → Partner F i (c i) Q → ¬ H Q :=
    fun i Q ri p' => (hp i ri).2.2.2.2.2 Q p'
  apply anchor_bound_sep (a := a) (t := t) (c := c) h clean rs sep
  refine ⟨fun _ => car _, fun _ => dia _, fun _ => miss _, ?_, ?_, ?_⟩
  · exact fun i hi => (ch i hi).shrink (refl _) (mem i hi)
  · intro i j hi hj inc aj
    exact inc.false_of (ch i hi (car i hi).mem (car j hj).mem
      (below i hi) (mem i hi) aj (mem j hj))
  · intro l i j hl hi hj li lj
    exact ch l hl (car i hi).mem (car j hj).mem ((below l hl).trans li) (mem i hi)
      ((below l hl).trans lj) (mem j hj)

omit [Listing α] in
theorem part_mono (rs : R ⊑ S) : Part F R ⊑ Part F S := by
  rintro D ⟨d, e, m⟩
  exact ⟨d, (e.symm.mono rs).symm, fun q => m (rs.trans q)⟩

def Unfixed (F : Family α) (W X : Set α) : Set α :=
  fun i => W i ∧ ∃ A T, Diamond F A T ∧ ¬ T i ∧ ¬ A ⊑ X

theorem fixed_bound (h : Saturated F) (clean : Clean F S) (ws : W ⊑ S)
    (x : F X) (g : F G) (xg : ¬ X ⊑ G) (wg : W ⊑ G)
    (sep : ∀ ⦃i Q⦄, Unfixed F W X i → Avoider F i Q → ¬ H Q) :
    card (Unfixed F W X) + card (Part F (Unfixed F W X) ∩ₛ H) ≤
      2 * cost F (Unfixed F W X) := by
  apply common_upper (G := G) h
    (show Clean F (Unfixed F W X) from fun _ hi => clean (ws hi.1)) (refl _)
  rintro i ⟨wi, A, T, d, ti, ax⟩
  obtain ⟨C, c, cg⟩ := carrier_below g (wg wi)
  exact ⟨A, T, C, c, cg, d, not_sub c.has ti, h.chain d.bot g x ax xg,
    fun _ p => sep ⟨wi, A, T, d, ti, ax⟩ p.q⟩

def Thin (F : Family α) (V C : Set α) : Prop :=
  ∀ ⦃L⦄, F L → L ⊏ C → ¬ Hits L V

def Light (F : Family α) (R : Set α) : Set α :=
  fun i => ∃ C, F C ∧ Thin F R C ∧ C i

def Excluded (F : Family α) (S E : Set α) : Family α :=
  Part F S ∩ₛ (fun P => ¬ Thin F E P)

def Low (F : Family α) (R T : Set α) : Prop :=
  F T ∧ ∃ Y, F Y ∧ ¬ Y ⊑ T ∧ ¬ R ⊑ Y

def LowLabels (F : Family α) (R : Set α) : Set α :=
  fun i => R i ∧ ∃ A T, Diamond F A T ∧ A i ∧ Low F R T

private def bottoms (F : Family α) (T : Set α) : Family α := fun A => Diamond F A T

private theorem outside_bound {C Y : Set α} (h : Saturated F) (clean : Clean F S)
    (rs : R ⊑ S) (er : E ⊑ R) (noLow : E ⊑ (LowLabels F R)ᶜ)
    (lt : Low F R T)
    (best : ∀ U, Low F R U → card (bottoms F U) ≤ card (bottoms F T))
    (y : F Y) (yt : ¬ Y ⊑ T)
    (opt : ∀ Q, F Q ∧ ¬ Q ⊑ T ∧ ¬ R ⊑ Q → card Q ≤ card Y)
    (c : F C) (cy : ¬ C ⊑ Y) :
    card (LowLabels F R ∖ₛ C) + card (Excluded F S E) ≤ 2 * cost F S := by
  have eq : (Excluded F S E)ᵈ = Part Fᵈ S ∩ₛ (fun P => ¬ Thin F E P)ᵈ := by
    rw [← dual_part]; rfl
  rw [← cost_dual F S, ← card_dual (Excluded F S E), eq]
  apply common_upper (G := Cᶜ) h.flip clean.flip (fun _ hi => rs hi.1.1)
  rintro i ⟨⟨ri, A, U, d, ai, lu⟩, ci⟩
  obtain ⟨Q, q, cq⟩ := avoider_above c ci
  have aq := not_sub ai q.lacks
  have ex : ∃ B Z, Diamond F B Z ∧ ¬ B ⊑ Q ∧ Chain F C Z ∧ Low F R Z := by
    by_contra no
    have dcu : Diamond F C U := byContradiction fun n => no ⟨A, U, d, aq, chain_of c d.top n, lu⟩
    have qu : Q ⊑ U := (h.rule d q.mem).resolve_left aq
    have yu := (h.rule dcu y).resolve_left cy
    have qy : ¬ Q ⊑ Y := fun g => cy (cq.trans g)
    have inc : Q ⋈ Y := ⟨qy, fun g => Nat.not_le_of_lt (card_lt (show Y ⊏ Q from ⟨g,qy⟩))
      (opt Q ⟨q.mem, fun r => yt (g.trans r), not_sub ri q.lacks⟩)⟩
    have ch := h.chain c lt.1 y cy yt
    have sub : bottoms F T ⊑ bottoms F U := by
      intro L l
      have r : Diamond F L T := l
      have lq : L ⊑ Q := byContradiction fun n => no ⟨L,T,r,n,ch,lt⟩
      exact ⟨r.bot, d.top, Q, Y, q.mem, y, lq, (h.rule r y).resolve_right yt, qu, yu, inc⟩
    have eq := eq_of_size sub (best U lu)
    have a : Diamond F A T :=
      (show bottoms F T A from eq.symm ▸ (show bottoms F U A from d))
    exact no ⟨A,T,a,aq,ch,lt⟩
  obtain ⟨B,Z,m,bq,ch,lz⟩ := ex
  refine ⟨Zᶜ, Bᶜ, Qᶜ, q.flip, cq.flip, m.flip, fun g => bq (compl_sub.mp g),
    ch.flip, ?_⟩
  intro P p notThin
  have mate : Partner F i Pᶜ Q := by simpa using p.flip
  have qz : Q ⊏ Z := ⟨(h.rule m q.mem).resolve_left bq, fun z => bq (m.strict.1.trans z)⟩
  apply notThin
  rintro L l lp ⟨j, lj, ej⟩
  exact noLow ej ⟨er ej, L, Z, mate.diamond (clean (rs ri)) l lz.1 lp qz, lj, lz⟩

/-- Lemma 4. The part inside C is retained for a joint count in the two orientations. -/
theorem low_bound (h : Saturated F) (clean : Clean F S) (rs : R ⊑ S)
    (er : E ⊑ R) (noLow : E ⊑ (LowLabels F R)ᶜ) (light : R ⊑ Light F R) :
    ∃ C, (∀ ⦃i⦄, (LowLabels F R ∩ₛ C) i → Carrier F i C) ∧
      card (LowLabels F R ∖ₛ C) + card (Excluded F S E) ≤ 2 * cost F S := by
  by_cases nz : 0 < card (LowLabels F R)
  · obtain ⟨_, _, _, U, _, _, lu⟩ := card_pos.mp nz
    obtain ⟨T, lt, best⟩ := argmax (Low F R) (fun T => card (bottoms F T)) ⟨U, lu⟩
    obtain ⟨Y, ⟨y, yt, ry⟩, opt⟩ := argmax (fun Y => F Y ∧ ¬ Y ⊑ T ∧ ¬ R ⊑ Y) card lt.2
    obtain ⟨j, rj, yj⟩ := exists_diff ry
    obtain ⟨C, c, thin, cj⟩ := light rj
    refine ⟨C, ?_, outside_bound h clean rs er noLow lt best y yt opt c (not_sub cj yj)⟩
    exact fun i s => ⟨c, s.2, fun _ l lc hi => thin l lc ⟨i, hi, s.1.1⟩⟩
  · refine ⟨empty, fun _ g => False.elim g.2, ?_⟩
    have few := card_mono (diff_left (LowLabels F R) empty)
    have sub : Excluded F S E ⊑ Part F S := meet_left _ _
    have b := card_mono sub
    unfold cost
    omega

end
end Saturation

/-! ## Overlap -/

/-! The joint count for the two choices of an endpoint in Lemma 4. -/

namespace Saturation
open Classical
noncomputable section
variable {α : Type} [Listing α] {F M : Family α} {I J S E C Y D : Set α} {i : α}

private def optionsFor (F : Family α) (S I C : Set α) : Family α :=
  fun Q => Part F S Q ∧ ∃ i, I i ∧ Partner F i C Q

theorem inner_bound (isub : I ⊑ S)
    (ex : ∀ i, I i → ∃ Q, Partner F i C Q ∧ M Q) :
    card I ≤ card (Part F S ∩ₛ M) + 1 := by
  let k := empty :: (elems (Part F S ∩ₛ M)).map (fun Q => Q ∩ₛ S)
  have len : k.length = card (Part F S ∩ₛ M) + 1 := by simp [k, card]
  rw [← len]
  apply card_le_rel (fun i t => ∃ Q, Partner F i C Q ∧ Q ∩ₛ S = t)
  · intro i hi
    obtain ⟨Q, p, mq⟩ := ex i hi
    refine ⟨Q ∩ₛ S, List.mem_cons.mpr ?_, Q, p, rfl⟩
    by_cases hit : Hits Q S
    · have part : Part F S Q := ⟨p.q.mem, hit, not_sub (isub hi) p.q.lacks⟩
      exact .inr (List.mem_map.mpr ⟨Q, mem_elems.mpr ⟨part, mq⟩, rfl⟩)
    · exact .inl (setext fun i => ⟨fun e => hit ⟨i, e⟩, False.elim⟩)
  · rintro i hi j _ _ ⟨Q, p, e⟩ ⟨P, q, d⟩
    exact p.eq_of_trace q (isub hi) (refl _) (e.trans d.symm)

private theorem options_bound (h : Saturated F) (isub : I ⊑ S)
    (car : ∀ ⦃i⦄, I i → Carrier F i C) :
    card I ≤ card (optionsFor F S I C) + 1 := by
  apply inner_bound (M := fun Q => ∃ i, I i ∧ Partner F i C Q) isub
  intro i hi
  obtain ⟨Q, p⟩ := (car hi).partner h
  exact ⟨Q, p, i, hi, p⟩

/-- When D is a partner for i on the C side and every strict upper member
of D contains E, the labels in E outside D fit in the unused places. -/
private theorem overlap_one (h : Saturated F) (isub : I ⊑ S) (es : E ⊑ S)
    (no : ¬ E i) (car : ∀ ⦃t⦄, I t → Carrier F t C)
    (ii : I i) (p : Partner F i C D) (thin : Thin Fᵈ E Dᶜ) :
    card I + card (E ∖ₛ D) ≤ cost F S := by
  let M : Family α := fun Q => Q = D ∨ Q i
  have a : card I ≤ card (Part F S ∩ₛ M) + 1 := by
    apply inner_bound isub
    intro t ti
    by_cases e : t = i
    · subst t
      exact ⟨D, p, .inl rfl⟩
    obtain ⟨Q, q⟩ := (car ti).partner h
    exact ⟨Q, q, .inr (q.rest p.c.has (Ne.symm e))⟩
  have b : card (E ∖ₛ D) ≤ card (Part F S ∖ₛ M) := by
    apply card_le_rel (k := elems (Part F S ∖ₛ M)) (fun t Q => Partner F t Q D)
    · rintro t ⟨te, dt⟩
      have c : Carrier Fᵈ t Dᶜ :=
        ⟨toDual p.q.mem, dt, fun _ l ld lt => thin l ld ⟨t, lt, te⟩⟩
      have d : Avoider F t D := by simpa using c.flip
      obtain ⟨Q, q⟩ := d.partner h
      have qi : ¬ Q i := fun qi => no ((q.only qi p.q.lacks) ▸ te)
      have part : Part F S Q := ⟨q.c.mem, ⟨t, q.c.has, es te⟩, not_sub (isub ii) qi⟩
      exact ⟨Q, mem_elems.mpr ⟨part,
        fun m => m.elim (fun e => dt (e ▸ q.c.has)) qi⟩, q⟩
    · exact fun _ _ _ _ _ u v => v.only u.c.has u.q.lacks
  have slots := card_partition (Part F S) M
  unfold cost
  omega

/-- If a repeated partner D is thin, it is a carrier of all the first
list of coordinates except possibly the one it omits. -/
private theorem thin_overlap {R : Set α} {j : α}
    (h : Saturated F) (isub : I ⊑ S) (jsub : J ⊑ S)
    (ir : I ⊑ R) (jc : ∀ ⦃t⦄, J t → Carrier Fᵈ t Y)
    (ic : ∀ ⦃t⦄, I t → Carrier F t C)
    (p : Partner F i C D) (jj : J j) (q : Partner Fᵈ j Y Dᶜ)
    (thin : Thin F R D) : card I + card J ≤ cost F S + 2 := by
  let A := I ∖ₛ single j
  have nd : ¬ A j := fun x => x.2 rfl
  have th : Thin F A D := fun _ l le hit =>
    thin l le (hit.symm.mono ((diff_left I _).trans ir)).symm
  have c := overlap_one (E := A) h.flip jsub ((diff_left _ _).trans isub) nd jc jj q
    (show Thin Fᵈᵈ A Dᶜᶜ by simpa using th)
  rw [cost_dual] at c
  have sub : I ⊑ add (add (A ∖ₛ Dᶜ) i) j := by
    intro t it
    by_cases e : t = j
    · exact .inr e
    by_cases eq : t = i
    · exact .inl (.inr eq)
    exact .inl (.inl ⟨⟨it,e⟩, fun g => g (p.rest (ic it).has eq)⟩)
  have s1 := card_mono sub
  have s2 := card_add (add (A ∖ₛ Dᶜ) i) j
  have s3 := card_add (A ∖ₛ Dᶜ) i
  omega

theorem inside_bound {R B : Set α} (h : Saturated F) (isub : I ⊑ S) (jsub : J ⊑ S)
    (es : E ⊑ S) (ei : E ⊑ Iᶜ) (ej : E ⊑ Jᶜ) (eb : card E ≤ cost F S)
    (ir : I ⊑ R) (exb : E ⊑ B)
    (save : Part F S ∩ₛ Thin F R ⊑ (Excluded Fᵈ S B)ᵈ)
    (ic : ∀ ⦃t⦄, I t → Carrier F t C) (jc : ∀ ⦃t⦄, J t → Carrier Fᵈ t Y) :
    card I + card J + card E + card (Part F S ∩ₛ Thin F R) ≤
      2 * cost F S + 2 + card (Excluded F S E) + card (Excluded Fᵈ S B) := by
  let A := optionsFor F S I C
  let U := (optionsFor Fᵈ S J Y)ᵈ
  let V := (Excluded Fᵈ S B)ᵈ
  have saved := card_mono save
  rw [card_dual] at saved
  by_cases cheap : ∃ D, A D ∧ U D ∧ Thin F R D
  · obtain ⟨D, ⟨_, i, _, p⟩, q, thin⟩ := cheap
    obtain ⟨_, j, jj, u⟩ := (show optionsFor Fᵈ S J Y Dᶜ from q)
    have b := thin_overlap h isub jsub ir jc ic p jj u thin
    omega
  by_cases ex : ∃ D, A D ∧ U D ∧ Thin F E D ∧ Thin Fᵈ E Dᶜ
  · obtain ⟨D, ⟨_, i, ii, p⟩, b, thin, thin'⟩ := ex
    obtain ⟨_, j, jj, q⟩ := (show optionsFor Fᵈ S J Y Dᶜ from b)
    have left := overlap_one h isub es (fun ie => ei ie ii) ic ii p thin'
    have right := overlap_one h.flip jsub es (fun je => ej je jj) jc jj q
      (show Thin Fᵈᵈ E Dᶜᶜ by simpa using thin)
    have eq : E ∖ₛ Dᶜ = E ∩ₛ D := setext fun _ => and_congr Iff.rfl not_not
    rw [eq, cost_dual] at right
    have part := card_partition E D
    omega
  · have a : A ⊑ Part F S := fun _ e => e.1
    have b : U ⊑ Part F S := by
      intro D d
      simpa using (toDual (F := Part Fᵈ S) (X := Dᶜ) d.1)
    let H := Part F S ∩ₛ Thin F R
    have cover : A ∩ₛ U ⊑ Excluded F S E ∪ₛ (V ∖ₛ H) := by
      rintro D ⟨x, y⟩
      by_cases thin : Thin F E D
      · refine .inr ⟨⟨y.1, ?_⟩, fun t => cheap ⟨D, x, y, t.2⟩⟩
        exact fun z => ex ⟨D, x, y, thin, fun _ l lc g => z l lc (g.symm.mono exb).symm⟩
      · exact .inl ⟨x.1, thin⟩
    have over := card_cover cover
    have eq : V ∩ₛ H = H := setext fun _ => ⟨And.right, fun z => ⟨save z,z⟩⟩
    have slots := card_partition V H
    rw [eq, show card V = card (Excluded Fᵈ S B) from card_dual _] at slots
    have total := card_inc a b
    have c : card I ≤ card A + 1 := options_bound h isub ic
    have d : card J ≤ card U + 1 := by
      unfold U
      rw [card_dual]
      exact options_bound h.flip jsub jc
    change card I + card J + card E + card H ≤ _
    unfold cost at eb ⊢
    omega

end
end Saturation

/-! ## Trace -/

/-! Repeated traces. The lower end of an edge can be omitted when the
edge coordinate is outside the set of labels being counted. -/

namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {I R S X Y Q : Set α} {i : α}

def Raise (F : Family α) (S : Set α) : Family α :=
  fun X => ∃ Y, F Y ∧ X ⊏ Y ∧ Y ∩ₛ S ⊑ X

theorem Raise.restrict (r : Raise F S X) (rs : R ⊑ S) : Raise F R X :=
  let ⟨Y, y, lt, sub⟩ := r
  ⟨Y, y, lt, fun _ q => sub ⟨q.1, rs q.2⟩⟩

theorem Avoider.cannot_raise (q : Avoider F i Q) (si : S i) : ¬ Raise F S Q :=
  fun ⟨_, y, lt, sub⟩ => q.lacks (sub ⟨q.maximal y lt, si⟩)

def lowerEnd (F : Family α) : Family α :=
  fun Q => ∃ C i, F C ∧ F Q ∧ Q ⊑ C ∧ Difference i C Q

def incident (F : Family α) : Family α := lowerEnd F ∪ₛ (lowerEnd Fᵈ)ᵈ

theorem lowerEnd.raise (e : lowerEnd F X) (clean : Clean F S) : Raise F S X := by
  obtain ⟨C, j, c, x, xc, d⟩ := e
  refine ⟨C, c, ⟨xc, not_sub d.has d.lacks⟩, ?_⟩
  rintro i ⟨ci, si⟩
  by_contra xi
  exact clean si ⟨C, X, c, x, xc, (d.only ci xi).symm ▸ d⟩

theorem incident.raise (e : incident F X) (clean : Clean F S) :
    Raise F S X ∨ Raise Fᵈ S Xᶜ :=
  e.imp (fun z => z.raise clean) (fun z => lowerEnd.raise z clean.flip)

variable [Listing α]

private theorem maximal_same_trace (x : F X) (R : Set α) :
    ∃ Y, (F ∖ₛ Raise F R) Y ∧ ∀ i, R i → (X i ↔ Y i) := by
  obtain ⟨Y, ⟨y, xy, sub⟩, opt⟩ := argmax (fun Y => F Y ∧ X ⊑ Y ∧ Y ∩ₛ R ⊑ X)
    card ⟨X, x, refl _, meet_left _ _⟩
  refine ⟨Y, ⟨y, ?_⟩, fun _ ri => ⟨fun a => xy a, fun b => sub ⟨b, ri⟩⟩⟩
  rintro ⟨Z, z, yz, lower⟩
  exact Nat.not_le_of_lt (card_lt yz) (opt Z ⟨z, xy.trans yz.1,
    fun _ t => sub ⟨lower t, t.2⟩⟩)

theorem balance_reduced (F : Family α) (R : Set α) (extra : List (Set α)) :
    ∃ w : Vector α, supp w ⊑ R ∧
      card R + card (Part F R ∩ₛ Raise F R) ≤ card (supp w) + cost F R + extra.length ∧
      (∀ A, F A → mass w A = 0) ∧ (∀ A, A ∈ extra → mass w A = 0) := by
  obtain ⟨w, wr, b, z, ext⟩ := balance_extra (F ∖ₛ Raise F R) (refl R) extra
  refine ⟨w, wr, ?_, ?_, ext⟩
  · have eq : Part (F ∖ₛ Raise F R) R = Part F R ∖ₛ Raise F R := by
      apply setext
      exact fun _ => ⟨fun ⟨⟨x, n⟩, e, m⟩ => ⟨⟨x, e, m⟩, n⟩,
        fun ⟨⟨x, e, m⟩, n⟩ => ⟨⟨x, n⟩, e, m⟩⟩
    unfold cost at b ⊢
    rw [eq] at b
    have sum := card_partition (Part F R) (Raise F R)
    omega
  · intro X x
    obtain ⟨Y, y, eq⟩ := maximal_same_trace x R
    exact (mass_eq (w := w) (A := X) (B := Y) (fun i hi => eq i (wr hi))).trans (z Y y)

theorem one_carrier_bound (h : Saturated F) (car : ∀ ⦃i⦄, R i → Carrier F i X) :
    card R + card (Part F R ∩ₛ Raise F R) ≤ cost F R := by
  have bound : card R ≤ card (Part F R ∩ₛ (Raise F R)ᶜ) + 1 := by
    apply inner_bound (C := X) (refl R)
    intro i ri
    obtain ⟨Q, p⟩ := (car ri).partner h
    exact ⟨Q, p, p.q.cannot_raise ri⟩
  have tot := card_partition (Part F R) (Raise F R)
  change card R ≤ card (Part F R ∖ₛ Raise F R) + 1 at bound
  unfold cost
  omega

theorem partial_sum (F : Family α) (isub : I ⊑ S) (rsub : R ⊑ S) :
    2 * cost F I + 2 * cost F R + card (Part F S ∩ₛ Raise F S) ≤
      2 * cost F S + 2 + card (Part F I ∩ₛ (Part F R ∪ₛ Raise F S)) +
      card (Part F R ∩ₛ Part F I) + card (Part F R ∩ₛ Raise F R) := by
  let A := Part F I
  let B := Part F R
  let U := Raise F S
  let H := Part F S
  have a : A ⊑ H := part_mono isub
  have b : B ⊑ H := part_mono rsub
  have le : total H (fun X => 2 * tick (A X) + 2 * tick (B X) + tick (U X)) ≤
      total H (fun X => 2 + tick ((A ∩ₛ (B ∪ₛ U)) X) + tick ((B ∩ₛ A) X) +
        tick ((B ∩ₛ U) X)) := by
    apply total_mono
    intro X _
    by_cases x : A X <;> by_cases y : B X <;> by_cases u : U X <;>
      simp [x, y, u, tick, meet, join]
  rw [total_add, total_add, total_mul, total_mul, total_sub a, total_sub b, total_tick,
    total_add, total_add, total_add, total_const, total_sub ((meet_left _ _).trans a),
    total_sub ((meet_left _ _).trans b), total_sub ((meet_left _ _).trans b)] at le
  have sub : B ∩ₛ U ⊑ B ∩ₛ Raise F R := fun _ t => ⟨t.1, t.2.restrict rsub⟩
  have more := card_mono sub
  unfold cost
  unfold A B U H at le
  unfold B U at more
  omega

end
end Saturation

/-! ## Color -/

/-! Extending a two-coloring. A partial member gives an equation
only if one side of its split has not yet been colored. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} {F : Family α} {A D P R S V W : Set α} {i : α}

def Split (F : Family α) (V P : Set α) : Prop :=
  ∀ ⦃A⦄, F A → Hits A V → Hits A (V ∩ₛ P) ∧ Hits A (V ∖ₛ P)

def Colored (F : Family α) (V : Set α) : Prop :=
  ∃ P, Split F V P ∧ Split Fᵈ V P

theorem Colored.flip (b : Colored F V) : Colored Fᵈ V :=
  let ⟨P, s, t⟩ := b
  ⟨P, t, by simpa using s⟩

theorem Colored.other (b : Colored F V) (d : F D) (di : D i) (vi : V i) :
    ∃ j, D j ∧ V j ∧ j ≠ i := by
  obtain ⟨P, s, _⟩ := b
  obtain ⟨⟨a, da, va, pa⟩, ⟨g, dg, vg, pg⟩⟩ := s d ⟨i, di, vi⟩
  by_cases e : a = i
  · exact ⟨g, dg, vg, fun q => pg ((e.trans q.symm) ▸ pa)⟩
  · exact ⟨a, da, va, e⟩

theorem Colored.test (b : Colored F V) (D : Set α) : ∃ X, Test F V D X := by
  obtain ⟨P, s, t⟩ := b
  let X := (D ∖ₛ V) ∪ₛ (V ∩ₛ P)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · exact fun _ ld g i hi => .inl ⟨ld hi, fun vi => g ⟨i, hi, vi⟩⟩
  · exact fun _ du vu _ hi => hi.elim (fun q => du q.1) (fun q => vu q.1)
  · intro L l lx
    have n : ¬ Hits L V := by
      intro e
      obtain ⟨i, li, vi, pi⟩ := (s l e).2
      exact (lx li).elim (fun g => g.2 vi) (fun g => pi g.2)
    exact ⟨fun i li => ((lx li).resolve_right fun g => n ⟨i, li, g.1⟩).1, n⟩
  · intro U u xu
    have m : V ⊑ U := by
      by_contra g
      obtain ⟨i, ui, vi, pi⟩ := (t (toDual u) (hit_iff.mpr g)).1
      exact ui (xu (.inr ⟨vi, pi⟩))
    exact ⟨fun i di => (em (V i)).elim (fun vi => m vi) (fun vi => xu (.inl ⟨di, vi⟩)), m⟩

variable [Listing α] {w : Vector α}

private theorem signs (z : mass w D = 0) (e : Hits D (supp w)) :
    (∃ i, D i ∧ 0 < w i) ∧ (∃ i, D i ∧ w i < 0) := by
  obtain ⟨i, di, ne⟩ := e
  constructor
  · by_contra no
    exact ne (mass_zero_nonpos z (fun j dj => Int.le_of_not_gt fun h => no ⟨j, dj, h⟩) i di)
  · by_contra no
    exact ne (mass_zero_nonneg z (fun j dj => Int.le_of_not_gt fun h => no ⟨j, dj, h⟩) i di)

private theorem split_signs (all : ∀ D, F D → mass w D = 0) :
    Split F (supp w) (fun i => 0 < w i) := by
  intro D d e
  obtain ⟨⟨i, di, pi⟩, ⟨j, dj, nj⟩⟩ := signs (all D d) e
  exact ⟨⟨i, di, Int.ne_of_gt pi, pi⟩, ⟨j, dj, Int.ne_of_lt nj, Int.not_lt_of_ge (Int.le_of_lt nj)⟩⟩

private theorem Balanced.colored (b : Balanced F V) (h : Saturated F) : Colored F V := by
  obtain ⟨w, rfl, all⟩ := b
  refine ⟨fun i => 0 < w i, split_signs all, split_signs ?_⟩
  intro D d
  have dc := all Dᶜ d
  rw [mass_compl, all full h.full] at dc
  omega

private theorem Split.grow (s : Split F V P) (disj : supp w ⊑ Vᶜ)
    (all : ∀ ⦃D⦄, F D → ¬ Hits D V → mass w D = 0) :
    Split F (V ∪ₛ supp w) ((V ∩ₛ P) ∪ₛ (fun i => 0 < w i)) := by
  intro D d e
  by_cases hit : Hits D V
  · obtain ⟨⟨i, di, vi, pi⟩, ⟨j, dj, vj, pj⟩⟩ := s d hit
    exact ⟨⟨i, di, .inl vi, .inl ⟨vi, pi⟩⟩, ⟨j, dj, .inl vj, fun g =>
      g.elim (fun q => pj q.2) (fun q => disj (Int.ne_of_gt q) vj)⟩⟩
  have h : Hits D (supp w) := by
    obtain ⟨i, di, u⟩ := e
    exact ⟨i, di, u.resolve_left fun vi => hit ⟨i, di, vi⟩⟩
  obtain ⟨⟨i, di, pi⟩, ⟨j, dj, nj⟩⟩ := signs (all d hit) h
  refine ⟨⟨i, di, .inr (Int.ne_of_gt pi), .inr pi⟩, ⟨j, dj, .inr (Int.ne_of_lt nj), ?_⟩⟩
  exact fun g => g.elim (fun q => hit ⟨j, dj, q.1⟩) (Int.not_lt_of_ge (Int.le_of_lt nj))

private def side (V D : Set α) : Set α := if Hits D V then Dᶜ else D

private theorem residual {V R : Set α} (vr : V ⊑ R) (nv : ∃ i, V i) (all :
    ∀ D, D ∈ (elems (Part F R ∖ₛ Part F V)).map (side V) → mass w D = 0)
    (sub : supp w ⊑ R) (d : (F ∪ₛ Fᵈ) D) (no : ¬ Hits D V) : mass w D = 0 := by
  by_cases e : Hits D R
  · obtain ⟨i, vi⟩ := nv
    have m : ¬ R ⊑ D := fun rd => no ⟨i, rd (vr vi), vi⟩
    apply all
    apply List.mem_map.mpr
    rcases d with d | d
    · have g : (Part F R ∖ₛ Part F V) D :=
        ⟨⟨d, e, m⟩, fun q => no q.2.1⟩
      exact ⟨D, mem_elems.mpr g, if_neg no⟩
    · have sub' : V ⊑ Dᶜ := fun j vj dj => no ⟨j, dj, vj⟩
      have g : (Part F R ∖ₛ Part F V) Dᶜ :=
        ⟨⟨d, hit_iff.mpr m, miss_iff.mpr e⟩, fun q => q.2.2 sub'⟩
      have hit : Hits Dᶜ V := ⟨i, sub' vi, vi⟩
      exact ⟨Dᶜ, mem_elems.mpr g, by simp [side, hit]⟩
  exact mass_vanish fun i di => byContradiction fun ne => e ⟨i, di, sub ne⟩

/-- If the number of coordinates exceeds the cost, the same happens
on a subset which admits a full two-coloring. -/
theorem color_large (h : Saturated F) (rs : R ⊑ S) (large : cost F S < card R) :
    ∃ V, V ⊑ R ∧ cost F V < card V ∧ Colored F V := by
  obtain ⟨W, wr, pos, b⟩ := balance F rs (b := 0) (by omega)
  obtain ⟨V, ⟨vr, c⟩, opt⟩ := argmax (fun V => V ⊑ R ∧ Colored F V)
    card ⟨W, wr, b.colored h⟩
  have nz : 0 < card V := Nat.lt_of_lt_of_le pos (opt W ⟨wr, b.colored h⟩)
  refine ⟨V, vr, ?_, c⟩
  let M := Part F R ∖ₛ Part F V
  obtain ⟨w, sub, size, all⟩ := solve_rows (R ∖ₛ V) ((elems M).map (side V))
  have wr' := sub.trans (diff_left _ _)
  have disj : supp w ⊑ Vᶜ := fun _ g => (sub g).2
  have z : ∀ ⦃D⦄, (F ∪ₛ Fᵈ) D → ¬ Hits D V → mass w D = 0 :=
    fun _ d => residual vr (card_pos.mp nz) all wr' d
  obtain ⟨P, s, t⟩ := c
  have c' : Colored F (V ∪ₛ supp w) :=
    ⟨_, s.grow disj (fun _ d => z (.inl d)), t.grow disj (fun _ d => z (.inr d))⟩
  have best := opt (V ∪ₛ supp w) ⟨fun _ hi => hi.elim (fun v => vr v) (fun u => wr' u), c'⟩
  have eq := eq_of_size (show V ⊑ V ∪ₛ supp w from fun _ hi => .inl hi) best
  have zero : ¬ 0 < card (supp w) := by
    intro g
    obtain ⟨i, hi⟩ := card_pos.mp g
    exact disj hi (eq.symm ▸ (show (V ∪ₛ supp w) i from .inr hi))
  rw [List.length_map] at size
  change card (R ∖ₛ V) ≤ card (supp w) + card (Part F R ∖ₛ Part F V) at size
  have cov := card_remove R V
  have count := card_partition (Part F R) (Part F V)
  have pv : Part F V ⊑ Part F R ∩ₛ Part F V := (part_mono vr).meet (refl _)
  have a := card_mono pv
  have y := card_mono (part_mono (F := F) rs)
  unfold cost at large ⊢
  omega

end
end Saturation

/-! ## Two -/

/-! First part of Lemma 5. Tests at carriers and avoiders. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {A C D L Q R S T U V X : Set α}

def floorSet (F : Family α) (V : Set α) : Set α :=
  fun i => ∀ D, F D → Hits D V → D i

theorem floor_le (x : F X) (e : Hits X V) : floorSet F V ⊑ X :=
  fun _ g => g X x e

theorem le_floor : A ⊑ floorSet F V ↔ ∀ ⦃D⦄, F D → Hits D V → A ⊑ D :=
  ⟨fun h _ d e => h.trans (floor_le d e), fun h _ ai _ d e => h d e ai⟩

def Upper (F : Family α) (V : Set α) : Prop :=
  ∀ ⦃A T⦄, Diamond F A T → Hits A V → Big F V T

def Lower (F : Family α) (V : Set α) : Prop :=
  ∀ ⦃A T⦄, Diamond F A T → ¬ V ⊑ T → A ⊑ floorSet F V

theorem Upper.restrict (h : Upper F R) (sub : V ⊑ R) : Upper F V :=
  fun _ _ d e _ y m => h d (e.symm.mono sub).symm y (fun u => m (sub.trans u))

theorem Lower.restrict (h : Lower F R) (sub : V ⊑ R) : Lower F V :=
  fun _ _ d m => le_floor.mpr fun _ y e =>
    (h d (fun u => m (sub.trans u))).trans (floor_le y (e.symm.mono sub).symm)

theorem to_big_dual (h : A ⊑ floorSet F V) : Big Fᵈ V Aᶜ := by
  intro Y y m
  have u := h.trans (floor_le (F := F) (X := Yᶜ) y (hit_iff.mpr m))
  simpa using u.flip

theorem from_big_dual (h : Big Fᵈ V T) : Tᶜ ⊑ floorSet F V := by
  apply le_floor.mpr
  intro Y y e
  simpa using (h (toDual y) (miss_iff.mpr e)).flip

theorem Lower.flip (l : Lower F V) : Upper Fᵈ V := by
  intro A T d e
  have dia : Diamond F Tᶜ Aᶜ := by simpa using d.flip
  have g := to_big_dual (l dia (miss_iff.mpr e))
  simpa using g

theorem Upper.flip (u : Upper F V) : Lower Fᵈ V := by
  intro A T d m
  have dia : Diamond F Tᶜ Aᶜ := by simpa using d.flip
  apply le_floor.mpr
  intro Y y e
  have g := u dia (hit_iff.mpr m) (Y := Yᶜ) y (miss_iff.mpr e)
  simpa using g.flip

theorem Thin.flip (m : Thin F V C) : High Fᵈ V Cᶜ := by
  intro U u cu
  by_contra g
  exact m (L := Uᶜ) u (by simpa using
    (show Uᶜ ⊏ Cᶜᶜ from compl_strict.mpr cu)) (hit_iff.mpr g)

theorem Thin.inc (d : Thin F V D) (c : Thin F V C)
    (hd : Carr F V D) (hc : Carr F V C) (ne : D ≠ C) : D ⋈ C :=
  ⟨fun dc => c hd.mem (dc.strict ne) hd.hit,
   fun cd => d hc.mem (cd.strict (Ne.symm ne)) hc.hit⟩

variable [Listing α]

structure Two (F : Family α) (S V : Set α) : Prop where
  h : Saturated F
  clean : Clean F S
  vs : V ⊑ S
  large : cost F S < card V
  b : Colored F V
  up : Upper F V
  lo : Lower F V

variable (z : Two F S V)
include z

theorem Two.flip : Two Fᵈ S V :=
  ⟨z.h.flip, z.clean.flip, z.vs, by simpa using z.large, z.b.flip, z.lo.flip, z.up.flip⟩

theorem Two.nonempty : ∃ i, V i := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) z.large)

theorem Two.spans (d : Diamond F A T) (hit : Hits A V) : V ⊑ T := by
  by_contra m
  have all := z.lo d m
  obtain ⟨i, ai, vi⟩ := hit
  obtain ⟨j, aj, vj, ne⟩ := z.b.other d.bot ai vi
  obtain ⟨X, x, sep⟩ := z.h.separate ne
  by_cases xj : X j
  · exact sep.mp xj (all.trans (floor_le x ⟨j, xj, vj⟩) ai)
  · have xi := not_not.mp (mt sep.mpr xj)
    exact xj (all.trans (floor_le x ⟨i, xi, vi⟩) aj)

private theorem Two.test_avoider (q : Avoid F V Q) (high : High F V Q) :
    ∃ U, F U ∧ Q ⊏ U ∧ ¬ Big F V U ∧ ∃ L, F L ∧ L ⊏ Q ∧ Chain F L U := by
  have qv : Hits Q V := by
    by_contra no
    have sub : V ⊑ V ∖ₛ Q := fun i vi => ⟨vi, fun qi => no ⟨i, qi, vi⟩⟩
    exact Nat.not_le_of_lt z.large (Nat.le_trans (card_mono sub) (few_out z.h z.vs q.mem high))
  obtain ⟨X, t⟩ := z.b.test Q
  cases z.h.witness (t.missing z.nonempty) with
  | bottom p ft y xy yt => exact (t.no_bot z.h q.mem high p ft y xy yt).elim
  | top a p y ay yx =>
    obtain ⟨_, yv⟩ := t.top_iso z.h q.mem a p y ay yx
    exact (ay ((z.lo ((t.top p).diamond a q.mem) q.miss).trans (floor_le y yv))).elim
  | @isolated A T d ax xt =>
    apply False.elim
    by_cases e : Hits A V
    · exact xt (t.take (z.up d e q.mem q.miss) (z.spans d e))
    by_cases vt : V ⊑ T
    · rcases z.h.rule d q.mem with aq | qt
      · exact ax (t.put aq e)
      · exact xt (t.take qt vt)
    · exact ax (t.put ((z.lo d vt).trans (floor_le q.mem qv)) e)
  | @middle L U D l u d lx xu ld du inc ch =>
    refine ⟨U, u, t.above q.miss u xu, ?_, L, l, t.below qv l lx, ch⟩
    intro big
    apply Nat.not_le_of_lt z.large
    apply avoider_interval z.h z.vs ch
    intro i vi
    obtain ⟨P, p, lp⟩ := avoider_above l (i := i) (fun li => (t.lo l lx).2 ⟨i, li, vi⟩)
    exact ⟨P, p, lp, big p.mem (not_sub vi p.lacks)⟩

theorem Two.thin (c : Carr F V C) : Thin F V C := by
  intro L l lc lv
  obtain ⟨i, vi, ci⟩ := c
  obtain ⟨Q, p⟩ := ci.partner z.h
  have dia : ∀ ⦃U⦄, F U → Q ⊏ U → Diamond F L U :=
    fun _ u qu => p.diamond (z.clean (z.vs vi)) l u lc qu
  have high : High F V Q := fun _ u qu => z.spans (dia u qu) lv
  obtain ⟨U, u, qu, low, _⟩ := z.test_avoider ⟨i, vi, p.q⟩ high
  exact low (z.up (dia u qu) lv)

theorem Two.high (q : Avoid F V Q) : High F V Q := by
  simpa using (z.flip.thin q.flip).flip

theorem Two.inc (c : Carr F V C) (d : Carr F V D) (ne : C ≠ D) : C ⋈ D :=
  (z.thin c).inc (z.thin d) c d ne

theorem Two.small (c : Carr F V C) : card (C ∩ₛ V) ≤ cost F S :=
  few_in z.h z.vs c.mem (z.thin c)

theorem Two.few_missed (q : Avoid F V Q) : card (V ∖ₛ Q) ≤ cost F S :=
  few_out z.h z.vs q.mem (z.high q)

theorem Two.low (q : Avoid F V Q) : ∃ U, F U ∧ Q ⊏ U ∧ ¬ Big F V U :=
  let ⟨U, u, qu, low, _⟩ := z.test_avoider q (z.high q)
  ⟨U, u, qu, low⟩

theorem Two.below (c : Carr F V C) :
    ∃ L, F L ∧ L ⊏ C ∧ ¬ L ⊑ floorSet F V := by
  obtain ⟨U, u, cu, low⟩ := z.flip.low c.flip
  refine ⟨Uᶜ, u, ?_, fun g => low (by simpa using to_big_dual g)⟩
  simpa using (show Uᶜ ⊏ Cᶜᶜ from compl_strict.mpr cu)

theorem Two.car_part (c : Carr F V C) : Part F S C := by
  refine ⟨c.mem, (c.hit.symm.mono z.vs).symm, ?_⟩
  intro sc
  have sub := (z.vs.trans sc).meet (refl V)
  exact Nat.not_le_of_lt z.large (Nat.le_trans (card_mono sub) (z.small c))

theorem Two.avo_part (q : Avoid F V Q) : Part F S Q := by
  have p := z.flip.car_part q.flip
  rw [← dual_part] at p
  change Part F S Qᶜᶜ at p
  simpa using p

theorem Two.all_in {i : α} (c : Carr F V C) (vi : V i) (ci : C i) :
    Carrier F i C :=
  ⟨c.mem, ci, fun _ l lc li => z.thin c l lc ⟨i, li, vi⟩⟩

private theorem Two.all_out {i : α} (q : Avoid F V Q) (vi : V i) (qi : ¬ Q i) :
    Avoider F i Q :=
  ⟨q.mem, qi, fun _ u qu => z.high q u qu vi⟩

/-- A member used on both sides would give distinct partners for all
coordinates. The chain supplied by its test precludes opposite pairs. -/
private theorem Two.no_overlap (c : Carr F V D) (q : Avoid F V D) : False := by
  obtain ⟨U, u, du, _, L, l, ld, ch⟩ := z.test_avoider q (z.high q)
  have no {i j : α} {E : Set α} (vi : V i) (p : Partner F i D E)
      (r : Partner F j E D) : False :=
    (p.inc (z.clean (z.vs vi))).false_of
      (ch c.mem p.q.mem ld.1 du.1 (p.below l ld) (r.above u du))
  have b : card V ≤ card (Part F S) := by
    refine card_le_rel (k := elems (Part F S))
      (fun i E => Partner F i D E ∨ Partner F i E D) ?_ ?_
    · intro i vi
      by_cases di : D i
      · obtain ⟨E, p⟩ := (z.all_in c vi di).partner z.h
        exact ⟨E, mem_elems.mpr (z.avo_part ⟨i, vi, p.q⟩), .inl p⟩
      · obtain ⟨E, p⟩ := (z.all_out q vi di).partner z.h
        exact ⟨E, mem_elems.mpr (z.car_part ⟨i, vi, p.c⟩), .inr p⟩
    · rintro i vi j vj E (p | p) (r | r)
      · exact r.only p.c.has p.q.lacks
      · exact (no vi p r).elim
      · exact (no vj r p).elim
      · exact r.only p.c.has p.q.lacks
  have big := z.large
  unfold cost at big
  omega

theorem Two.pq : card (Carr F V) + card (Avoid F V) ≤ card (Part F S) := by
  have n : ¬ 0 < card (Carr F V ∩ₛ Avoid F V) := by
    intro g
    obtain ⟨D, c, q⟩ := card_pos.mp g
    exact z.no_overlap c q
  have le := card_inc (G := Part F S) (A := Carr F V) (B := Avoid F V)
    (fun _ c => z.car_part c) (fun _ q => z.avo_part q)
  omega

theorem Two.tight_small (c : Carr F V C) : card (C ∩ₛ V) ≤ card (Avoid F V) := by
  refine card_le_rel (k := elems (Avoid F V)) (fun i Q => Partner F i C Q) ?_
    (fun _ _ _ _ _ p r => r.only p.c.has p.q.lacks)
  rintro i ⟨ci, vi⟩
  obtain ⟨Q, p⟩ := (z.all_in c vi ci).partner z.h
  exact ⟨Q, mem_elems.mpr ⟨i, vi, p.q⟩, p⟩

theorem Two.tight_few (q : Avoid F V Q) : card (V ∖ₛ Q) ≤ card (Carr F V) := by
  refine card_le_rel (k := elems (Carr F V)) (fun i C => Partner F i C Q) ?_
    (fun _ _ _ _ _ p r => r.only p.c.has p.q.lacks)
  rintro i ⟨vi, qi⟩
  obtain ⟨C, p⟩ := (z.all_out q vi qi).partner z.h
  exact ⟨C, mem_elems.mpr ⟨i, vi, p.c⟩, p⟩

theorem Two.not_below (q : Avoid F V Q) (c : Carr F V C) : ¬ Q ⊑ C := by
  intro qc
  have cov : V ⊑ (C ∩ₛ V) ∪ₛ (V ∖ₛ Q) := by
    intro i vi
    by_cases qi : Q i
    · exact .inl ⟨qc qi, vi⟩
    · exact .inr ⟨vi, qi⟩
  have b := card_cover cov
  have x := z.tight_small c
  have y := z.tight_few q
  have count := z.pq
  have big := z.large
  unfold cost at big
  omega

end
end Saturation

/-! ## Intersection -/

/-! The intersection K in Lemma 5. Two carriers sharing a partner
force two incomparable members below a common low top. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {S V A B C D E T Q H L U Z : Set α}

def capTops (F : Family α) (V : Set α) : Set α :=
  fun i => ∀ ⦃A T⦄, Diamond F A T → ¬ A ⊑ floorSet F V → T i

theorem cap_le (d : Diamond F A T) (n : ¬ A ⊑ floorSet F V) : capTops F V ⊑ T :=
  fun _ h => h d n

def Outside (F : Family α) (V D C : Set α) : Prop :=
  Carr F V C ∧ C ⊑ D ∧ ¬ C ⊑ capTops F V

def outCovered (F : Family α) (V D : Set α) : Set α :=
  fun i => V i ∧ ∃ C, Outside F V D C ∧ C i

private structure Entry (F : Family α) (V D C A T : Set α) : Prop where
  ext : Outside F V D C
  base : Anchor F A T C
  bot : ¬ A ⊑ floorSet F V
  ch : Chain F A D

variable [Listing α] (z : Two F S V)
include z

theorem Two.v_cap : V ⊑ capTops F V :=
  fun _ vi _ _ d n => byContradiction fun ti => n (z.lo d (not_sub vi ti))

theorem Two.b_cap : floorSet F V ⊑ capTops F V := by
  intro i bi A T d n
  obtain ⟨j, vj⟩ := z.nonempty
  exact floor_le d.top ⟨j, cap_le d n (z.v_cap vj), vj⟩ bi

theorem Two.above (q : Avoid F V Q) (u : F U) (qu : Q ⊏ U) : capTops F V ⊑ U := by
  obtain ⟨i, vi, qi⟩ := q
  obtain ⟨C, p⟩ := qi.partner z.h
  obtain ⟨L, l, lc, n⟩ := z.below ⟨i, vi, p.c⟩
  exact cap_le (p.diamond (z.clean (z.vs vi)) l u lc qu) n

omit [Listing α] z in
private theorem Outside.entry (d : F D) (kd : ¬ capTops F V ⊑ D) (ext : Outside F V D C) :
    ∃ A T, Entry F V D C A T := by
  have ex : ∃ A T, Diamond F A T ∧ ¬ A ⊑ floorSet F V ∧ ¬ C ⊑ T := by
    by_contra no
    exact ext.2.2 fun i ci A T dia n => byContradiction fun ti =>
      no ⟨A, T, dia, n, not_sub ci ti⟩
  obtain ⟨A, T, dia, n, ct⟩ := ex
  have ch := chain_of dia.bot d fun g => kd (cap_le g n)
  exact ⟨A, T, ext, ⟨dia, ext.1.mem, ct, ch.shrink (refl _) ext.2.1⟩, n, ch⟩

private theorem Two.apart (e : Entry F V D C A T) (x : Outside F V D E)
    (ne : C ≠ E) : ¬ A ⊑ E := by
  intro ae
  exact (z.inc e.ext.1 x.1 ne).false_of (e.ch e.ext.1.mem x.1.mem
    (e.base.base z.h).1 e.ext.2.1 ae x.2.1)

/-- Two carriers inside D share a partner if their joint coverage
with the other outside carriers exceeds the number of avoiders. -/
private theorem Two.shared (many : card (Avoid F V) < card (outCovered F V D)) :
    ∃ C E Q i j, Outside F V D C ∧ Outside F V D E ∧ V i ∧ V j ∧
      Partner F i C Q ∧ Partner F j E Q ∧ i ≠ j := by
  by_contra no
  apply Nat.not_le_of_lt many
  refine card_le_rel (k := elems (Avoid F V))
    (fun i Q => ∃ C, Outside F V D C ∧ Partner F i C Q) ?_ ?_
  · rintro i ⟨vi, C, c, ci⟩
    obtain ⟨Q, p⟩ := (z.all_in c.1 vi ci).partner z.h
    exact ⟨Q, mem_elems.mpr ⟨i, vi, p.q⟩, C, c, p⟩
  · rintro i x j y Q ⟨C, c, p⟩ ⟨E, e, r⟩
    exact byContradiction fun ne => no ⟨C, E, Q, i, j, c, e, x.1, y.1, p, r, ne⟩

/-- The shared pair C, E prevents a third outside carrier below
any member which contains C and fails to contain K. -/
private theorem Two.no_three {D' : Set α} {i j : α} (d : F D) (kd : ¬ capTops F V ⊑ D)
    (d' : F D') (kd' : ¬ capTops F V ⊑ D') (c : Outside F V D C) (cd' : C ⊑ D')
    (e : Outside F V D E) (w : Outside F V D' Z) (vi : V i) (vj : V j)
    (p : Partner F i C Q) (q : Partner F j E Q) (ij : i ≠ j)
    (cz : C ≠ Z) (ez : E ≠ Z) : False := by
  have ce := (p.inc_of_shared q ij).ne
  obtain ⟨A, T, a⟩ := c.entry d kd
  obtain ⟨L, M, b⟩ := e.entry d kd
  obtain ⟨N, P, r⟩ := w.entry d' kd'
  have ae := z.apart a e ce
  have lc := z.apart b c ce.symm
  have nc := z.apart r ⟨c.1, cd', c.2.2⟩ cz.symm
  have az : ¬ A ⊑ Z := by
    have ch := chain_of a.base.d.bot d' (fun g => kd' (cap_le g a.bot))
    exact fun az => (z.inc c.1 w.1 cz).false_of
      (ch c.1.mem w.1.mem (a.base.base z.h).1 cd' az w.2.1)
  have et := b.base.across a.base z.h ae
  have zt := r.base.across a.base z.h az
  have lz : ¬ L ⊑ Z := fun lz => (z.inc e.1 w.1 ez).false_of
    (b.base.cross_chain a.base z.h lc e.1.mem w.1.mem (b.base.base z.h).1 et lz zt)
  have ne : ¬ N ⊑ E := fun ne => (z.inc w.1 e.1 ez.symm).false_of
    (r.base.cross_chain a.base z.h nc w.1.mem e.1.mem (r.base.base z.h).1 zt ne et)
  obtain ⟨B, H, s⟩ := a.base.arms b.base z.h ae lc
  obtain ⟨B', H', t⟩ := b.base.arms a.base z.h lc ae
  obtain ⟨Y, y, qy, lo⟩ := z.low ⟨i, vi, p.q⟩
  have dia : Diamond F Z Y :=
    ⟨w.1.mem, y, H, H', s.fork.fc, t.fork.fc, s.high r.base az nc, t.high r.base lz ne,
     s.forced z.h p (z.clean (z.vs vi)) y qy, t.forced z.h q (z.clean (z.vs vj)) y qy,
     s.incomp t a.base b.base ae lc⟩
  exact lo (z.up dia w.1.hit)

theorem Two.out_bound (d : F D) (kd : ¬ capTops F V ⊑ D) :
    card (outCovered F V D) ≤ 2 * card (Avoid F V) := by
  by_contra n
  have g : card (Avoid F V) < card (outCovered F V D) := by omega
  obtain ⟨C, E, Q, i, j, c, e, vi, vj, p, q, ne⟩ := z.shared g
  have cov : outCovered F V D ⊑ (C ∩ₛ V) ∪ₛ (E ∩ₛ V) := by
    rintro k ⟨vk, Z, w, zk⟩
    by_cases cz : C = Z
    · exact .inl ⟨cz.symm ▸ zk, vk⟩
    by_cases ez : E = Z
    · exact .inr ⟨ez.symm ▸ zk, vk⟩
    exact (z.no_three d kd d kd c c.2.1 e w vi vj p q ne cz ez).elim
  have b := card_cover cov
  have x := z.tight_small c.1
  have y := z.tight_small e.1
  omega

theorem Two.inside : ∃ C, Carr F V C ∧ C ⊑ capTops F V := by
  by_contra no
  have out {C} (c : Carr F V C) : ¬ C ⊑ capTops F V := fun ck => no ⟨C, c, ck⟩
  have lack {Q} (q : Avoid F V Q) : ¬ capTops F V ⊑ Q := fun kq => q.miss (z.v_cap.trans kq)
  have many {D} (d : Avoid F V D) : card (Avoid F V) < card (outCovered F V D) := by
    have cov : V ⊑ outCovered F V D ∪ₛ (V ∖ₛ D) := by
      intro i vi
      by_cases di : D i
      · obtain ⟨C, ci, cd⟩ := carrier_below d.mem di
        have c : Carr F V C := ⟨i, vi, ci⟩
        exact .inl ⟨vi, C, ⟨c, cd, out c⟩, ci.has⟩
      · exact .inr ⟨vi, di⟩
    have tot := card_cover cov
    have fm := z.tight_few d
    have big := z.large
    have count := z.pq
    unfold cost at big
    omega
  obtain ⟨a, va⟩ := z.nonempty
  obtain ⟨D, da⟩ := z.h.avoider a
  have d : Avoid F V D := ⟨a, va, da⟩
  obtain ⟨C, E, Q, i, j, c, e, vi, vj, p, q, ne⟩ := z.shared (many d)
  have cj : ¬ C j := fun x => ne.symm (p.only x q.q.lacks)
  obtain ⟨P, pj, cp⟩ := avoider_above c.1.mem cj
  have w : Avoid F V P := ⟨j, vj, pj⟩
  obtain ⟨Z, W, T, k, l, a, b, _, _, s, t, kl⟩ := z.shared (many w)
  have only {H} (h : Outside F V P H) : C = H :=
    byContradiction fun g => z.no_three d.mem (lack d) w.mem (lack w) c cp e h vi vj p q ne g
      (fun eq => pj.lacks (h.2.1 (eq ▸ q.c.has)))
  exact (s.inc_of_shared t kl).ne ((only a).symm.trans (only b))

end
end Saturation

/-! ## Both -/

/-! Final part of Lemma 5. A test at a carrier inside K. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} {F : Family α} {S V R C D E L U Q : Set α}

private def special (F : Family α) (V C : Set α) : Set α :=
  fun i => floorSet F V i ∨ V i ∨ (C i ∧ ∀ ⦃L⦄, F L → L ⊏ C → ¬ L i)

private theorem special_B : floorSet F V ⊑ special F V C := fun _ hi => .inl hi
private theorem special_V : V ⊑ special F V C := fun _ hi => .inr (.inl hi)

private def aboveQ (F : Family α) (V C : Set α) : Family α :=
  fun Q => Avoid F V Q ∧ C ⊑ Q

variable [Listing α] (z : Two F S V)
include z

omit [Listing α] z in
private theorem lo_special (c : Carr F V C) (d : F D) (dx : D ⊑ special F V C)
    (no : ¬ Hits D V) : D ⊑ floorSet F V := by
  have dc : D ⊑ C := by
    intro i di
    rcases dx di with bi | vi | e
    · exact floor_le c.mem c.hit bi
    · exact (no ⟨i, di, vi⟩).elim
    · exact e.1
  have lt : D ⊏ C := ⟨dc, fun cd => no (c.hit.mono cd)⟩
  intro i di
  rcases dx di with bi | vi | e
  · exact bi
  · exact (no ⟨i, di, vi⟩).elim
  · exact (e.2 d lt di).elim

private theorem Two.only_B (c : Carr F V C) (d : F D) (dx : D ⊑ special F V C) :
    D ⊑ floorSet F V := by
  apply lo_special c d dx
  rintro ⟨i, di, vi⟩
  obtain ⟨E, e, ed⟩ := carrier_below d di
  have ec : Carr F V E := ⟨i, vi, e⟩
  obtain ⟨L, l, le, n⟩ := z.below ec
  exact n (lo_special c l (le.1.trans (ed.trans dx)) (z.thin ec l le))

private theorem Two.special_arm (c : Carr F V C) (ck : C ⊑ capTops F V) :
    ∃ D, F D ∧ special F V C ⊑ D ∧ ¬ C ⊑ D := by
  let X := special F V C
  have vx : V ⊑ X := special_V
  have bx : floorSet F V ⊑ X := special_B
  have xk : X ⊑ capTops F V := by
    intro i xi
    rcases xi with bi | vi | e
    · exact z.b_cap bi
    · exact z.v_cap vi
    · exact ck e.1
  have missing : ¬ F X := by
    intro x
    obtain ⟨i, vi⟩ := z.nonempty
    obtain ⟨E, ei, ex⟩ := carrier_below x (vx vi)
    obtain ⟨L, l, le, n⟩ := z.below ⟨i, vi, ei⟩
    exact n (le.1.trans (ex.trans (z.only_B c x (refl _))))
  cases z.h.witness missing with
  | @isolated A T d ax xt =>
    exact (xt (xk.trans (cap_le d (fun ab => ax (ab.trans bx))))).elim
  | @top A B H Y a p y ay yx =>
    have yb : Y ⊑ floorSet F V := by
      apply le_floor.mpr
      intro E e hit
      have et := floor_le e hit
      have dia : Diamond F A E :=
        ⟨a, e, B, H, p.fb, p.fc, p.ab, p.ac, (z.only_B c p.fb p.bt).trans et,
          (z.only_B c p.fc p.ct).trans et, p.inc⟩
      exact (z.h.rule dia y).resolve_left ay
    exact (yx (yb.trans bx)).elim
  | @middle L U D l u d lx xu ld du inc ch =>
    apply False.elim
    apply Nat.not_le_of_lt z.large
    apply carrier_interval z.h z.vs ch
    intro i vi
    obtain ⟨E, ei, eu⟩ := carrier_below u (xu (vx vi))
    exact ⟨E, ei, (z.only_B c l lx).trans (floor_le ei.mem ⟨i, ei.has, vi⟩), eu⟩
  | @bottom B H T Y p ft y xy yt =>
    by_cases cb : C ⊑ B
    · by_cases ch : C ⊑ H
      · have dia : Diamond F C T :=
          ⟨c.mem, ft, B, H, p.fb, p.fc, cb, ch, p.bt, p.ct, p.inc⟩
        have cy := (z.h.rule dia y).resolve_right yt
        have vy : V ⊑ Y := byContradiction fun m => yt (z.up dia c.hit y m)
        apply False.elim
        apply xy
        intro i xi
        rcases xi with bi | vi | e
        · exact cy (floor_le c.mem c.hit bi)
        · exact vy vi
        · exact cy e.1
      · exact ⟨H, p.fc, p.ac, ch⟩
    · exact ⟨B, p.fb, p.ab, cb⟩

private theorem Two.find_D (c : Carr F V C) (ck : C ⊑ capTops F V) :
    ∃ D L, F D ∧ V ⊑ D ∧ ¬ capTops F V ⊑ D ∧ F L ∧ L ⊏ C ∧ ¬ L ⊑ D := by
  obtain ⟨D, d, xd, cd⟩ := z.special_arm c ck
  obtain ⟨i, ci, di⟩ := exists_diff cd
  have ex : ∃ L, F L ∧ L ⊏ C ∧ L i := by
    by_contra no
    exact di (xd (.inr (.inr ⟨ci, fun L l lc li => no ⟨L, l, lc, li⟩⟩)))
  obtain ⟨L, l, lc, li⟩ := ex
  exact ⟨D, L, d, special_V.trans xd, fun kd => cd (ck.trans kd), l, lc, not_sub li di⟩

private theorem Two.transfer (c : Carr F V C) (ck : C ⊑ capTops F V)
    (d : F D) (vd : V ⊑ D) (kd : ¬ capTops F V ⊑ D)
    (l : F L) (lc : L ⊏ C) (ld : ¬ L ⊑ D)
    (e : Carr F V E) (ed : E ⊑ D) :
    aboveQ F V E ⊑ aboveQ F V C := by
  rintro Q ⟨q, eq⟩
  have inc : D ⋈ Q := by
    have dq : ¬ D ⊑ Q := fun g => q.miss (vd.trans g)
    exact ⟨dq, fun qd => kd (z.above q d ⟨qd, dq⟩)⟩
  have no (Y) (y : F Y) (lo : ¬ Big F V Y) (dy : D ⊑ Y) (qy : Q ⊑ Y) : False :=
    lo (z.up (show Diamond F E Y from ⟨e.mem, y, D, Q, d, q.mem, ed, eq, dy, qy, inc⟩) e.hit)
  obtain ⟨U, u, qu, low⟩ := z.low q
  have du : ¬ D ⊑ U := fun g => no _ u low g qu.1
  have lq : L ⊑ Q := by
    by_contra g
    obtain ⟨i, vi, ci⟩ := c
    obtain ⟨P, p⟩ := ci.partner z.h
    obtain ⟨T, t, pt, n⟩ := z.low ⟨i, vi, p.q⟩
    have dia := p.diamond (z.clean (z.vs vi)) l t lc pt
    exact no _ t n ((z.h.rule dia d).resolve_left ld) ((z.h.rule dia q.mem).resolve_left g)
  have ch := z.h.chain l u d ld du
  have cu := ck.trans (z.above q u qu)
  exact ⟨q, (ch c.mem q.mem lc.1 cu lq qu.1).resolve_right (z.not_below q c)⟩

private theorem Two.impossible (lim : 2 * card (Avoid F V) < card V) : False := by
  obtain ⟨C, ⟨c, ck⟩, best⟩ := argmin (fun E => Carr F V E ∧ E ⊑ capTops F V)
    (fun E => card (aboveQ F V E)) z.inside
  obtain ⟨D, L, d, vd, kd, l, lc, ld⟩ := z.find_D c ck
  have cov : V ⊑ (C ∩ₛ V) ∪ₛ outCovered F V D := by
    intro i vi
    obtain ⟨E, ei, ed⟩ := carrier_below d (vd vi)
    have e : Carr F V E := ⟨i, vi, ei⟩
    by_cases ek : E ⊑ capTops F V
    · have sub := z.transfer c ck d vd kd l lc ld e ed
      have same := eq_of_size sub (best E ⟨e, ek⟩)
      left
      refine ⟨?_, vi⟩
      by_contra no
      obtain ⟨Q, q, cq⟩ := avoider_above c.mem no
      have cq' : aboveQ F V C Q := ⟨⟨i, vi, q⟩, cq⟩
      have eq' : aboveQ F V E Q := same.symm ▸ cq'
      exact q.lacks (eq'.2 ei.has)
    · exact .inr ⟨vi, E, ⟨e, ed, ek⟩, ei.has⟩

  have leV : card V ≤ 2 * card (Avoid F V) := by
    by_cases ex : ∃ E, Outside F V D E
    · obtain ⟨E, ex⟩ := ex
      have sub := z.transfer c ck d vd kd l lc ld ex.1 ex.2.1
      have inc : C ∩ₛ V ⊑ outCovered F V D := by
        rintro i ⟨ci, vi⟩
        refine ⟨vi, E, ex, ?_⟩
        by_contra ei
        obtain ⟨Q, q, eq⟩ := avoider_above ex.1.mem ei
        exact q.lacks ((sub ⟨⟨i, vi, q⟩, eq⟩).2 ci)
      have le : V ⊑ outCovered F V D :=
        fun _ vi => (cov vi).elim (fun x => inc x) id
      exact Nat.le_trans (card_mono le) (z.out_bound d kd)
    · have le : V ⊑ C ∩ₛ V := by
        intro i vi
        exact (cov vi).resolve_right fun ⟨_, E, e, _⟩ => ex ⟨E, e⟩
      have count := Nat.le_trans (card_mono le) (z.tight_small c)
      omega
  exact Nat.not_le_of_lt lim leV

omit z

/-- Lemma 5. -/
theorem both_bound (h : Saturated F) (clean : Clean F S) (rs : R ⊑ S)
    (up : Upper F R) (lo : Lower F R) : card R ≤ cost F S := by
  by_contra g
  obtain ⟨V, vr, large, b⟩ := color_large h rs (by omega)
  have z : Two F V V :=
    ⟨h, fun _ vi => clean (rs (vr vi)), refl _, large, b, up.restrict vr, lo.restrict vr⟩
  by_cases lim : 2 * card (Avoid F V) < card V
  · exact z.impossible lim
  apply z.flip.impossible
  have le : card (Avoid Fᵈ V) ≤ card (Carr F V) := by
    rw [← card_dual (Carr F V)]
    apply card_mono
    intro Q q
    change Carr F V Qᶜ
    simpa using q.flip
  have pq := z.pq
  unfold cost at large
  omega

end
end Saturation

/-! ## One -/

/-! Lemma 6. The one-sided estimate. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F : Family α} {R V S G A T C D L U : Set α} {i j : α}

def Fixed (F : Family α) (R G : Set α) : Prop :=
  ∀ ⦃A T⦄, Diamond F A T → ¬ R ⊑ T → A ⊑ G

theorem Fixed.restrict (f : Fixed F R G) (s : V ⊑ R) : Fixed F V G :=
  fun _ _ d m => f d (fun u => m (s.trans u))

structure One (F : Family α) (R G : Set α) : Prop where
  h : Saturated F
  g : F G
  rg : R ⊑ Gᶜ
  fix : Fixed F R G
  inc : ∀ ⦃C⦄, Carr F R C → C ⋈ G
  below : ∀ ⦃C⦄, Carr F R C → ∀ ⦃L⦄, F L → L ⊏ C → L ⊑ G

/-- Upper members of the fixed member which contain i. -/
def profile (F : Family α) (G : Set α) (i : α) : Family α :=
  fun U => F U ∧ G ⊑ U ∧ U i

variable (z : One F R G)
include z

theorem One.thin (c : Carr F R C) : Thin F R C :=
  fun _ l lc ⟨_, li, ri⟩ => z.rg ri (z.below c l lc li)

variable [Listing α]

/-- If every carrier of i contains L, then a member above G containing
i but missing j shows that every carrier of j also contains L. -/
private theorem One.relay (ri : R i) (l : F L) (lg : L ⊑ G)
    (sub : ∀ ⦃C⦄, Carrier F i C → L ⊑ C)
    (u : F U) (gu : G ⊑ U) (ui : U i) (uj : ¬ U j)
    {E : Set α} (e : Carrier F j E) : L ⊑ E := by
  obtain ⟨C, c, cu⟩ := carrier_below u ui
  have dia : Diamond F L U :=
    ⟨l, u, C, G, c.mem, z.g, sub c, lg, cu, gu, z.inc ⟨i, ri, c⟩⟩
  exact (z.h.rule dia e.mem).resolve_right (not_sub e.has uj)

/-- Impose one more equation per partial member, grouping coordinates
by the carrier of an assigned partner. -/
private theorem One.matching (sep : ∀ ⦃C⦄, Carr F R C → ¬ Part F T C)
    (large : 2 * cost F R ≤ card R + card (Part F R ∩ₛ Part F T) + card (Part F R ∩ₛ Raise F R)) :
    ∃ V, V ⊑ R ∧ (∃ i, V i) ∧ Balanced F V ∧ ∀ i, V i →
      ∃ j U W, V j ∧ F U ∧ G ⊑ U ∧ U i ∧ ¬ U j ∧ F W ∧ G ⊑ W ∧ W j ∧ ¬ W i := by
  obtain ⟨q, hq⟩ := choose_on R (fun i Q => Avoider F i Q ∧ G ⊑ Q)
    (fun _ ri => avoider_above z.g (z.rg ri))
  obtain ⟨c, hc⟩ := choose_on R (fun i C => Partner F i C (q i))
    (fun i ri => (hq i ri).1.partner z.h)
  have split := card_partition (Part F R) (Part F T)
  have k : cost F R = card (Part F R) + 1 := rfl
  have part (i) (ri : R i) : (Part F R ∖ₛ Part F T) (c i) := by
    have ci := (hc i ri).c
    have cr : Carr F R (c i) := ⟨i, ri, ci⟩
    refine ⟨⟨ci.mem, cr.hit, ?_⟩, sep cr⟩
    intro sc
    have bound := one_carrier_bound (X := c i) (R := R) z.h
      (fun j rj => ⟨ci.mem, sc rj, fun _ l lc lj => z.thin cr l lc ⟨j, lj, rj⟩⟩)
    omega
  let group (C : Set α) : Set α := fun i => c i = C
  let extra := (elems (Part F R ∖ₛ Part F T)).map group
  obtain ⟨w, wr, b, bal, aux⟩ := balance_reduced F R extra
  have size : extra.length = card (Part F R ∖ₛ Part F T) := by simp [extra, card]
  have nv : 0 < card (supp w) := by omega
  refine ⟨supp w, wr, card_pos.mp nv, ⟨w, rfl, bal⟩, ?_⟩
  intro i vi
  have ri := wr vi
  have zero := aux (group (c i)) (List.mem_map.mpr ⟨c i, mem_elems.mpr (part i ri), rfl⟩)
  obtain ⟨j, eq, vj, ne⟩ := other_weight zero (show group (c i) i from rfl) vi
  have rj := wr vj
  have pi := hc i ri
  have pj := hc j rj
  change c j = c i at eq
  have ci : c j i := eq.symm ▸ pi.c.has
  have cj : c i j := eq ▸ pj.c.has
  exact ⟨j, q j, q i, vj, pj.q.mem, (hq j rj).2, pj.rest ci ne.symm, pj.q.lacks,
    pi.q.mem, (hq i ri).2, pi.rest cj ne, pi.q.lacks⟩

/-- The relevant diamond bottoms are all below the fixed member.
A vertex must contain them and have a separating upper member. -/
private def Visible (F : Family α) (V G : Set α) : Family α :=
  fun D => Carr F V D ∧ (∀ ⦃A T⦄, Diamond F A T → ¬ V ⊑ T → A ⊑ D) ∧
    ∃ U, F U ∧ G ⊑ U ∧ D ⊑ U ∧ ¬ V ⊑ U

private theorem One.to_bottom (vr : V ⊑ R) (b : Balanced F V)
    (e : Visible F V G D) :
    ∃ Y T B C, F Y ∧ D ⊑ Y ∧ ¬ V ⊑ Y ∧ F T ∧ Fork F D T B C ∧ V ⊑ B ∧ V ⊑ C ∧ ¬ Y ⊑ T := by
  obtain ⟨⟨i, vi, d⟩, base, W, w, gw, dw, lack⟩ := e
  have dr : Carr F R D := ⟨i, vr vi, d⟩
  have hit : Hits D V := ⟨i, d.has, vi⟩
  have thin := z.thin dr
  obtain ⟨X, t⟩ := b.test z.h D
  cases z.h.witness (t.missing ⟨i, vi⟩) with
  | @bottom B C T Y p ft y xy yt =>
    have dy := (z.h.rule ((t.bot p).diamond d.mem ft) y).resolve_right yt
    exact ⟨Y, T, B, C, y, dy, fun vy => xy (t.take dy vy), ft, t.bot p,
      (t.hi p.fb p.ab).2, (t.hi p.fc p.ac).2, yt⟩
  | @top A B C Y a p y ay yx =>
    obtain ⟨yd, yv⟩ := t.top_iso z.h d.mem a p y ay yx
    have dy : D ⊑ Y := byContradiction fun n =>
      thin y ⟨yd, n⟩ (yv.symm.mono vr).symm
    exact (ay ((t.top p).endpoints.1.trans dy)).elim
  | @isolated A T dia ax xt =>
    apply False.elim
    by_cases vt : V ⊑ T
    · have dt : ¬ D ⊑ T := fun u => xt (t.take u vt)
      have ad := (z.h.rule dia d.mem).resolve_right dt
      have lt : A ⊏ D := ⟨ad, fun da => dt (da.trans dia.strict.1)⟩
      exact ax (t.put ad (fun e => thin dia.bot lt (e.symm.mono vr).symm))
    · have ag := z.fix.restrict vr dia vt
      exact ax (t.put (base dia vt) (fun ⟨_, ai, vi⟩ => z.rg (vr vi) (ag ai)))
  | @middle L U M l u m lx xu lm mu inc ch =>
    obtain ⟨j, vj, wj⟩ := exists_diff lack
    have ld := t.below hit l lx
    obtain ⟨du, vu⟩ := t.hi u xu
    obtain ⟨C, c, cu⟩ := carrier_below u (vu vj)
    have cr : Carr F R C := ⟨j, vr vj, c⟩
    have dia : Diamond F L W :=
      ⟨l, w, D, G, d.mem, z.g, ld.1, z.below dr l ld, dw, gw, z.inc dr⟩
    have lc := (z.h.rule dia c.mem).resolve_right (not_sub c.has wj)
    have cd := ch c.mem d.mem lc cu ld.1 du
    have ne : C ≠ D := fun e => wj (dw (e ▸ c.has))
    exact ((z.thin cr).inc thin cr dr ne).false_of cd |>.elim

/-- Lemma 6, with no assumption on tops of diamonds meeting R. -/
theorem One.bound (sep : ∀ ⦃C⦄, Carr F R C → ¬ Part F T C) :
    card R + card (Part F R ∩ₛ Part F T) + card (Part F R ∩ₛ Raise F R) + 1 ≤ 2 * cost F R := by
  by_contra no
  obtain ⟨V, vr, nv, b, match'⟩ := z.matching sep (by omega)
  obtain ⟨i, vi, opt⟩ := argmin V (fun i => card (profile F G i)) nv
  obtain ⟨j, U, W, vj, u, gu, ui, uj, w, gw, wj, wi⟩ := match' i vi
  obtain ⟨D, d, du⟩ := carrier_below u ui
  obtain ⟨E, e, ew⟩ := carrier_below w wj
  have covers (A T) (dia : Diamond F A T) (vt : ¬ V ⊑ T) :
      A ⊑ D ∧ A ⊑ E := by
    obtain ⟨k, vk, tk⟩ := exists_diff vt
    have ag := z.fix.restrict vr dia vt
    have first : ∀ ⦃C⦄, Carrier F k C → A ⊑ C :=
      fun _ c => (z.h.rule dia c.mem).resolve_right (not_sub c.has tk)
    have all : ∀ ⦃C⦄, Carrier F j C → A ⊑ C := by
      by_cases le : profile F G k ⊑ profile F G i
      · have eq := eq_of_size le (opt k vk)
        have uk : U k := (show profile F G k U from eq.symm ▸
          (show profile F G i U from ⟨u, gu, ui⟩)).2.2
        exact fun _ c => z.relay (vr vk) dia.bot ag first u gu uk uj c
      · obtain ⟨T, ⟨t, gt, th⟩, nt⟩ := exists_diff le
        have mid : ∀ ⦃C⦄, Carrier F i C → A ⊑ C :=
          fun _ c => z.relay (vr vk) dia.bot ag first t gt th (fun ti => nt ⟨t, gt, ti⟩) c
        exact fun _ c => z.relay (vr vi) dia.bot ag mid u gu ui uj c
    exact ⟨z.relay (vr vj) dia.bot ag all w gw wj wi d, all e⟩
  have a : Visible F V G D :=
    ⟨⟨i, vi, d⟩, fun _ _ f g => (covers _ _ f g).1, U, u, gu, du, not_sub vj uj⟩
  have a' : Visible F V G E :=
    ⟨⟨j, vj, e⟩, fun _ _ f g => (covers _ _ f g).2, W, w, gw, ew, not_sub vi wi⟩
  have inc : D ⋈ E := ⟨fun de => wi (ew (de d.has)), fun ed => uj (du (ed e.has))⟩
  apply no_bottom_graph (V := V) z.h (Visible F V G) ⟨D, a⟩ (fun _ x => x.1.mem)
  intro C c
  obtain ⟨Y, T, B, H, y, cy, m, t, p, bv, hv, yt⟩ := z.to_bottom vr b c
  refine ⟨Y, T, B, H, y, cy, m, t, p, bv, hv, yt, ?_⟩
  by_contra n
  have sub {X} (x : Visible F V G X) : X ⊑ Y :=
    byContradiction fun ny => n ⟨X, x, ny⟩
  obtain ⟨k, vk, yk⟩ := exists_diff m
  obtain ⟨r, Z, _, rV, zz, gz, zk, zr, _⟩ := match' k vk
  obtain ⟨K, f, kz⟩ := carrier_below zz zk
  refine yk (sub (X := K) ⟨⟨k, vk, f⟩, ?_, Z, zz, gz, kz, not_sub rV zr⟩ f.has)
  intro A P dia lack
  have q : Diamond F A Y :=
    ⟨dia.bot, y, D, E, d.mem, e.mem, a.2.1 dia lack, a'.2.1 dia lack, sub a, sub a', inc⟩
  exact (z.h.rule q f.mem).resolve_right (not_sub f.has yk)

end
end Saturation

/-! ## DifferenceBound -/

/-! The local difference estimate, Lemma 7. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} [Listing α] {F : Family α} {S R D W E X G C : Set α}

omit [Listing α] in
private theorem get_fixed (dw : D ⊑ W) (no : D ⊑ (Unfixed F W X)ᶜ) : Fixed F D X := by
  intro A T dia miss
  obtain ⟨i, di, ti⟩ := exists_diff miss
  exact byContradiction fun ax => no di ⟨dw di, A, T, dia, ti, ax⟩

omit [Listing α] in
private theorem get_upper (no : E ⊑ (LowLabels F R)ᶜ) (er : E ⊑ R) : Upper F E := by
  rintro A T dia ⟨i, ai, ei⟩ Y y miss
  exact byContradiction fun yt =>
    no ei ⟨er ei, A, T, dia, ai, dia.top, Y, y, yt, fun h => miss (er.trans h)⟩

omit [Listing α] in
private theorem restrict_light (rd : R ⊑ D) (l : R ⊑ Light F D) : R ⊑ Light F R := by
  intro i ri
  obtain ⟨C, c, thin, ci⟩ := l ri
  exact ⟨C, c, fun _ n lc e => thin n lc (e.symm.mono rd).symm, ci⟩

omit [Listing α] in
private theorem high_light {Q : Set α} {i : α} (q : F Q) (high : High F D Q)
    (qi : ¬ Q i) : Light Fᵈ D i := by
  refine ⟨Qᶜ, toDual q, ?_, qi⟩
  rintro L l lc ⟨j, lj, dj⟩
  have u : Q ⊏ Lᶜ := by simpa using (show Qᶜᶜ ⊏ Lᶜ from compl_strict.mpr lc)
  exact high (U := Lᶜ) l u dj lj

private theorem no_heavy_carrier (h : Saturated F) (clean : Clean F S)
    (x : F X) (g : F G) (xg : ¬ X ⊑ G) (ds : D ⊑ S) (dg : D ⊑ G) (dx : D ⊑ Xᶜ)
    (fixed : Fixed F D X) (rd : R ⊑ D) (no : R ⊑ (Light Fᵈ D)ᶜ) (c : Carr F R C) :
    C ⋈ X ∧ (∀ ⦃L⦄, F L → L ⊏ C → L ⊑ X) := by
  obtain ⟨i, ri, ci⟩ := c
  have di := rd ri
  obtain ⟨Q, p⟩ := ci.partner h
  have ex : ∃ U, F U ∧ Q ⊏ U ∧ ¬ D ⊑ U := by
    by_contra n
    have high : High F D Q := fun U u qu => byContradiction fun m => n ⟨U, u, qu, m⟩
    exact no ri (high_light p.q.mem high p.q.lacks)
  obtain ⟨U, u, qu, du⟩ := ex
  have below : ∀ ⦃L⦄, F L → L ⊏ C → L ⊑ X ∧ L ⊑ G := by
    intro L l lc
    have dia := p.diamond (clean (ds di)) l u lc qu
    exact ⟨fixed dia du, (h.rule dia g).resolve_right (fun gu => du (dg.trans gu))⟩
  have cx := not_sub ci.has (show ¬ X i from dx di)
  exact ⟨⟨cx, fun xc => xg (below x ⟨xc, cx⟩).2⟩, fun _ l lc => (below l lc).1⟩

private theorem without_dual_type (h : Saturated F) (clean : Clean F S)
    (x : F X) (g : F G) (xg : ¬ X ⊑ G) (ds : D ⊑ S) (dg : D ⊑ G) (dx : D ⊑ Xᶜ)
    (fixed : Fixed F D X) (rd : R ⊑ D) (no : R ⊑ (Light Fᵈ D)ᶜ)
    (ws : W ⊑ S) (wg : W ⊑ G) :
    card R + card (Unfixed F W X) + card (Part F S ∩ₛ Raise F S) ≤ 2 * cost F S + 1 := by
  have prop (C) (c : Carr F R C) :=
    no_heavy_carrier h clean x g xg ds dg dx fixed rd no c
  have z : One F R X := ⟨h, x, rd.trans dx, fixed.restrict rd,
    fun _ c => (prop _ c).1, fun _ c => (prop _ c).2⟩
  let A := Unfixed F W X
  have asub : A ⊑ S := fun _ hi => ws hi.1
  have rsub : R ⊑ S := rd.trans ds
  have sep : ∀ ⦃C⦄, Carr F R C → ¬ Part F A C := by
    rintro C c ⟨_, ⟨i, ci, _, L, T, dia, ti, lx⟩, _⟩
    have lc : L ⊏ C := ⟨(h.rule dia c.mem).resolve_right (not_sub ci ti),
      fun cl => ti (dia.strict.1 (cl ci))⟩
    exact lx (z.below c dia.bot lc)
  have sep' : ∀ ⦃i Q⦄, A i → Avoider F i Q → ¬ Part F R Q := by
    rintro i Q ⟨wi, L, T, dia, ti, lx⟩ qi pq
    obtain ⟨C, p⟩ := qi.partner h
    have lc : L ⊏ C := ⟨(h.rule dia p.c.mem).resolve_right (not_sub p.c.has ti),
      fun cl => ti (dia.strict.1 (cl p.c.has))⟩
    have high : High F D Q := by
      intro U u qu
      by_contra du
      exact lx (fixed (p.diamond (clean (ws wi)) dia.bot u lc qu) du)
    obtain ⟨j, rj, qj⟩ := exists_diff pq.2.2
    exact no rj (high_light qi.mem high qj)
  have sepAll : ∀ ⦃i Q⦄, A i → Avoider F i Q → ¬ (Part F R ∪ₛ Raise F S) Q :=
    fun _ _ ii q z => z.elim (sep' ii q) (q.cannot_raise (asub ii))
  have a := z.bound sep
  have b := fixed_bound h clean ws x g xg wg sepAll
  change card A + card (Part F A ∩ₛ (Part F R ∪ₛ Raise F S)) ≤ 2 * cost F A at b
  have union := partial_sum F asub rsub
  change card R + card A + card (Part F S ∩ₛ Raise F S) ≤ 2 * cost F S + 1
  omega

private theorem mixed_bound (h : Saturated F) (clean : Clean F S) (ds : D ⊑ S)
    (rd : R ⊑ D) (l : R ⊑ Light F D) (l' : R ⊑ Light Fᵈ D) :
    card R + card (Part F S ∩ₛ Thin F D) ≤ 6 * cost F S + 2 := by
  let K := LowLabels F R
  let N := LowLabels Fᵈ R
  let E := (R ∖ₛ K) ∖ₛ N
  let B := R ∖ₛ N
  have bn : B ⊑ Nᶜ := fun _ t => t.2
  have eb : E ⊑ B := fun _ t => ⟨t.1.1,t.2⟩
  have er : E ⊑ R := fun _ mi => mi.1.1
  have ek : E ⊑ Kᶜ := fun _ mi => mi.1.2
  have en : E ⊑ Nᶜ := fun _ mi => mi.2
  have rs := rd.trans ds
  obtain ⟨C, ic, c⟩ := low_bound h clean rs er ek (restrict_light rd l)
  obtain ⟨Y, jc, d⟩ := low_bound h.flip clean.flip rs (diff_left R N) bn (restrict_light rd l')
  rw [cost_dual] at d
  change card (K ∖ₛ C) + card (Excluded F S E) ≤ 2 * cost F S at c
  change card (N ∖ₛ Y) + card (Excluded Fᵈ S B) ≤ 2 * cost F S at d
  have ny := card_partition N Y
  by_cases small : card B ≤ 2 * cost F S
  · have yr : card (N ∩ₛ Y) ≤ cost Fᵈ S := by
      apply chain_carriers (M := single Y) h.flip (fun _ i => rs i.1.1)
      · exact fun _ _ g k => .inl ((show _ = Y from g).trans (Eq.symm k) ▸ refl _)
      · exact fun _ hi => ⟨Y, jc hi, rfl⟩
    rw [cost_dual] at yr
    have rem : card R ≤ card B + card N := card_remove R N
    have sub := card_mono (meet_left (Part F S) (Thin F D))
    unfold cost at c d yr small ⊢
    omega
  have save : Part F S ∩ₛ Thin F D ⊑ (Excluded Fᵈ S B)ᵈ := by
    rintro Z ⟨z, thin⟩
    refine ⟨by rw [← dual_part]; exact toDual z, fun t => ?_⟩
    have bs : B ⊑ S := (diff_left _ _).trans rs
    have bd : B ⊑ D := (diff_left _ _).trans rd
    have a := few_in h bs z.1 (fun _ l lc g => thin l lc (g.symm.mono bd).symm)
    have b := few_in h.flip bs (toDual z.1) t
    rw [cost_dual] at b
    have cov : B ⊑ (Z ∩ₛ B) ∪ₛ (Zᶜ ∩ₛ B) :=
      fun i bi => (em (Z i)).imp (fun x => ⟨x,bi⟩) (fun n => ⟨n,bi⟩)
    have bound := card_cover cov
    omega
  have up := get_upper ek er
  have dual := get_upper en er
  have both := both_bound h clean (er.trans rs) up (by simpa using dual.flip)
  have pay := inside_bound (S := S) (R := D) (I := K ∩ₛ C) (J := N ∩ₛ Y) h
    (fun _ b => rs b.1.1) (fun _ b => rs b.1.1) (er.trans rs)
    (fun _ e u => ek e u.1) (fun _ e u => en e u.1) both (fun _ v => rd v.1.1) eb save ic jc
  have a := card_partition K C
  have r1 := card_remove R K
  have r2 : card (R ∖ₛ K) ≤ card E + card N := card_remove (R ∖ₛ K) N
  omega

/-- Lemma 7. -/
theorem difference_bound (h : Saturated F) (clean : Clean F S)
    (x : F X) (g : F G) (xg : ¬ X ⊑ G) (ws : W ⊑ S) (wg : W ⊑ G) (wx : W ⊑ Xᶜ) :
    card W + card (Part F S ∩ₛ incident F) + card (Part F S ∩ₛ High F S) ≤ 10 * cost F S + 4 := by
  let J := Unfixed F W X
  let I := Unfixed Fᵈ W Gᶜ
  let D := (W ∖ₛ J) ∖ₛ I
  have dw : D ⊑ W := fun _ hi => hi.1.1
  have ds := dw.trans ws
  have dg := dw.trans wg
  have dx := dw.trans wx
  have f : Fixed F D X := get_fixed dw (fun _ hi => hi.1.2)
  have f' : Fixed Fᵈ D Gᶜ := get_fixed dw (fun _ hi => hi.2)
  let P := D ∖ₛ Light Fᵈ D
  let Q := D ∖ₛ Light F D
  let M := D ∩ₛ Light F D ∩ₛ Light Fᵈ D
  have first : card P + card J + card (Part F S ∩ₛ Raise F S) ≤ 2 * cost F S + 1 :=
    without_dual_type h clean x g xg ds dg dx f (diff_left _ _) (fun _ hi => hi.2) ws wg
  have xg' : ¬ Gᶜ ⊑ Xᶜ := fun u => xg (compl_sub.mp u)
  have second : card Q + card I + card (Part Fᵈ S ∩ₛ Raise Fᵈ S) ≤ 2 * cost Fᵈ S + 1 := by
    apply without_dual_type h.flip clean.flip (toDual g) (toDual x) xg' ds dx
      (by simpa using dg) f' (diff_left _ _) _ ws wx
    rw [dual_dual]
    exact fun _ hi => hi.2
  rw [cost_dual] at second
  have inc : Part F S ∩ₛ incident F ⊑
      (Part F S ∩ₛ Raise F S) ∪ₛ (Part Fᵈ S ∩ₛ Raise Fᵈ S)ᵈ := by
    rintro Z ⟨z, i⟩
    rcases i.raise clean with u | d
    · exact .inl ⟨z, u⟩
    · exact .inr ⟨by rw [← dual_part]; exact toDual z, d⟩
  have reduction := card_cover inc
  rw [card_dual] at reduction
  have md : M ⊑ D := fun _ mi => mi.1.1
  have l : M ⊑ Light F D := fun _ mi => mi.1.2
  have both := mixed_bound h.flip clean.flip ds md (fun _ mi => mi.2) (by simpa using l)
  rw [cost_dual] at both
  have sub : Part F S ∩ₛ High F S ⊑ (Part Fᵈ S ∩ₛ Thin Fᵈ D)ᵈ := by
    rintro Z ⟨z, high⟩
    refine ⟨by rw [← dual_part]; exact toDual z, ?_⟩
    rintro L e lc ⟨i, li, di⟩
    have u : Z ⊏ Lᶜ := by simpa using (show Zᶜᶜ ⊏ Lᶜ from compl_strict.mpr lc)
    exact high (U := Lᶜ) e u (ds di) li
  have more := card_mono sub
  rw [card_dual] at more
  have cov : D ⊑ (P ∪ₛ Q) ∪ₛ M := by
    intro i ei
    by_cases li : Light F D i
    · by_cases hi : Light Fᵈ D i
      · exact .inr ⟨⟨ei, li⟩, hi⟩
      · exact .inl (.inl ⟨ei, hi⟩)
    · exact .inl (.inr ⟨ei, li⟩)
  have b := card_cover cov
  have c := card_cover (refl (P ∪ₛ Q))
  have r1 := card_remove W J
  have r2 : card (W ∖ₛ J) ≤ card D + card I := card_remove (W ∖ₛ J) I
  omega

end
end Saturation

/-! ## Walk -/

/-! The graph on a family of sets has an arrow X → Y when X is not
a subset of Y. We use shortest paths and, when a path does not exist,
split the family into two parts ordered by inclusion. -/
namespace Saturation
open Classical
noncomputable section
variable {α : Type} {F H G : Family α} {S X Y Z C Q U : Set α}
  {i : α} {d k l : Nat} {p : Nat → Set α}

def Varies (H : Family α) (i : α) : Prop :=
  ∃ X Y, H X ∧ H Y ∧ X i ∧ ¬ Y i

/-- Each member outside a block is below all its members or above all
its members. -/
structure Block (F H : Family α) : Prop where
  sub : H ⊑ F
  mid : ∀ ⦃Z X Y⦄, F Z → H X → H Y → ¬ X ⊑ Z → ¬ Z ⊑ Y → H Z

theorem Block.part (b : Block F H) (varies : S ⊑ Varies H) : Part F S ⊑ H := by
  rintro Z ⟨z, ⟨i, zi, si⟩, mis⟩
  obtain ⟨j, sj, zj⟩ := exists_diff mis
  obtain ⟨X, _, x, _, xj, _⟩ := varies sj
  obtain ⟨_, Y, _, y, _, yi⟩ := varies si
  exact b.mid z x y (not_sub xj zj) (not_sub zi yi)

theorem Block.carrier (b : Block F H) (v : Varies H i) (c : Carrier F i C) : H C := by
  obtain ⟨X, Y, x, y, xi, yi⟩ := v
  by_cases xc : X ⊑ C
  · have e : X = C := byContradiction fun n => c.minimal (b.sub x) (xc.strict n) xi
    exact e ▸ x
  exact b.mid c.mem x y xc (not_sub c.has yi)

theorem Block.avoider (b : Block F H) (v : Varies H i) (q : Avoider F i Q) : H Q := by
  obtain ⟨X, Y, x, y, xi, yi⟩ := v
  by_cases qy : Q ⊑ Y
  · have e : Q = Y := byContradiction fun n => yi (q.maximal (b.sub y) (qy.strict n))
    exact e.symm ▸ y
  exact b.mid q.mem x y (not_sub xi q.lacks) qy

def Walk (H : Family α) (X : Set α) : Set α → Nat → Prop
  | Y, 0 => H X ∧ X = Y
  | Y, n + 1 => H Y ∧ ∃ Z, Walk H X Z n ∧ ¬ Z ⊑ Y

def reachable (H : Family α) (X : Set α) : Family α := fun Y => ∃ n, Walk H X Y n

theorem Walk.mem (w : Walk H X Y k) : H Y := by
  cases k with
  | zero => exact w.2 ▸ w.1
  | succ => exact w.1

theorem Walk.next (w : Walk H X Y k) (z : H Z) (yz : ¬ Y ⊑ Z) :
    Walk H X Z (k + 1) := ⟨z, Y, w, yz⟩

theorem self_reach (x : H X) : reachable H X X := ⟨0, x, rfl⟩

theorem reach_sub (H : Family α) (X : Set α) : reachable H X ⊑ H :=
  fun _ ⟨_, w⟩ => w.mem

theorem ordered_cut (y : reachable H X Y) (z : (H ∖ₛ reachable H X) Z) : Y ⊑ Z :=
  let ⟨k, w⟩ := y
  byContradiction fun g => z.2 ⟨k + 1, w.next z.1 g⟩

theorem Block.left (b : Block F H) (X : Set α) : Block F (reachable H X) := by
  have sub := reach_sub H X
  refine ⟨sub.trans b.sub, ?_⟩
  intro Z A B z a d az zb
  have hz := b.mid z (sub a) (sub d) az zb
  exact byContradiction fun n => az (ordered_cut a ⟨hz, n⟩)

theorem Block.right (b : Block F H) (X : Set α) : Block F (H ∖ₛ reachable H X) := by
  refine ⟨(diff_left _ _).trans b.sub, ?_⟩
  intro Z A B z a d az zb
  exact ⟨b.mid z a.1 d.1 az zb, fun g => zb (ordered_cut g d)⟩

def Short (H : Family α) (X Y : Set α) (k : Nat) : Prop :=
  Walk H X Y k ∧ ∀ r, Walk H X Y r → k ≤ r

theorem Short.arc (a : Short H X Y k) (z : H Z) (yz : ¬ Y ⊑ Z) :
    Walk H X Z (k + 1) := a.1.next z yz

theorem Short.unique (a : Short H X Y k) (b : Short H X Y l) : k = l :=
  Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)

structure Route (H : Family α) (X Y : Set α) (d : Nat) (p : Nat → Set α) : Prop where
  start : p 0 = X
  last : p d = Y
  shortest : ∀ ⦃r⦄, r ≤ d → Short H X (p r) r
  step : ∀ ⦃r⦄, r < d → ¬ p r ⊑ p (r + 1)
  late : ∀ ⦃r⦄, 2 ≤ r → r < d → ∀ ⦃Z l⦄, Walk H X Z l → p r ⊏ Z → r < l
  first : 2 ≤ d → ∀ ⦃L⦄, H L → L ⊏ p 1 → L ⊑ p 2

/-- Choose predecessors backwards. Maximize size at positions two and
later, and minimize at position one. -/
private theorem construct_route [Listing α] (w : Short H X Y d) : ∃ p, Route H X Y d p := by
  induction d generalizing Y with
  | zero =>
    have e : X = Y := w.1.2
    refine ⟨fun _ => X, rfl, e, ?_, fun _ hr => (Nat.not_lt_zero _ hr).elim,
      fun _ _ hr => (Nat.not_lt_zero _ hr).elim, fun g => (by omega : False).elim⟩
    intro r hr
    have eq : r = 0 := by omega
    subst r
    exact ⟨⟨w.1.1, rfl⟩, fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨y, T, v, ty⟩ := w.1
    let B : Family α := fun Z => Walk H X Z d ∧ ¬ Z ⊑ Y
    obtain ⟨Z, ⟨g, zy⟩, small, big⟩ : ∃ Z, B Z ∧
        (d = 1 → ∀ W, B W → card Z ≤ card W) ∧
        (2 ≤ d → ∀ W, B W → card W ≤ card Z) := by
      by_cases a : d = 1
      · obtain ⟨U, u, best⟩ := argmin B card ⟨T, v, ty⟩
        exact ⟨U, u, fun _ => best, fun e => (by omega : False).elim⟩
      · obtain ⟨U, u, best⟩ := argmax B card ⟨T, v, ty⟩
        exact ⟨U, u, fun e => (a e).elim, fun _ => best⟩
    have opt : Short H X Z d :=
      ⟨g, fun r walk => Nat.le_of_succ_le_succ (w.2 _ (walk.next y zy))⟩
    obtain ⟨q, path⟩ := ih opt
    let p (i : Nat) := if i ≤ d then q i else Y
    have eq (i) (a : i ≤ d) : p i = q i := if_pos a
    have last : p (d + 1) = Y := if_neg (by omega)
    refine ⟨p, (eq 0 (Nat.zero_le _)).trans path.start, last, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases a : r ≤ d
      · rw [eq r a]
        exact path.shortest a
      · have e : r = d + 1 := by omega
        rw [e, last]
        exact w
    · intro r hr
      by_cases a : r < d
      · rw [eq r (by omega), eq (r+1) a]
        exact path.step a
      · have e : r = d := by omega
        rw [e, last, eq d (Nat.le_refl _), path.last]
        exact zy
    · intro r ge hr U l u pu
      by_cases a : r < d
      · rw [eq r (Nat.le_of_lt a)] at pu
        exact path.late ge a u pu
      · have e : r = d := by omega
        subst r
        rw [eq d (Nat.le_refl _), path.last] at pu
        have uy : ¬ U ⊑ Y := fun h => zy (pu.1.trans h)
        have lo := w.2 _ (u.next y uy)
        by_contra no
        have b : B U := ⟨(show l = d by omega) ▸ u, uy⟩
        exact Nat.not_le_of_lt (card_lt pu) (big ge U b)
    · intro ge L l lp
      rw [eq 1 (by omega)] at lp
      by_cases a : 2 ≤ d
      · rw [eq 2 a]
        exact path.first a l lp
      · have ed : d = 1 := by omega
        subst d
        rw [path.last] at lp
        rw [last]
        by_contra bad
        have notXL : ¬ q 0 ⊑ L := fun le => path.step (r := 0) (by decide)
          (by rw [path.last]; exact le.trans lp.1)
        have wl := (path.shortest (r := 0) (by decide)).arc l notXL
        exact Nat.not_le_of_lt (card_lt lp) (small rfl L ⟨wl, bad⟩)

theorem get_route [Listing α] (reach : reachable H X Y) : ∃ d p, Route H X Y d p := by
  obtain ⟨t, w⟩ := reach
  let A : Set (Fin (t + 1)) := fun n => Walk H X Y n.val
  obtain ⟨k, g, best⟩ := argmin A Fin.val ⟨⟨t, Nat.lt_succ_self _⟩, w⟩
  refine ⟨k.val, construct_route ⟨g, ?_⟩⟩
  intro r q
  by_cases br : r < t + 1
  · exact best ⟨r, br⟩ q
  · omega

theorem Route.mem (r : Route H X Y d p) (le : k ≤ d) : H (p k) :=
  (r.shortest le).1.mem

theorem Route.skip (r : Route H X Y d p) (gap : k + 2 ≤ l) (bound : l ≤ d) :
    p k ⊑ p l := by
  by_contra bad
  have le := (r.shortest bound).2 _ ((r.shortest (by omega : k ≤ d)).arc (r.mem bound) bad)
  omega

theorem Route.inject (r : Route H X Y d p) (i j : Fin d)
    (eq : p i.val = p j.val) : i = j :=
  Fin.ext ((r.shortest (Nat.le_of_lt i.isLt)).unique
    (eq.symm ▸ r.shortest (Nat.le_of_lt j.isLt)))

end
end Saturation

/-! ## PathChains -/

/-! The intervals between every second vertex form two chains.
For each chain, count the coordinates with a carrier there by
injecting them into the block via partners. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} {F H : Family α} {S X Y Z C : Set α}
  {i : α} {d k : Nat} {p : Nat → Set α}

def segment (H : Family α) (p : Nat → Set α) (d a : Nat) : Family α :=
  fun C => H C ∧ ∃ t, t ≤ d ∧ t % 2 = a ∧ C ⊑ p t ∧
    (t ≤ 1 → C = p t) ∧ (2 ≤ t → p (t-2) ⊑ C)

def onChain (F H : Family α) (p : Nat → Set α) (d a : Nat) : Set α :=
  fun i => ∃ C, Carrier F i C ∧ segment H p d a C

def charged (F H : Family α) (p : Nat → Set α) (d a : Nat) : Family α :=
  fun Q => ∃ i C, ¬ Edge F i ∧ Partner F i C Q ∧ segment H p d a C

def away (F H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat) : Prop :=
  ∀ ⦃i C a⦄, S i → Carrier F i C → segment H p d a C → False

variable (r : Route H X Y d p)
include r

theorem Route.on_path (le : k ≤ d) : segment H p d (k % 2) (p k) :=
  ⟨r.mem le, k, le, rfl, refl _, fun _ => rfl, fun g => r.skip (by omega) le⟩

theorem Route.segment_chain (h : Saturated F) (b : Block F H) (a : Nat) :
    IsChain (segment H p d a) := by
  rintro C D ⟨c, t, td, ta, cp, c0, c1⟩ ⟨e, u, ud, ua, dp, d0, d1⟩
  have along (m n : Nat) (mn : m < n) (parity : m % 2 = n % 2) (nd : n ≤ d) :
      2 ≤ n ∧ p m ⊑ p (n-2) := by
    refine ⟨by omega, ?_⟩
    by_cases eq : m = n - 2
    · rw [eq]
      exact refl _
    · exact r.skip (by omega) (by omega)
  by_cases g : t < u
  · have x := along t u g (ta.trans ua.symm) ud
    exact .inl (cp.trans (x.2.trans (d1 x.1)))
  by_cases j : u < t
  · have x := along u t j (ua.trans ta.symm) td
    exact .inr (dp.trans (x.2.trans (c1 x.1)))
  have eq : u = t := by omega
  subst u
  by_cases ge : 2 ≤ t
  · have no1 : ¬ p (t-2) ⊑ p (t-1) := by
      rw [show t-1 = (t-2)+1 by omega]
      exact r.step (by omega)
    have no2 : ¬ p (t-1) ⊑ p t := by
      have no := r.step (by omega : t-1 < d)
      rwa [show (t-1)+1 = t by omega] at no
    exact h.chain (b.sub (r.mem (by omega))) (b.sub (r.mem td)) (b.sub (r.mem (by omega)))
      no1 no2 (b.sub c) (b.sub e) (c1 ge) cp (d1 ge) dp
  · exact .inl (by rw [d0 (by omega)]; exact cp)

variable [Listing α]

theorem Route.segment_bound (h : Saturated F) (b : Block F H)
    (varies : S ⊑ Varies H) (a : Nat)
    (clean : Clean F S) :
    card (S ∩ₛ onChain F H p d a) ≤ card (H ∩ₛ charged F H p d a) := by
  refine card_le_rel (fun i Q => ∃ C, Partner F i C Q ∧ segment H p d a C) ?_ ?_
  · rintro i ⟨si, C, c, g⟩
    obtain ⟨Q, q⟩ := c.partner h
    exact ⟨Q, mem_elems.mpr ⟨b.avoider (varies si) q.q, i, C, clean si, q, g⟩, C, q, g⟩
  · rintro i _ j _ Q ⟨C, c, g⟩ ⟨D, e, f⟩
    rcases r.segment_chain h b a g f with cd | dc
    · exact e.only (cd c.c.has) c.q.lacks
    · exact (c.only (dc e.c.has) e.q.lacks).symm

theorem Route.start_misses (b : Block F H) (varies : S ⊑ Varies H)
    (lo : ∀ D, H D → card X ≤ card D) (free : away F H S p d) : S ⊑ Xᶜ := by
  intro i si xi
  have x : H X := r.start ▸ r.mem (Nat.zero_le _)
  obtain ⟨C, c, cx⟩ := carrier_below (b.sub x) xi
  have e := eq_of_size cx (lo C (b.carrier (varies si) c))
  exact free si c (by rw [e, ← r.start]; exact r.on_path (Nat.zero_le _))

end
end Saturation

/-! ## PathBound -/

/-! After the two chains are removed, every member has a partial trace
at most twice. The coordinates missed by the remaining groups are
counted using partners at the last vertex before the first occurrence. -/
namespace Saturation
open Classical
noncomputable section

private theorem swap_counts {α β : Type} [Listing α] [Listing β]
    (A : Set α) (B : Set β) (w : α → β → Nat) :
    total A (fun i => total B (w i)) = total B (fun j => total A (fun i => w i j)) := by
  unfold total
  induction elems A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction elems B with
    | nil => rfl
    | cons b bs ih => simp [← ih]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    induction elems B with
    | nil => rfl
    | cons b bs hb =>
      simp only [List.map_cons, List.sum_cons] at hb ⊢
      omega

variable {α : Type} {F H : Family α} {S X Y Z : Set α}
  {i : α} {d : Nat} {p : Nat → Set α}

def gap (H : Family α) (S : Set α) (p : Nat → Set α) (k : Nat) : Set α :=
  fun i => (S i ∧ p (k+1) i) ∧ ¬ p k i ∧ ∃ U, H U ∧ p k ⊏ U ∧ ¬ U i

def entries (F H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat)
    (Z : Set α) : Set (Fin d) := fun k => Part F (gap H S p k.val) Z

def visited (p : Nat → Set α) (d : Nat) : Family α :=
  fun Z => ∃ k : Fin d, p k.val = Z

theorem gap_sub (H : Family α) (S : Set α) (p : Nat → Set α) (k : Nat) : gap H S p k ⊑ S :=
  fun _ g => g.1.1

private theorem entry_edges {k : Fin d} (a : entries F H S p d Z k) :
    ¬ p (k.val + 1) ⊑ Z ∧ ¬ Z ⊑ p k.val := by
  obtain ⟨i, zi, hi⟩ := a.2.1
  obtain ⟨j, hj, zj⟩ := exists_diff a.2.2
  exact ⟨not_sub hj.1.2 zj, not_sub zi hi.2.1⟩

private theorem interval_bound {T : Set (Fin d)} (l m : Nat)
    (b : ∀ j, T j → l ≤ j.val ∧ j.val < l + m) : card T ≤ m := by
  rw [← (show (List.range m).length = m from List.length_range)]
  refine card_le_rel (fun i k => i.val = l + k) ?_ ?_
  · intro i ti
    have c := b i ti
    exact ⟨i.val - l, List.mem_range.mpr (by omega), by omega⟩
  · exact fun _ _ _ _ _ h g => Fin.ext (h.trans g.symm)

variable (r : Route H X Y d p)
include r

/-- A member active at step j cannot be reached before j. -/
private theorem Route.early {j : Fin d} {l : Nat} (miss : S ⊑ Xᶜ) (u : Walk H X Z l)
    (a : entries F H S p d Z j) : j.val ≤ l := by
  obtain ⟨i, zi, ⟨si, _⟩, _, U, hu, pu, ui⟩ := a.2.1
  by_cases g : 2 ≤ j.val
  · have late := r.late g j.isLt (u.next hu (not_sub zi ui)) pu
    omega
  by_cases e : l = 0
  · subst l
    have eq : X = Z := u.2
    exact (miss si (eq.symm ▸ zi)).elim
  · omega

variable [Listing α]

/-- Above position zero a carrier outside the interval gives a shortcut. -/
private theorem Route.shortcut (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (z : H Z) {j : Fin d} (pos : 1 ≤ j.val)
    (a : entries F H S p d Z j) : Walk H X Z (j.val+1) := by
  obtain ⟨i, ⟨⟨si, pi⟩, _⟩, zi⟩ := exists_diff a.2.2
  obtain ⟨C, c, le⟩ := carrier_below (b.sub (r.mem j.isLt)) pi
  have hc := b.carrier (varies si) c
  have no : ¬ p (j.val-1) ⊑ C := by
    intro g
    apply free si c (a := (j.val+1)%2)
    refine ⟨hc, j.val+1, j.isLt, rfl, le, fun t => (by omega : False).elim, ?_⟩
    intro _
    rw [show j.val + 1 - 2 = j.val - 1 by omega]
    exact g
  have w := (r.shortest (by omega : j.val-1 ≤ d)).arc hc no
  rw [show j.val-1+1 = j.val by omega] at w
  exact w.next z (not_sub c.has zi)

/-- A carrier for a remaining coordinate from the first step
lies below both the first and second successors. -/
private theorem Route.first_carrier (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (hd : 2 ≤ d) (g : gap H S p 0 i) :
    ∃ C, Carrier F i C ∧ C ⊑ p 1 ∧ C ⊑ p 2 := by
  obtain ⟨C, c, le⟩ := carrier_below (b.sub (r.mem (by omega : 1 ≤ d))) g.1.2
  have ne : C ≠ p 1 := fun e => free g.1.1 c (e.symm ▸ r.on_path (by omega : 1 ≤ d))
  exact ⟨C, c, le, r.first hd (b.carrier (varies g.1.1) c) (le.strict ne)⟩

/-- Activity at step two implies that the first group is entirely present. -/
private theorem Route.first_full (h : Saturated F) (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (hd : 2 < d) (t : Part F (gap H S p 2) Z) :
    gap H S p 0 ⊑ Z := by
  obtain ⟨j, zj, _, _, U, hu, pu, uj⟩ := t.2.1
  have le : p 1 ⊑ U := by
    by_contra no
    have e := r.late (Nat.le_refl 2) hd ((r.shortest (by omega : 1 ≤ d)).arc hu no) pu
    omega
  have inc : p 1 ⋈ p 2 :=
    ⟨r.step (by omega : 1 < d), fun g =>
      r.step (by omega : 0 < d) ((r.skip (k := 0) (l := 2) (by decide) (by omega)).trans g)⟩
  intro i si
  obtain ⟨C, c, u, v⟩ := r.first_carrier b varies free (by omega) si
  have dia : Diamond F C U :=
    ⟨c.mem, b.sub hu, p 1, p 2, b.sub (r.mem (by omega)), b.sub (r.mem (by omega)),
      u, v, le, pu.1, inc⟩
  exact ((h.rule dia t.1).resolve_right (not_sub zj uj)) c.has

private theorem Route.two (h : Saturated F) (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (miss : S ⊑ Xᶜ) (z : H Z) :
    card (entries F H S p d Z) ≤ 2 := by
  by_cases ex : ∃ i, entries F H S p d Z i
  · obtain ⟨i, e, best⟩ := argmin (entries F H S p d Z) Fin.val ex
    apply interval_bound i.val 2
    intro j t
    refine ⟨best j t, ?_⟩
    by_cases pos : 1 ≤ i.val
    · have le := r.early miss (r.shortcut b varies free z pos e) t
      omega
    have le := r.early miss ((r.shortest i.isLt).arc z (entry_edges e).1) t
    by_contra no
    have a : i.val = 0 := by omega
    have g : j.val = 2 := by omega
    change Part F (gap H S p i.val) Z at e
    change Part F (gap H S p j.val) Z at t
    rw [a] at e
    rw [g] at t
    exact e.2.2 (r.first_full h b varies free (by omega) t)
  · have n := mt card_pos.mp ex
    omega

private theorem Route.no_visit (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (miss : S ⊑ Xᶜ) (v : visited p d Z) :
    card (entries F H S p d Z) = 0 := by
  obtain ⟨k, rfl⟩ := v
  have kle := Nat.le_of_lt k.isLt
  by_contra no
  obtain ⟨j, t⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  have hi := r.early miss (r.shortest kle).1 t
  have ne : k.val ≠ j.val := fun e => (entry_edges t).2 (by rw [e]; exact refl _)
  have ne' : k.val ≠ j.val + 1 := fun e => (entry_edges t).1 (by rw [e]; exact refl _)
  by_cases pos : 1 ≤ j.val
  · have lo := (r.shortest kle).2 _ (r.shortcut b varies free (r.mem kle) pos t)
    omega
  have lo := (r.shortest kle).2 _ ((r.shortest j.isLt).arc (r.mem kle) (entry_edges t).1)
  change Part F (gap H S p j.val) (p k.val) at t
  rw [show j.val = 0 by omega, show k.val = 2 by omega] at t
  apply t.2.2
  intro i g
  obtain ⟨C, c, _, le⟩ := r.first_carrier b varies free (by omega) g
  exact le c.has

/-- The earlier of two active steps has a saving if the corresponding
chain of carriers has charged Z. -/
private theorem Route.charged_high (h : Saturated F) (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (miss : S ⊑ Xᶜ) {j k : Fin d} (jk : j.val < k.val)
    (aj : entries F H S p d Z j) (ak : entries F H S p d Z k)
    (ch : charged F H p d ((j.val+1)%2) Z) : High F (gap H S p j.val) Z := by
  obtain ⟨i, C, ne, q, seg⟩ := ch
  have z : H Z := b.part ((gap_sub H S p j.val).trans varies) aj
  have no : ¬ p (j.val+1) ⊑ C := by
    obtain ⟨a, ga, za⟩ := exists_diff aj.2.2
    intro le
    have e := q.only (le ga.1.2) za
    exact free (e ▸ ga.1.1) q.c seg
  obtain ⟨_, t, td, par, cp, c0, c1⟩ := seg
  have e : t = j.val + 1 := by
    by_cases a : t < j.val+1
    · have w := (r.shortest td).arc z (fun l => q.q.lacks (l (cp q.c.has)))
      have hi := r.early miss w ak
      omega
    by_contra g
    have u := c1 (by omega)
    apply no
    by_cases eq : j.val + 1 = t-2
    · rw [eq]; exact u
    · exact (r.skip (by omega : j.val+1+2 ≤ t-2) (by omega)).trans u
  subst t
  have pos : 1 ≤ j.val := by
    by_contra a
    exact no (by rw [c0 (by omega)]; exact refl _)
  have le : p (j.val-1) ⊑ C := by
    have u := c1 (by omega)
    rwa [show j.val+1-2 = j.val-1 by omega] at u
  have lt : p (j.val-1) ⊏ C := by
    refine ⟨le, fun g => ?_⟩
    have w := (r.shortest (by omega : j.val-1 ≤ d)).arc z (fun l => q.q.lacks (l (g q.c.has)))
    have hi := r.early miss w ak
    omega
  intro U u zu a ga
  have dia := q.diamond ne (b.sub (r.mem (by omega))) u lt zu
  obtain ⟨D, c, dp⟩ := carrier_below (b.sub (r.mem j.isLt)) ga.1.2
  rcases h.rule dia c.mem with below | up
  · apply False.elim
    apply free ga.1.1 c (a := (j.val+1)%2)
    refine ⟨b.carrier (varies ga.1.1) c, j.val+1, j.isLt, rfl, dp,
      fun e => (by omega : False).elim, fun _ => ?_⟩
    rw [show j.val+1-2 = j.val-1 by omega]
    exact below
  · exact up c.has

def extraRebate (F H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat) (Z : Set α) : Nat :=
  total (full : Set (Fin d)) (fun k =>
    tick ((Part F (gap H S p k.val) ∩ₛ High F (gap H S p k.val)) Z))

private theorem Route.saving (h : Saturated F) (b : Block F H)
    (varies : S ⊑ Varies H) (free : away F H S p d) (miss : S ⊑ Xᶜ)
    (two : 2 ≤ card (entries F H S p d Z))
    (ev : charged F H p d 0 Z) (od : charged F H p d 1 Z) :
    1 ≤ extraRebate F H S p d Z := by
  obtain ⟨j, aj, best⟩ := argmin (entries F H S p d Z) Fin.val (card_pos.mp (by omega))
  have ex : ∃ k, entries F H S p d Z k ∧ j.val < k.val := by
    by_contra n
    have bound := interval_bound (T := entries F H S p d Z) j.val 1
      (fun k t => ⟨best k t, by have a : ¬ j.val < k.val := fun b => n ⟨k,t,b⟩; omega⟩)
    omega
  obtain ⟨k, ak, jk⟩ := ex
  have pay : charged F H p d ((j.val+1)%2) Z := by
    by_cases eq : (j.val+1)%2 = 0
    · rw [eq]; exact ev
    · rw [show (j.val+1)%2 = 1 by omega]; exact od
  have high := r.charged_high h b varies free miss jk aj ak pay
  unfold extraRebate
  rw [total_tick]
  exact card_pos.mpr ⟨j, trivial, aj, high⟩

def rebate (F H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat) (Z : Set α) : Nat :=
  total (full : Set (Fin d)) (fun k => tick ((Part F (gap H S p k.val) ∩ₛ incident F) Z))

def expense (F H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat) (Z : Set α) : Nat :=
  10 * card (entries F H S p d Z) + 14 * tick (visited p d Z) + 1 +
    tick (charged F H p d 0 Z) + tick (charged F H p d 1 Z)

theorem Route.expense_bound (h : Saturated F) (b : Block F H) (varies : S ⊑ Varies H)
    (free : away F H S p d) (miss : S ⊑ Xᶜ) (z : H Z) :
    expense F H S p d Z + 2 * tick (incident F Z) ≤ 22 + rebate F H S p d Z + extraRebate F H S p d Z := by
  unfold expense
  have a := r.two h b varies free miss z
  have ev := tick_le (charged F H p d 0 Z)
  have od := tick_le (charged F H p d 1 Z)
  have joined : tick (charged F H p d 0 Z) + tick (charged F H p d 1 Z) ≤
      1 + extraRebate F H S p d Z ∨ card (entries F H S p d Z) ≤ 1 := by
    by_cases few : card (entries F H S p d Z) ≤ 1
    · exact .inr few
    left
    by_cases e : charged F H p d 0 Z
    · by_cases g : charged F H p d 1 Z
      · have save := r.saving h b varies free miss (by omega) e g
        omega
      · have n : tick (charged F H p d 1 Z) = 0 := if_neg g
        omega
    · have n : tick (charged F H p d 0 Z) = 0 := if_neg e
      omega
  have reward := tick_le (incident F Z)
  have count := tick_le (visited p d Z)
  by_cases v : visited p d Z
  · have g := r.no_visit b varies free miss v
    omega
  have zero : tick (visited p d Z) = 0 := if_neg v
  by_cases ia : incident F Z
  · have eq : rebate F H S p d Z = card (entries F H S p d Z) := by
      unfold rebate
      have e : (fun k : Fin d => (Part F (gap H S p k.val) ∩ₛ incident F) Z) =
          entries F H S p d Z := by
        funext k
        exact propext ⟨And.left, fun t => ⟨t, ia⟩⟩
      have pay := total_sub (sub_full (entries F H S p d Z))
      exact (congrArg (fun f => total (full : Set (Fin d)) (fun k => tick (f k))) e).trans pay
    omega
  · have n : tick (incident F Z) = 0 := if_neg ia
    omega

private theorem Route.visits : d ≤ total H (fun Z => tick (visited p d Z)) := by
  rw [total_tick]
  apply Nat.le_trans (Nat.le_of_eq (card_fin d).symm)
  refine card_le_rel (k := elems (H ∩ₛ visited p d)) (fun i Z => p i.val = Z) ?_ ?_
  · exact fun i _ => ⟨_, mem_elems.mpr ⟨r.mem (Nat.le_of_lt i.isLt), i, rfl⟩, rfl⟩
  · exact fun i _ j _ _ u v => r.inject i j (u.trans v.symm)

omit r

private def paid (H : Family α) (S : Set α) (p : Nat → Set α) (d : Nat) : Set α :=
  fun i => ∃ j : Fin d, gap H S p j.val i

include r

private theorem Route.gap_cost (h : Saturated F) (b : Block F H) (clean : Clean F S)
    (varies : S ⊑ Varies H) :
    total (full : Set (Fin d)) (fun k => card (gap H S p k.val)) +
    total H (rebate F H S p d) + total H (extraRebate F H S p d) ≤
    10 * total H (fun Z => card (entries F H S p d Z)) + 14 * d := by
  let fee (k : Fin d) := fun Z => tick (Part F (gap H S p k.val) Z)
  let save (k : Fin d) := fun Z => tick ((Part F (gap H S p k.val) ∩ₛ incident F) Z)
  let more (k : Fin d) := fun Z =>
    tick ((Part F (gap H S p k.val) ∩ₛ High F (gap H S p k.val)) Z)
  have pay (k : Fin d) :
      card (gap H S p k.val) + total H (save k) + total H (more k) ≤ 10 * total H (fee k) + 14 := by
    have sub := gap_sub H S p k.val
    have pay := b.part (sub.trans varies)
    have eq : total H (fee k) = card (Part F (gap H S p k.val)) := total_sub pay
    have eq' : total H (save k) = card (Part F (gap H S p k.val) ∩ₛ incident F) :=
      total_sub ((meet_left _ _).trans pay)
    have m : total H (more k) = card (Part F (gap H S p k.val) ∩ₛ High F (gap H S p k.val)) :=
      total_sub ((meet_left _ _).trans pay)
    rw [eq, eq', m]
    have low := difference_bound (W := gap H S p k.val) h
      (fun _ x => clean (sub x)) (b.sub (r.mem (Nat.le_of_lt k.isLt))) (b.sub (r.mem k.isLt))
      (r.step k.isLt) (refl _) (fun _ x => x.1.2) (fun _ x => x.2.1)
    unfold cost at low
    omega
  have swap : total (full : Set (Fin d)) (fun k => total H (fee k)) =
      total H (fun Z => card (entries F H S p d Z)) := by
    rw [swap_counts]
    have eq (Z : Set α) : total (full : Set (Fin d)) (fun k => fee k Z) =
        card (entries F H S p d Z) := total_sub (sub_full (entries F H S p d Z))
    exact congrArg (total H) (funext eq)
  have le := total_mono (A := (full : Set (Fin d))) (fun k _ => pay k)
  have swap' : total (full : Set (Fin d)) (fun k => total H (save k)) =
      total H (rebate F H S p d) := swap_counts _ _ save
  have add : total (full : Set (Fin d)) (fun k => total H (more k)) =
      total H (extraRebate F H S p d) := swap_counts _ _ more
  rw [total_add, add, total_add, swap', total_add, total_mul, swap, total_const, card_fin] at le
  exact le

/-- Stop just before the first occurrence, or at the last vertex. -/
private theorem Route.stop (b : Block F H) (varies : S ⊑ Varies H)
    (hi : ∀ D, H D → card D ≤ card Y) (si : S i) (xi : ¬ X i)
    (unpaid : ¬ paid H S p d i) :
    ∃ t, Avoider F i (p t) ∧ ∀ l, l ≤ t → ¬ p l i := by
  have extend (t : Nat) (hd : t ≤ d) (pre : ∀ l, l ≤ t → ¬ p l i) :
      Avoider F i (p t) ∨ (t < d ∧ ¬ p (t+1) i) := by
    obtain ⟨Q, q, le⟩ := avoider_above (b.sub (r.mem hd)) (pre t (Nat.le_refl _))
    rcases le.eq_or with e | lt
    · exact .inl (e.symm ▸ q)
    have hq := b.avoider (varies si) q
    have sd : t < d := by
      by_contra no
      have td : t = d := by omega
      rw [td, r.last] at lt
      exact Nat.not_le_of_lt (card_lt lt) (hi Q hq)
    exact .inr ⟨sd, fun e =>
      unpaid ⟨⟨t, sd⟩, ⟨si, e⟩, pre t (Nat.le_refl _), Q, hq, lt, q.lacks⟩⟩
  by_contra no
  have pre (k : Nat) (kd : k ≤ d) : ∀ l, l ≤ k → ¬ p l i := by
    induction k with
    | zero =>
      intro l h
      rw [show l = 0 by omega, r.start]
      exact xi
    | succ k ih =>
      have aux := ih (by omega)
      have nxt := (extend k (by omega) aux).resolve_left fun q => no ⟨k, q, aux⟩
      intro l h
      by_cases le : l ≤ k
      · exact aux l le
      · exact (show k+1 = l by omega) ▸ nxt.2
  have last := pre d (Nat.le_refl _)
  have nxt := (extend d (Nat.le_refl _) last).resolve_left fun q => no ⟨d, q, last⟩
  exact Nat.lt_irrefl _ nxt.1

private theorem Route.leftovers (h : Saturated F) (b : Block F H)
    (varies : S ⊑ Varies H) (hi : ∀ D, H D → card D ≤ card Y) :
    card ((S ∖ₛ X) ∖ₛ paid H S p d) ≤ card H := by
  refine card_le_rel (fun i Z => ∃ t, Partner F i Z (p t) ∧
    ∀ l, l ≤ t → ¬ p l i) ?_ ?_
  · rintro i ⟨⟨si, xi⟩, un⟩
    obtain ⟨t, qt, pre⟩ := r.stop b varies hi si xi un
    obtain ⟨Z, part⟩ := qt.partner h
    exact ⟨Z, mem_elems.mpr (b.carrier (varies si) part.c), t, part, pre⟩
  · rintro i _ j _ Z ⟨t, pt, ht⟩ ⟨l, pl, hl⟩
    rcases Nat.le_total t l with tl | lt
    · exact (pt.only pl.c.has (hl t tl)).symm
    · exact pl.only pt.c.has (ht l lt)

private theorem Route.remaining (h : Saturated F) (b : Block F H) (clean : Clean F S)
    (varies : S ⊑ Varies H) (free : away F H S p d) (miss : S ⊑ Xᶜ)
    (hi : ∀ D, H D → card D ≤ card Y) :
    card S + 2 * card (H ∩ₛ incident F) + card (H ∩ₛ charged F H p d 0) +
      card (H ∩ₛ charged F H p d 1) ≤ 22 * card H := by
  have internal : card (paid H S p d) ≤
      total (full : Set (Fin d)) (fun k => card (gap H S p k.val)) := by
    apply total_cover
    rintro i ⟨j, e⟩
    exact ⟨j, trivial, e⟩
  have s1 : S ⊑ S ∖ₛ X := fun _ si => ⟨si, miss si⟩
  have s2 := card_split (S ∖ₛ X) (paid H S p d)
  have s3 := card_mono (meet_right (S ∖ₛ X) (paid H S p d))
  have first := card_mono s1
  have last := r.leftovers h b varies hi
  have gaps := r.gap_cost h b clean varies
  have path := r.visits
  have tot := total_mono (A := H) (fun _ z => r.expense_bound h b varies free miss z)
  rw [total_add, total_mul, total_tick, total_add, total_add, total_const] at tot
  unfold expense at tot
  rw [total_add, total_tick, total_add, total_tick, total_add, total_add, total_mul, total_mul, total_const] at tot
  omega

theorem Route.bound (h : Saturated F) (b : Block F H) (clean : Clean F S)
    (varies : S ⊑ Varies H) (lo : ∀ D, H D → card X ≤ card D)
    (hi : ∀ D, H D → card D ≤ card Y) : card S + 2 * card (H ∩ₛ incident F) ≤ 22 * card H := by
  let A := onChain F H p d 0
  let B := onChain F H p d 1
  let R := S ∖ₛ (A ∪ₛ B)
  have free : away F H R p d := by
    rintro i C a ⟨_, n⟩ c ⟨hc, t, td, ta, v⟩
    apply n
    by_cases eq : a = 0
    · exact .inl ⟨C, c, hc, t, td, by omega, v⟩
    · exact .inr ⟨C, c, hc, t, td, by omega, v⟩
  have cover : S ∩ₛ (A ∪ₛ B) ⊑ S ∩ₛ A ∪ₛ S ∩ₛ B :=
    fun _ g => g.2.imp (fun a => ⟨g.1, a⟩) (fun a => ⟨g.1, a⟩)
  have e := card_split S (A ∪ₛ B)
  have c := card_cover cover
  have steps : R ⊑ Varies H := (diff_left _ _).trans varies
  have rem := r.remaining h b (fun _ g => clean g.1) steps free
    (r.start_misses b steps lo free) hi
  have even : card (S ∩ₛ A) ≤ card (H ∩ₛ charged F H p d 0) := r.segment_bound h b varies 0 clean
  have odd : card (S ∩ₛ B) ≤ card (H ∩ₛ charged F H p d 1) := r.segment_bound h b varies 1 clean
  unfold R at rem
  omega

end
end Saturation

/-! ## Counting -/

/-! Splitting at ordered cuts and counting the nonedge coordinates.
Edge coordinates are counted by linear independence. -/
namespace Saturation
open Classical
noncomputable section

variable {α : Type} [Listing α] {F H : Family α} {S : Set α} {i : α} {X : Set α}

theorem Block.upper_varies (b : Block F H) (h : Saturated F) (clean : Clean F S)
    (v : S ⊑ Varies H) (X : Set α) :
    (S ∖ₛ Varies (reachable H X)) ⊑ Varies (H ∖ₛ reachable H X) := by
  rintro i ⟨si, notLeft⟩
  obtain ⟨C, c⟩ := h.carrier i
  obtain ⟨Q, p⟩ := c.partner h
  have hc := b.carrier (v si) c
  have hq := b.avoider (v si) p.q
  have inc := p.inc (clean si)
  have no : ¬ reachable H X C := by
    intro rc
    have rq : reachable H X Q := byContradiction fun n => inc.1 (ordered_cut rc ⟨hq, n⟩)
    exact notLeft ⟨C, Q, rc, rq, c.has, p.q.lacks⟩
  exact ⟨C, Q, ⟨hc, no⟩, ⟨hq, fun rq => inc.2 (ordered_cut rq ⟨hc, no⟩)⟩, c.has, p.q.lacks⟩

/-- A shortest path gives the bound unless there is an ordered cut.
In that case, split at the cut and apply induction on the number of members. -/
theorem block_bound (h : Saturated F) (b : Block F H) (clean : Clean F S)
    (v : S ⊑ Varies H) : card S + 2 * card (H ∩ₛ incident F) ≤ 22 * card H := by
  suffices aux : ∀ n, ∀ (G : Family α) (R : Set α), card G ≤ n → Block F G →
      Clean F R → R ⊑ Varies G → card R + 2 * card (G ∩ₛ incident F) ≤ 22 * card G from
    aux (card H) H S (Nat.le_refl _) b clean v
  intro n
  induction n with
  | zero =>
    intro G R size _ _ varR
    have small := card_mono (meet_left G (incident F))
    by_cases e : 0 < card R
    · obtain ⟨i, ri⟩ := card_pos.mp e
      obtain ⟨X, _, x, _⟩ := varR ri
      have g : 0 < card G := card_pos.mpr ⟨X, x⟩
      omega
    · omega
  | succ n ih =>
    intro G R size block cl varR
    have small := card_mono (meet_left G (incident F))
    by_cases e : 0 < card R
    · obtain ⟨i, ri⟩ := card_pos.mp e
      obtain ⟨D, _, g, _⟩ := varR ri
      obtain ⟨A, a, lo⟩ := argmin G card ⟨D, g⟩
      obtain ⟨B, y, hi⟩ := argmax G card ⟨D, g⟩
      by_cases reach : reachable G A B
      · obtain ⟨d, p, path⟩ := get_route reach
        exact path.bound h block cl varR lo hi
      let L := reachable G A
      let W := G ∖ₛ L
      have lsmall : card L < card G := card_lt ⟨reach_sub G A, not_sub y reach⟩
      have wsmall : card W < card G := by
        apply card_lt
        exact ⟨diff_left _ _, fun z => (z a).2 (self_reach a)⟩
      have left := ih L (R ∩ₛ Varies L) (by omega) (block.left A)
        (fun _ s => cl s.1) (meet_right _ _)
      have right := ih W (R ∖ₛ Varies L) (by omega) (block.right A)
        (fun _ s => cl s.1) (block.upper_varies h cl varR A)
      have eq : G ∩ₛ L = L := setext fun _ => ⟨And.right, fun x => ⟨reach_sub G A x, x⟩⟩
      have sum : card L + card W = card G := by
        have k := card_partition G L
        rw [eq] at k
        exact k
      have eq' : (G ∩ₛ incident F) ∩ₛ L = L ∩ₛ incident F := by
        apply setext
        exact fun _ => ⟨fun q => ⟨q.2, q.1.2⟩, fun q => ⟨⟨reach_sub G A q.1, q.2⟩, q.1⟩⟩
      have eq'' : (G ∩ₛ incident F) ∖ₛ L = W ∩ₛ incident F :=
        setext fun _ => ⟨fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩, fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩⟩
      have pts := card_partition (G ∩ₛ incident F) L
      rw [eq', eq''] at pts
      have total := card_split R (Varies L)
      omega
    · omega

def nonzeroRows (F : Family α) : Family α := fun X => F X ∧ X ≠ empty
def interior (F : Family α) : Family α := fun X => F X ∧ X ≠ empty ∧ X ≠ full

theorem edge_zero {w : Vector α} (z : ∀ D, F D → mass w D = 0) (e : Edge F i) :
    w i = 0 := by
  obtain ⟨C, Q, c, q, qc, diff⟩ := e
  have m : mass w (C ∖ₛ Q) = 0 := by rw [mass_diff w qc, z C c, z Q q]; rfl
  have one : mass w (C ∖ₛ Q) = w i :=
    mass_single ⟨diff.has, diff.lacks⟩ (fun _ g ne => (ne (diff.only g.1 g.2)).elim)
  exact one.symm.trans m

private theorem interior_count (h : Saturated F) (ne : ∃ _ : α, True) :
    card (interior F) + 2 ≤ card F := by
  obtain ⟨i, _⟩ := ne
  have ef : (empty : Set α) ≠ full := fun e => show (empty : Set α) i from
    e.symm ▸ (show (full : Set α) i from trivial)
  have nod : (empty :: full :: elems (interior F)).Nodup :=
    List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim ef
      (fun g => (mem_elems.mp g).2.1 rfl), List.nodup_cons.mpr
        ⟨fun g => (mem_elems.mp g).2.2 rfl, nodup_elems _⟩⟩
  apply length_le (k := elems F) nod
  intro X hx
  rcases List.mem_cons.mp hx with rfl | g
  · exact mem_elems.mpr h.empty
  rcases List.mem_cons.mp g with rfl | k
  · exact mem_elems.mpr h.full
  · exact mem_elems.mpr (mem_elems.mp k).1


omit [Listing α] in
private theorem edge_restrict (e : Edge F i) : Edge (F ∩ₛ incident F) i := by
  obtain ⟨C, Q, c, q, qc, d⟩ := e
  have lo : lowerEnd F Q := ⟨C, i, c, q, qc, d⟩
  have hi : lowerEnd Fᵈ Cᶜ := ⟨Qᶜ, i, toDual q, toDual c, qc.flip, d.flip⟩
  exact ⟨C, Q, ⟨c, .inr hi⟩, ⟨q, .inl lo⟩, qc, d⟩

theorem edge_count (F : Family α) :
    card (Edge F) ≤ card (interior F ∩ₛ incident F) + 1 := by
  let R := F ∩ₛ incident F
  have sub : nonzeroRows R ⊑ add (interior F ∩ₛ incident F) full := by
    rintro X ⟨⟨x, a⟩, ne⟩
    exact (em (X = full)).symm.imp (fun n => ⟨⟨x, ne, n⟩, a⟩) id
  have count := Nat.le_trans (card_mono sub) (card_add _ _)
  by_contra no
  obtain ⟨w, sub', bound, rows⟩ := solve_rows (Edge F) (elems (nonzeroRows R))
  have z : ∀ D, R D → mass w D = 0 := by
    intro D d
    by_cases e : D = empty
    · subst D
      exact mass_vanish fun _ hi => False.elim hi
    · exact rows D (mem_elems.mpr ⟨d, e⟩)
  change card (Edge F) ≤ card (supp w) + card (nonzeroRows R) at bound
  have pos : 0 < card (supp w) := by omega
  obtain ⟨i, wi⟩ := card_pos.mp pos
  exact wi (edge_zero z (edge_restrict (sub' wi)))

omit [Listing α] in
private theorem incomparable_interior {Y : Set α} (x : F X) (inc : X ⋈ Y) :
    interior F X := by
  refine ⟨x, ?_, ?_⟩
  · intro g
    exact inc.1 (g.symm ▸ empty_sub _)
  · intro g
    exact inc.2 (g.symm ▸ sub_full _)

theorem global_bound (h : Saturated F) (ne : ∃ _ : α, True) :
    card (full : Set α) + 43 + card (interior F ∩ₛ incident F) ≤ 22 * card F ∧
    card (full : Set α) + 42 + card (Edge F) ≤ 22 * card F := by
  have b : Block F (interior F) := by
    refine ⟨fun _ x => x.1, ?_⟩
    intro Z X Y z _ _ xz zy
    exact ⟨z, fun e => zy (e.symm ▸ empty_sub _), fun e => xz (e.symm ▸ sub_full _)⟩
  have v : (Edge F)ᶜ ⊑ Varies (interior F) := by
    intro i ni
    obtain ⟨C, c⟩ := h.carrier i
    obtain ⟨Q, p⟩ := c.partner h
    have inc := p.inc ni
    exact ⟨C, Q, incomparable_interior c.mem inc, incomparable_interior p.q.mem inc.symm,
      c.has, p.q.lacks⟩
  have c := block_bound (S := (Edge F)ᶜ) h b (fun _ n => n) v
  have e := edge_count F
  have a := interior_count h ne
  have cov : (full : Set α) ⊑ Edge F ∪ₛ (Edge F)ᶜ := fun i _ => em (Edge F i)
  have tot := card_cover cov
  omega

end
end Saturation

/-! ## Main -/

/-!
# Induced saturation of a diamond and one isolated point

The ground set is Fin n. Its subsets, and families of these subsets, are
membership predicates. The five-point predicate Induced from the Poset section
lists every unordered pair of the five points. InducedSaturated and satStar
below use this full predicate, without reference to the lemmas in the proof.

The final theorem is in integer form, equivalent for positive n to
satStar n ≥ 2 + (n - 1) / 22, with the quotient taken in the rationals.
-/

namespace Saturation
open Classical
noncomputable section

def InducedSaturated {α : Type} (F : Family α) : Prop :=
  (¬ Induced F) ∧ ∀ X, ¬ F X → Induced (add F X)

theorem induced_iff_saturated {α : Type} {F : Family α} :
    InducedSaturated F ↔ Saturated F := by
  constructor
  · rintro ⟨h, g⟩
    exact ⟨fun p => h (hasP_iff.mp p), fun X nx => hasP_iff.mpr (g X nx)⟩
  · intro h
    exact ⟨fun p => h.free (hasP_iff.mpr p), fun _ nx => hasP_iff.mp (h.sat nx)⟩

theorem exists_saturated (n : Nat) : ∃ F : Family (Fin n), InducedSaturated F := by
  have base : ¬ Induced (empty : Family (Fin n)) := by
    rintro ⟨_, _, _, _, _, a, _⟩
    exact a
  obtain ⟨F, free, best⟩ := argmax (fun F : Family (Fin n) => ¬ Induced F) card
    ⟨empty, base⟩
  refine ⟨F, free, ?_⟩
  intro X nx
  by_contra g
  have strict : F ⊏ add F X :=
    ⟨fun _ x => .inl x, fun p => nx (p (show add F X X from .inr rfl))⟩
  exact Nat.not_le_of_lt (card_lt strict) (best _ g)

private theorem min_sat (n : Nat) :
    ∃ F : Family (Fin n), InducedSaturated F ∧
      ∀ G : Family (Fin n), InducedSaturated G → card F ≤ card G :=
  argmin InducedSaturated card (exists_saturated n)

/-- The minimum size of an induced-saturated family for this five-point poset. -/
def satStar (n : Nat) : Nat := card (choose (min_sat n))

theorem satStar_is_minimum (n : Nat) :
    (∃ F : Family (Fin n), InducedSaturated F ∧ card F = satStar n) ∧
    (∀ G : Family (Fin n), InducedSaturated G → satStar n ≤ card G) :=
  ⟨⟨_, (choose_spec (min_sat n)).1, rfl⟩, (choose_spec (min_sat n)).2⟩

/-- The estimate retains a term for the number of edge coordinates. -/
theorem family_edge_bound {n : Nat} (hn : 1 ≤ n) {F : Family (Fin n)}
    (h : InducedSaturated F) : n + 42 + card (Edge F) ≤ 22 * card F := by
  have nonempty : ∃ _ : Fin n, True := ⟨⟨0, hn⟩, trivial⟩
  simpa only [card_fin] using (global_bound (induced_iff_saturated.mp h) nonempty).2

/-- Every induced-saturated family obeys the bound. -/
theorem family_lower_bound {n : Nat} (hn : 1 ≤ n) {F : Family (Fin n)}
    (h : InducedSaturated F) : n + 43 ≤ 22 * card F := by
  have nonempty : ∃ _ : Fin n, True := ⟨⟨0, hn⟩, trivial⟩
  have bound := (global_bound (induced_iff_saturated.mp h) nonempty).1
  rw [card_fin] at bound
  omega

/-- Main theorem. -/
theorem diamond_isolated_lower_bound (n : Nat) (hn : 1 ≤ n) :
    n + 43 ≤ 22 * satStar n :=
  family_lower_bound hn (choose_spec (min_sat n)).1

end
end Saturation

#print axioms Saturation.satStar_is_minimum
#print axioms Saturation.family_edge_bound
#print axioms Saturation.family_lower_bound
#print axioms Saturation.diamond_isolated_lower_bound
