# Induced saturation of a diamond and an isolated point

[Read the proof (PDF)](proof.pdf) · [View the formal proof (Lean)](DiamondSaturation.lean)

Let $P$ be the inclusion order on $\{\{1\},\{1,2\},\{1,3\},\{1,2,3\},\{4\}\}$. An induced $P$-saturated family in the Boolean lattice contains no induced copy of $P$, and adding any missing set creates one.

For every $n \ge 1$, the minimum size of such a family satisfies

$$
\operatorname{sat}^{*}(n,P) \ge 2+\frac{n-1}{22}.
$$

The theorem `Saturation.diamond_isolated_lower_bound` states the equivalent integer inequality $n+43 \le 22\,\operatorname{sat}^{*}(n,P)$. The theorem `Saturation.family_edge_bound` also proves $n+42+b \le 22|\mathcal F|$, where $b$ counts the distinct coordinates by which two nested members differ by exactly one element.

## Checking the proof

The standalone file uses Lean 4.32.1 and imports only its standard library. With this toolchain installed, run

```sh
lean -DwarningAsError=true -o DiamondSaturation.olean DiamondSaturation.lean
```

For a separate kernel replay of the proof declarations, run

```sh
LEAN_PATH=. leanchecker -v DiamondSaturation
```

The four axiom reports at the end of the file list only `propext`, `Classical.choice` and `Quot.sound`.
