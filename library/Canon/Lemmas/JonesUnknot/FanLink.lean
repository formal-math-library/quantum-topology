/-
Links with the Jones polynomial of an unlink, known linking numbers and a component of known
determinant.
-/
import Canon.Lemmas.Braid.TrivialJonesFanLinking
import Canon.Lemmas.ColoredJones.TrivialJonesFan
import Canon.Lemmas.LinkPoly.JonesNegOneClosure

/-!
# The links of the words `fanWord n j`

The closed braid of the word `Braid.TrivialJones.fanWord n j` is a link with `j + 2` components and
the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)` of the unlink.  Its linking numbers
do not depend on `n`, and its component `1` has the determinant `8 (n + 1) (n + 2) + 5`.

## Main results

* `JonesUnknot.exists_link_of_fanWord`: such a link for every `n` and `j`.
-/

open scoped Manifold

open LaurentPolynomial

namespace JonesUnknot

open Braid Braid.TrivialJones

/-- **Links with the Jones polynomial of an unlink and a component of large determinant.**  For all
`n` and `j` there is a link `L` with `j + 2` components and the following properties.
* A diagram of `L` has the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)`.
* The component `0` has linking number `2` with the components `2, …, j + 1`, the components `a` and
  `a + 1` have linking number `-2` for `a ≥ 1`, and all other linking numbers are zero.
* The Jones polynomial of a diagram of the component `1` has the absolute value
  `8 (n + 1) (n + 2) + 5` at `t = -1`. -/
theorem exists_link_of_fanWord (n j : ℕ) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (j + 2),
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧
        LinkPoly.jones P o = (-T 1 - T (-1)) ^ (j + 1)) ∧
      (∀ a b : Fin (j + 2), a < b → L.linkingNumber a b =
        if a.val = 0 ∧ 2 ≤ b.val then 2 else if 1 ≤ a.val ∧ b.val = a.val + 1 then -2 else 0) ∧
      ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o (L.component 1) ∧
        ∀ x : ℂˣ, (x : ℂ) ^ 2 = -1 →
          ‖LinkPoly.jonesAt x P o‖ = (8 * (n + 1) * (n + 2) + 5 : ℕ) := by
  obtain ⟨f, L, hL, ⟨K, hK, hKL⟩, hlk⟩ := exists_isClosedBraidFrom_fanWord n j
  have hL' : IsClosedBraid (fanWord n j) L := ⟨f, hL⟩
  refine ⟨L, ⟨_, _, hL'.isDiagramOf, jones_closureDiagram_fanWord n j⟩, hlk, _, _,
    hK.isDiagramOf.of_isotopic hKL, fun x hx => ?_⟩
  rw [LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one (n := 5) _ x hx,
    natAbs_alex_innerWord]

end JonesUnknot
