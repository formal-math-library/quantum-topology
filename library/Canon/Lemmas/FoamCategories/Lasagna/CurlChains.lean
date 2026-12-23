/-
Degrees without foam homology for a positive curl and two colours.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The chains of a positive curl

For two colours the chains of homological degree `0` of a positive curl have the graded rank
`q³ + 2 q + q⁻¹`, so there is no homology in the other quantum degrees.

## Main result

* `FoamCat.subsingleton_specialHomology_curl`: no homology in the bidegree `(0, j)` for `j` apart
  from `3`, `1` and `-1`.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness

namespace FoamCat

set_option maxSynthPendingDepth 3

set_option maxHeartbeats 1000000 in
/-- A positive curl has for `gl_2` no homology in homological degree `0` but in the quantum degrees
`3`, `1` and `-1` of its chains. -/
theorem subsingleton_specialHomology_curl {j : ℤ} (h3 : j ≠ 3) (h1 : j ≠ 1) (h1' : j ≠ -1) :
    Subsingleton ((curl true 1 one_pos).specialHomology 2 ℤ ℚ 0 j : Type) := by
  classical
  let D := curl true 1 one_pos
  have hpos : ∀ c, D.IsPositive c := fun c => by
    simp [D, DrawnDiagram.IsPositive, det2]
  have hbasis : ∀ r : D.State, HasHomogeneousBasis 2 (D.resolution r) := fun r =>
    (D.hasDualFamilies_resolution_of_moves 2 (isTraceInvariant_hasDualFamilies 2)
      (Brick.brickMoves_hasDualFamilies 2) r).hasHomogeneousBasis
  let s : D.State := fun _ => ⟨0, by simp⟩
  have hs0 : D.stateDegree s = 0 := by simp [stateDegree, s]
  have hrank : D.chainRank 2 0 = LaurentPolynomial.T (D.stateShift 2 s) *
      (D.resolution s).moyEvaluation 2 := by
    rw [chainRank, Finset.sum_eq_single ⟨s, hs0⟩]
    · intro r _ hne
      refine absurd (Subtype.ext (funext fun c => Fin.ext ?_)) hne
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
      have h := r.2
      simp [D, stateDegree, crossingSign, hpos, leftColour, rightColour] at h
      show (r.1 0 : ℕ) = 0
      exact congrArg Fin.val h
    · exact fun h => absurd (Finset.mem_univ _) h
  have hshift : D.stateShift 2 s = 1 := by
    simp [D, stateShift, baseShift, crossingSign, hpos, s, leftColour, rightColour]
  rw [ResolutionValues.curl_smoothing _ rfl, hshift] at hrank
  obtain ⟨n, deg, hn, hfin⟩ := D.finrank_specialPart 2 hbasis 0
  have := (hfin j).1
  have h2 : Module.finrank ℚ (D.specialPart 2 ℚ ℚ 0 j) = 0 := by
    rw [(hfin j).2]
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) (hrank.symm.trans hn)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
      ← LaurentPolynomial.T_add] at h
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_boole] at h
    norm_num [h3.symm, h1.symm, h1'.symm] at h
    omega
  have : Subsingleton (D.specialPart 2 ℚ ℚ 0 j) := Module.finrank_zero_iff.1 h2
  have : Subsingleton
      ↥(D.specialPart 2 ℚ ℚ 0 j ⊓ LinearMap.ker (D.specialDifferential 2 ℚ ℚ 0 1)) :=
    Function.Injective.subsingleton
      (f := fun a => (⟨a.1, a.2.1⟩ : D.specialPart 2 ℚ ℚ 0 j)) fun a b e =>
        Subtype.ext (congrArg (fun x : D.specialPart 2 ℚ ℚ 0 j => x.1) e)
  have : Subsingleton (D.specialHomology 2 ℚ ℚ 0 j : Type) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
      (α := ↥(D.specialPart 2 ℚ ℚ 0 j ⊓ LinearMap.ker (D.specialDifferential 2 ℚ ℚ 0 1)))
  obtain ⟨e⟩ := D.nonempty_specialHomology_rat 2 0 j
  exact e.toEquiv.subsingleton

end FoamCat
