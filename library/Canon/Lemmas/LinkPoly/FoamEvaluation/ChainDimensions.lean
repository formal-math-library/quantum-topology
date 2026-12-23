/-
Dimensions of the chains of a positive curl and of the positive Hopf link.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# Dimensions of chains

At `x₁ = … = x_N = 0` the chains of the integral complex of a diagram have over `ℚ` in each bidegree
the dimension that the graded rank of the chains says.  For `gl_2` these ranks are listed for a
positive curl and for the positive Hopf link.

## Main results

* `Supplements.finrank_specialPart`: the dimension of the chains of one bidegree.
* `Supplements.curl_coeff`, `Supplements.hopf_coeff`: the ranks of the two diagrams.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness LaurentPolynomial

namespace Supplements

set_option maxSynthPendingDepth 3

/-- The dimension over `ℚ` of the chains at zero of one bidegree is the coefficient of their graded
rank. -/
theorem finrank_specialPart (D : DrawnDiagram) (N : ℕ) (i j : ℤ) :
    FiniteDimensional ℚ (D.specialPart N ℤ ℚ i j) ∧
      (Module.finrank ℚ (D.specialPart N ℤ ℚ i j) : ℤ) = (D.chainRank N i).coeff j := by
  classical
  obtain ⟨n, deg, hn, hfin⟩ := D.finrank_specialPart N (fun r =>
    (D.hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N) r).hasHomogeneousBasis) i
  have := (hfin j).1
  let e : D.specialPart N ℤ ℚ i j ≃ₗ[ℚ] D.specialPart N ℚ ℚ i j :=
    (Submodule.equivMapOfInjective _ (D.specialToRat_bijective N i).1 _).trans
      (LinearEquiv.ofEq _ _ (D.map_specialToRat_specialPart N i j))
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, (hfin j).2, hn]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole]

/-- The graded rank as a sum over all resolutions. -/
theorem chainRank_eq_sum (D : DrawnDiagram) (N : ℕ) (i : ℤ) : D.chainRank N i =
    ∑ r : D.State, if D.stateDegree r = i then
      T (D.stateShift N r) * (D.resolution r).moyEvaluation N else 0 := by
  classical
  rw [chainRank, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun r => D.stateDegree r = i)
    (fun r => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ r))
    fun r => T (D.stateShift N r) * (D.resolution r).moyEvaluation N).symm

/-- The coefficients of a power of `q`. -/
theorem coeff_T (a j : ℤ) : (T a : LaurentPolynomial ℤ).coeff j = if a = j then 1 else 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The coefficients of a polynomial that is there under a condition. -/
theorem coeff_ite (p : Prop) [Decidable p] (f : LaurentPolynomial ℤ) (j : ℤ) :
    (if p then f else 0).coeff j = if p then f.coeff j else 0 := by
  split_ifs <;> rfl

/-- The chains of a positive curl for `gl_2`: `q³ + 2 q + q⁻¹` in degree `0` and `q³ + q` in degree
`-1`. -/
theorem curl_coeff (i j : ℤ) : ((curl true 1 one_pos).chainRank 2 i).coeff j =
    (if 0 = i then
      (if -1 = j then 1 else 0) + 2 * (if 1 = j then 1 else 0) + if 3 = j then 1 else 0 else 0) +
    if -1 = i then (if 1 = j then 1 else 0) + if 3 = j then 1 else 0 else 0 := by
  classical
  let D := curl true 1 one_pos
  have hc : ∀ c, D.crossingSign c = 1 := fun c => if_pos (by simp [D, IsPositive, det2])
  have hl : ∀ c, D.leftColour c = 1 ∧ D.rightColour c = 1 := fun c => by
    simp [D, leftColour, rightColour]
  have hb : ∀ c, D.baseShift 2 c = 1 := fun c => by simp [baseShift, hl]
  let e : D.State ≃ Fin 2 := (Equiv.piUnique (α := Fin 1) _).trans
    (finCongr (by simp [hl]))
  have he : ∀ u, (e.symm u 0 : ℕ) = u := fun u => rfl
  have hd : ∀ u, D.stateDegree (e.symm u) = -((u : ℕ) : ℤ) := fun u => by
    simp only [stateDegree, hc, one_mul]
    rw [Fin.sum_univ_one, he]
  have hs : ∀ u, D.stateShift 2 (e.symm u) = 1 + ((u : ℕ) : ℤ) := fun u => by
    simp only [stateShift, hc, hb, one_mul]
    rw [Fin.sum_univ_one, he]
  change (D.chainRank 2 i).coeff j = _
  rw [chainRank_eq_sum, ← e.symm.sum_comp, Fin.sum_univ_two]
  simp only [hd, hs]
  rw [ResolutionValues.curl_smoothing _ (he 0), ResolutionValues.curl_thick _ (he 1)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_ite, coeff_T]
  norm_num
  split_ifs <;> omega

/-- The chains of the positive Hopf link for `gl_2`: `q⁴ + 2 q² + 1` in degree `0`, `2 q⁴ + 2 q²` in
degree `-1` and `q⁶ + 2 q⁴ + q²` in degree `-2`. -/
theorem hopf_coeff (i j : ℤ) : ((twoCircles true 1 1 one_pos one_pos).chainRank 2 i).coeff j =
    (if 0 = i then
      (if 0 = j then 1 else 0) + 2 * (if 2 = j then 1 else 0) + if 4 = j then 1 else 0 else 0) +
    2 * (if -1 = i then (if 2 = j then 1 else 0) + if 4 = j then 1 else 0 else 0) +
    if -2 = i then
      (if 2 = j then 1 else 0) + 2 * (if 4 = j then 1 else 0) + if 6 = j then 1 else 0 else 0 := by
  classical
  let D := twoCircles true 1 1 one_pos one_pos
  let e := ResolutionValues.pairState (l := true) (ha := one_pos) (hb := one_pos)
    (show min 1 1 = 1 from rfl)
  have hv := ResolutionValues.pairState_symm (l := true) (ha := one_pos) (hb := one_pos)
    (show min 1 1 = 1 from rfl)
  have h0 : ∀ u v : Fin 2, (e.symm (u, v) 0 : ℕ) = u := fun u v => congrFun (hv u v) 0
  have h1 : ∀ u v : Fin 2, (e.symm (u, v) 1 : ℕ) = v := fun u v => congrFun (hv u v) 1
  have hc : ∀ c, D.crossingSign c = 1 := fun c =>
    if_pos ((ResolutionValues.pair_positive c).2 (Or.inr rfl))
  have hb : ∀ c, D.baseShift 2 c = 1 := fun c => by
    obtain ⟨hl, hr⟩ := ResolutionValues.pair_colours (l := true) (ha := one_pos) (hb := one_pos) c
    have hl' : D.leftColour c = 1 := hl.trans (by fin_cases c <;> rfl)
    have hr' : D.rightColour c = 1 := hr.trans (by fin_cases c <;> rfl)
    simp [baseShift, hl', hr']
  have hd : ∀ u v : Fin 2, D.stateDegree (e.symm (u, v)) = -((u : ℕ) : ℤ) - ((v : ℕ) : ℤ) := by
    intro u v
    simp only [stateDegree, hc, one_mul]
    rw [Fin.sum_univ_two, h0, h1]
    ring
  have hs : ∀ u v : Fin 2,
      D.stateShift 2 (e.symm (u, v)) = 2 + ((u : ℕ) : ℤ) + ((v : ℕ) : ℤ) := by
    intro u v
    simp only [stateShift, hc, hb, one_mul]
    rw [Fin.sum_univ_two, h0, h1]
    ring
  change (D.chainRank 2 i).coeff j = _
  rw [chainRank_eq_sum, ← e.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hd, hs]
  rw [ResolutionValues.pair_smoothing _ (hv 0 0), ResolutionValues.pair_thick_first _ (hv 1 0),
    ResolutionValues.pair_thick_second _ (hv 0 1), ResolutionValues.pair_thick_both _ (hv 1 1)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_ite, coeff_T]
  norm_num
  split_ifs <;> omega

end Supplements
