/-
The orthogonal structure that belongs to the structure of a vector field on the cylinder over the
Hopf link.
-/
import Canon.Lemmas.InstantonFloer.FieldStructure
import Canon.Lemmas.InstantonFloer.HopfStructure
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.InstantonFloer.ProductCobordism

/-!
# The orthogonal structure on the cylinder over the Hopf link

The left-invariant field `e₁` is tangent to the Hopf link of two great circles.  On the cylinder
over the link the orthogonal structure that belongs to the structure of this field for the cone
metric of `z₁ z₂` is `SingularInstanton.hopfJ`.

## Main results

* `TangentField.isOrthogonalPart_hopfJ`.
-/

open scoped Quaternion ContDiff
open Metric Matrix
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

/-- The self-dual part of the structure of the field `e₁` for the cone metric. -/
theorem selfDualEnd_turnMatrix (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hF : hopfFn x ≠ 0) :
    selfDualEnd (productGram (coneMetric hopfFn x)) (turnMatrix ![1, 0, 0]) =
      (2 + (hopfP x + hopfR x) / hopfRoot x) • hopfJ t x := by
  have h0 := hopfRoot_pos hx
  have h2 := hopfRoot_sq hx
  have hk : 0 < hopfK x := by
    have := norm_pos_iff.2 hF
    unfold hopfK
    positivity
  have hG : productGram (coneMetric hopfFn x) = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, hopfP x / hopfK x, hopfQ x / hopfK x],
      ![0, 0, hopfQ x / hopfK x, hopfR x / hopfK x]] := by
    rw [coneMetric_hopfFn_apply x hF]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> rfl
  have hd : Real.sqrt (productGram (coneMetric hopfFn x)).det = hopfRoot x / hopfK x := by
    rw [hG, ← Real.sqrt_sq (div_pos h0 hk).le]
    congr 1
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    field_simp
    linear_combination -h2
  have hi : (productGram (coneMetric hopfFn x))⁻¹ = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, hopfK x * hopfR x / hopfRoot x ^ 2, -(hopfK x * hopfQ x / hopfRoot x ^ 2)],
      ![0, 0, -(hopfK x * hopfQ x / hopfRoot x ^ 2), hopfK x * hopfP x / hopfRoot x ^ 2]] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hG]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;>
      first
        | ring1
        | linear_combination h2
        | linear_combination -h2
  have hω : productGram (coneMetric hopfFn x) * turnMatrix ![1, 0, 0] -
      (productGram (coneMetric hopfFn x) * turnMatrix ![1, 0, 0])ᵀ = Matrix.of ![![0, -2, 0, 0],
        ![2, 0, 0, 0], ![0, 0, 0, -((hopfP x + hopfR x) / hopfK x)],
        ![0, 0, (hopfP x + hopfR x) / hopfK x, 0]] := by
    rw [hG]
    ext μ ν
    rw [Matrix.sub_apply, Matrix.transpose_apply]
    fin_cases μ <;> fin_cases ν <;> simp [turnMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [selfDualEnd, hω, hd, hi, hG]
  ext μ ν
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [hopfJ, dualMatrix] <;> field_simp <;> ring

/-- **The orthogonal structure on the cylinder over the Hopf link** that belongs to the structure of
the field `e₁`, for the cone metric. -/
theorem TangentField.isOrthogonalPart_hopfJ {M : Form} {a : AuxData greatHopf M}
    (ha : a.metric = coneMetric hopfFn) {J : TangentField greatHopf.link}
    (hJ : J.toFun = sphereField 0) :
    (J.cylinderStructure a.productCobordism.isSurface).IsOrthogonalPart a.productCobordism
      hopfJ := by
  have hF {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ greatHopf.linkCylinder) :
      hopfFn x ≠ 0 := fun h => hS ((exists_eq_greatHopf_link_iff hx).2 h)
  have hv (t : ℝ) : IsStructureOfField greatHopf.link a.metric J.toFun (hopfJ t) :=
    fun x hx hK u => by
      rw [ha, hJ]
      refine applyMatrix_hopfJ t hx (fun h0 => ?_) u
      obtain ⟨i, θ, e⟩ := (exists_eq_greatHopf_link_iff hx).2 h0
      exact hK i θ e
  have ho (t : ℝ) (x : ℍ[ℝ]) (hx : ‖x‖ = 1) (hS : (t, x) ∉ greatHopf.linkCylinder) :
      (hopfJ t x)ᵀ * a.productCobordism.metric t x * hopfJ t x = a.productCobordism.metric t x := by
    show _ * productGram (a.metric x) * _ = productGram (a.metric x)
    rw [ha]
    exact hopfJ_transpose_mul t hx (hF hx hS)
  refine ⟨⟨contDiffOn_hopfJ, fun t _ hx => hopfJ_mul_self t hx, fun t _ hx _ =>
    isPositive_hopfJ t hx, isOrbifoldLipschitz_hopfJ⟩, ho, fun t _ => hv t, fun t _ => hv t,
    fun t x hx hS => ?_⟩
  have hG := a.productCobordism.isOrbifoldMetricAlong.posDef hx hS
  have ho' := ho t x hx hS
  have e : J.unitComponents x = ![1, 0, 0] := by
    ext k
    fin_cases k <;> simp [unitComponents, hJ, sphereField, hx, frameField]
  have h1 := Real.smoothTransition.nonneg (0 - t)
  have h2 := Real.smoothTransition.nonneg (t - 1)
  have h3 : Real.smoothTransition (0 - t) + Real.smoothTransition (t - 1) ≤ 1 := by
    rcases le_total t 1 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), add_zero]
      exact Real.smoothTransition.le_one _
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0), zero_add]
      exact Real.smoothTransition.le_one _
  have hs : 0 < (hopfP x + hopfR x) / hopfRoot x := by
    have h4 : 0 < hopfK x := mul_pos four_pos (norm_pos_iff.2 (hF hx hS))
    exact div_pos (add_pos (add_pos_of_pos_of_nonneg h4 (Complex.normSq_nonneg _))
      (add_pos_of_pos_of_nonneg h4 (Complex.normSq_nonneg _))) (hopfRoot_pos hx)
  have hT := selfDualEnd_timeTo (g := a.metric x) hG (hopfJ_mul_self t hx) (isPositive_hopfJ t hx)
    ho' one_pos (v := fun k => J.toFun k x) fun k => by
      rw [hJ]
      fin_cases k <;> simp [hopfJ, sphereField, hx, frameField]
  show orthogonalPart (productGram (a.metric x)) ((1 - Real.smoothTransition (0 - t) -
    Real.smoothTransition (t - 1)) • turnMatrix (J.unitComponents x) + _ + _) = _
  rw [add_assoc, ← add_smul, sub_sub, e]
  refine orthogonalPart_eq_of_selfDualEnd (s := (1 - (Real.smoothTransition (0 - t) +
    Real.smoothTransition (t - 1))) * (2 + (hopfP x + hopfR x) / hopfRoot x) +
      (Real.smoothTransition (0 - t) + Real.smoothTransition (t - 1))) ?_ (hopfJ_mul_self t hx) ?_
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) hs.le]
  · rw [selfDualEnd_add, hT, ha, selfDualEnd_turnMatrix t hx (hF hx hS), smul_smul, inv_one,
      one_smul, ← add_smul]

end SingularInstanton
