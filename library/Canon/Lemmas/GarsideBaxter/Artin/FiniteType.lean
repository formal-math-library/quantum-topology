import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.GarsideBaxter.Artin.PosDef
import Canon.Lemmas.GarsideBaxter.Artin.Root

/-!
# Positive definite Cartan matrices give finite groups

* `GarsideBaxter.cartanForm_eq_dotProduct`, `GarsideBaxter.mulVec_titsRepresentation`: the form
  and the equivariance in matrix notation.
* `GarsideBaxter.eq_one_of_dualTitsRepresentation_nonneg`: the open chamber meets none of its
  translates.
* `GarsideBaxter.finite_group_of_posDef`: a positive definite Cartan matrix gives a finite group.
-/

open Matrix Module

namespace GarsideBaxter

variable {B : Type*} (M : CoxeterMatrix B)

/-- The geometric Cartan matrix is symmetric. -/
theorem isHermitian_geometricCartanMatrix : M.geometricCartanMatrix.IsHermitian :=
  Matrix.IsHermitian.ext fun s t => by simp [M.geometricCartanMatrix_comm]

variable [Fintype B] [DecidableEq B]

/-- The invariant form as a dot product. -/
theorem cartanForm_eq_dotProduct (u v : B → ℝ) :
    cartanForm M u v = u ⬝ᵥ M.geometricCartanMatrix *ᵥ v :=
  toBilin'_apply' _ u v

/-- The action on `V*` is the contragredient of the action on `V`. -/
theorem dualTitsRepresentation_dotProduct (w : M.Group) (f v : B → ℝ) :
    M.dualTitsRepresentation w f ⬝ᵥ v = f ⬝ᵥ M.titsRepresentation w⁻¹ v := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [M.dualTitsRepresentation_apply, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The Cartan matrix intertwines the actions on `V` and on `V*`. -/
theorem mulVec_titsRepresentation (w : M.Group) (v : B → ℝ) :
    M.geometricCartanMatrix *ᵥ M.titsRepresentation w v =
      M.dualTitsRepresentation w (M.geometricCartanMatrix *ᵥ v) := by
  have h : ∀ u : B → ℝ, M.geometricCartanMatrix *ᵥ u = M.toDualCoords u := fun u => by
    funext s
    simp only [mulVec, dotProduct, M.toDualCoords_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [M.geometricCartanMatrix_comm r s, mul_comm]
  rw [h, h, M.toDualCoords_titsRepresentation]

/-- The open chamber meets none of its translates. -/
theorem eq_one_of_dualTitsRepresentation_nonneg {g : B → ℝ} (hg : ∀ s, 0 < g s) {w : M.Group}
    (hw : 0 ≤ M.dualTitsRepresentation w g) : w = 1 := by
  have h := (M.eq_self_of_nonneg (fun s => (hg s).le) hw).2
  rwa [show CoxeterMatrix.zeroSet g = ∅ from Set.eq_empty_iff_forall_notMem.2 fun s hs =>
      (hg s).ne' hs,
    CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
    Subgroup.mem_bot] at h

/-- The translates of a chamber form are separated: two of them whose difference comes from a
vector of small square length are equal. -/
theorem eq_of_cartanForm_sub_lt (hA : M.geometricCartanMatrix.PosSemidef) {g : B → ℝ}
    (hg : ∀ s, 1 ≤ g s) {w v : M.Group} {u : B → ℝ}
    (hu : M.geometricCartanMatrix *ᵥ u =
      M.dualTitsRepresentation w g - M.dualTitsRepresentation v g)
    (h : cartanForm M u u < 1 / 2) : w = v := by
  refine (inv_mul_eq_one.1 (eq_one_of_dualTitsRepresentation_nonneg M
    (fun s => one_pos.trans_le (hg s)) (w := v⁻¹ * w) fun s => ?_)).symm
  have h1 := sq_mulVec_apply_le hA (M.titsRepresentation v⁻¹ u) s
  rw [← cartanForm_eq_dotProduct, cartanForm_titsRepresentation, M.geometricCartanMatrix_self,
    mulVec_titsRepresentation, hu, map_sub] at h1
  simp only [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply,
    Pi.sub_apply] at h1
  have h2 := hg s
  have h3 : |M.dualTitsRepresentation (v⁻¹ * w) g s - g s| < 1 :=
    (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  simp only [Pi.zero_apply]
  linarith [(abs_lt.1 h3).1]

/-- A positive definite Cartan matrix gives a finite Coxeter group. -/
theorem finite_group_of_posDef (hA : M.geometricCartanMatrix.PosDef) : Finite M.Group := by
  set v₀ := M.geometricCartanMatrix⁻¹ *ᵥ fun _ => (1 : ℝ)
  have hv₀ : M.geometricCartanMatrix *ᵥ v₀ = fun _ => 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.1 hA.isUnit), one_mulVec]
  refine finite_of_bounded_of_separated hA (fun w => M.titsRepresentation w v₀)
    (C := cartanForm M v₀ v₀) (ε := 1 / 2) (by norm_num)
    (fun w => by rw [← cartanForm_eq_dotProduct, cartanForm_titsRepresentation]) fun w v h => ?_
  rw [← cartanForm_eq_dotProduct] at h
  refine eq_of_cartanForm_sub_lt M hA.posSemidef (fun _ => le_rfl) ?_ h
  rw [mulVec_sub, mulVec_titsRepresentation, mulVec_titsRepresentation, hv₀]

end GarsideBaxter
