/-
The class of a rotation in another frame.
-/
import Canon.Lemmas.Matrix.DetPosMul

/-!
# The class of a rotation in another frame

## Main results

* `HandleCalculus.Wall.rotationClass_eq_of_conj`: conjugate turns have one class.
* `HandleCalculus.Wall.rotationClass_swap`: exchanged coordinates give the inverse class.
-/

open Set Function Matrix unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- Conjugate turns have one class, the group being connected. -/
theorem rotationClass_eq_of_conj {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g ∈ DetPos (Fin n))
    (h : ∀ z : ℂ, planeRotation i j z * g = g * planeRotation a b z) :
    rotationClass i j hij = rotationClass a b hab := by
  have : PathConnectedSpace ↥(DetPos (Fin n)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨η⟩ := PathConnectedSpace.joined (⟨g, hg⟩ : ↥(DetPos (Fin n))) 1
  have hne : ∀ A : ↥(DetPos (Fin n)), IsUnit A.1.det := fun A => (ne_of_gt A.2).isUnit
  have hc : Continuous fun A : ↥(DetPos (Fin n)) => A.1⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((continuous_subtype_val.matrix_det).inv₀ fun A => ne_of_gt A.2).smul
      continuous_subtype_val.matrix_adjugate
  let inv : ↥(DetPos (Fin n)) → ↥(DetPos (Fin n)) := fun A => ⟨A.1⁻¹, by
    show 0 < (A.1⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 A.2⟩
  have hinv : Continuous inv := hc.subtype_mk _
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun x => η x.1 * rotationLoop a b hab (Circle.exp (2 * Real.pi * x.2)) * inv (η x.1)
    continuous_toFun := ((η.continuous.comp continuous_fst).mul
      ((rotationLoop a b hab).continuous.comp (by fun_prop))).mul
        (hinv.comp (η.continuous.comp continuous_fst))
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun s t ht => Subtype.ext ?_ }⟩)
  · show (η 0).1 * planeRotation a b _ * (η 0).1⁻¹ = planeRotation i j _
    rw [η.source]
    show g * planeRotation a b _ * g⁻¹ = _
    rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hne ⟨g, hg⟩), Matrix.mul_one]
  · show (η 1).1 * planeRotation a b _ * (η 1).1⁻¹ = planeRotation a b _
    rw [η.target, DetPos.coe_one, inv_one, Matrix.mul_one, Matrix.one_mul]
  · have h1 : Circle.exp (2 * Real.pi * (t : ℝ)) = 1 := by
      rcases ht with rfl | rfl
      · simp
      · simp
    show (η s).1 * planeRotation a b _ * (η s).1⁻¹ = planeRotation i j _
    rw [h1, Circle.coe_one, planeRotation_one, planeRotation_one, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (hne (η s))]

/-- The turn in the plane read backwards is the turn with the coordinates exchanged. -/
theorem rotationClass_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rotationClass j i hij.symm = (rotationClass i j hij)⁻¹ := by
  refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext ?_)))
  show planeRotation j i _ = planeRotation i j _
  have hconj : (Circle.exp (2 * Real.pi * ((σ t : I) : ℝ)) : ℂ) =
      starRingEnd ℂ (Circle.exp (2 * Real.pi * (t : ℝ))) := by
    rw [coe_symm_eq, mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul,
      Circle.exp_neg, Circle.coe_inv_eq_conj]
  rw [hconj]
  ext a b
  simp only [planeRotation_apply, Complex.conj_re, Complex.conj_im]
  by_cases ha : a = i
  · subst ha
    rw [if_neg hij, if_pos rfl, if_pos rfl]
    ring
  · by_cases hb : a = j
    · subst hb
      rw [if_pos rfl, if_neg ha, if_pos rfl]
      ring
    · rw [if_neg hb, if_neg ha, if_neg ha, if_neg hb]

end HandleCalculus.Wall
