import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.Gauge.LieGaugeTransform

/-!
# Maurer–Cartan forms and generating fields of an action

The calculus of the Maurer–Cartan forms and of generating vector fields that the moment map
condition uses.

## Main results

* `LieGroup.mfderiv_orbitMap_apply`: the derivative of an orbit map is a generating field.
* `LieGroup.mfderiv_smul_generatingVectorField`: the equivariance of generating fields.
* `LieGroup.leftMaurerCartan_mfderiv_generatingVectorField`: an equivariant map to the group
  carries `ξ_M` to a vector with `θ = Ad (Φ x)⁻¹ ξ - ξ`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]

/-- The adjoint action of a product. -/
theorem adjointRep_mul (g h : G) (X : GroupLieAlgebra I G) :
    adjointRep I (g * h) X = adjointRep I g (adjointRep I h X) :=
  DFunLike.congr_fun (map_mul (adjointRepresentation I G) g h) X

/-- The adjoint action of the identity. -/
@[simp] theorem adjointRep_one (X : GroupLieAlgebra I G) : adjointRep I (1 : G) X = X :=
  DFunLike.congr_fun (map_one (adjointRepresentation I G)) X

/-- The adjoint action of `g⁻¹` inverts that of `g`. -/
@[simp] theorem adjointRep_inv_apply (g : G) (X : GroupLieAlgebra I G) :
    adjointRep I g⁻¹ (adjointRep I g X) = X := by
  rw [← adjointRep_mul, inv_mul_cancel, adjointRep_one]

/-- The adjoint action of `g` inverts that of `g⁻¹`. -/
@[simp] theorem adjointRep_apply_inv (g : G) (X : GroupLieAlgebra I G) :
    adjointRep I g (adjointRep I g⁻¹ X) = X := by
  rw [← adjointRep_mul, mul_inv_cancel, adjointRep_one]

/-- The adjoint action of a group element, as a linear automorphism of the model space. -/
def adjointEquiv (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (g : G) : E ≃ₗ[ℝ] E where
  toLinearMap := (adjointRep I g : E →L[ℝ] E).toLinearMap
  invFun X := adjointRep I g⁻¹ X
  left_inv X := adjointRep_inv_apply g X
  right_inv X := adjointRep_apply_inv g X

/-- The adjoint automorphism is the adjoint action. -/
@[simp] theorem adjointEquiv_apply (g : G) (X : E) : adjointEquiv I g X = adjointRep I g X := rfl

/-- The inverse adjoint automorphism is the adjoint action of the inverse. -/
@[simp] theorem adjointEquiv_symm_apply (g : G) (X : E) :
    (adjointEquiv I g).symm X = adjointRep I g⁻¹ X := rfl

/-- The derivative of a product of two maps at a point where both take the value `1`. -/
theorem mfderiv_mul_of_eq_one {f g : M → G} {x : M} (hf : MDifferentiableAt J I f x)
    (hg : MDifferentiableAt J I g x) (hf1 : f x = 1) (hg1 : g x = 1) (v : TangentSpace J x) :
    @id E (mfderiv J I (fun y => f y * g y) x v) =
      @id E (mfderiv J I f x v) + @id E (mfderiv J I g x v) := by
  have hμ : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (1, 1) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun p : G × G => p.1 * p.2)
    (f := fun y => (f y, g y)) x hμ (hf.prodMk hg) (by rw [hf1, hg1]) v
  have he : ((fun p : G × G => p.1 * p.2) ∘ fun y => (f y, g y)) = fun y => f y * g y := rfl
  rw [he] at h
  refine (h.trans (mfderiv_prod_eq_add_apply hμ)).trans ?_
  have e1 : (fun z : G => z * (1 : G)) = id := funext mul_one
  have e2 : (fun z : G => (1 : G) * z) = id := funext one_mul
  have d1 : ∀ u : E, @id E (mfderiv I I (fun z : G => z * 1) 1 u) = u := fun u => by
    rw [e1, mfderiv_id]; rfl
  have d2 : ∀ u : E, @id E (mfderiv I I (fun z : G => 1 * z) 1 u) = u := fun u => by
    rw [e2, mfderiv_id]; rfl
  rw [(hf.hasMFDerivAt.prodMk hg.hasMFDerivAt).mfderiv]
  exact congrArg₂ (fun a b : E => a + b) (d1 _) (d2 _)

/-- The derivative of the inversion at the identity is minus the identity. -/
theorem mfderiv_inv_one (v : GroupLieAlgebra I G) :
    @id E (mfderiv I I (fun g : G => g⁻¹) 1 v) = -@id E v := by
  have h := mfderiv_mul_of_eq_one (J := I) (f := id) (g := fun g : G => g⁻¹)
    mdifferentiableAt_id ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)) rfl inv_one v
  have he : (fun y : G => id y * y⁻¹) = fun _ => 1 := funext mul_inv_cancel
  rw [he, mfderiv_const, mfderiv_id] at h
  exact eq_neg_of_add_eq_zero_right (h.symm.trans rfl)

/-- The left Maurer–Cartan form along a differentiable map to the group. -/
theorem leftMaurerCartan_mfderiv {f : M → G} {x : M} (hf : MDifferentiableAt J I f x)
    (v : TangentSpace J x) :
    leftMaurerCartan I (f x) ![mfderiv J I f x v] =
      (mfderiv J I (fun y => (f x)⁻¹ * f y) x v : E) :=
  (mfderiv_comp_apply (I'' := I) x (mdifferentiableAt_const_mul (f x)⁻¹ (f x)) hf v).symm

/-- The right Maurer–Cartan form is the adjoint action of the left one. -/
theorem rightMaurerCartan_eq_adjointRep (g : G) (v : TangentSpace I g) :
    rightMaurerCartan I g ![v] = (adjointRep I g (leftMaurerCartan I g ![v]) : E) := by
  have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun A : G => g * A * g⁻¹)
    (f := fun h : G => g⁻¹ * h) g (mdifferentiableAt_conj I g 1) (mdifferentiableAt_const_mul g⁻¹ g)
    (inv_mul_cancel g) v
  have he : ((fun A : G => g * A * g⁻¹) ∘ fun h : G => g⁻¹ * h) = fun h : G => h * g⁻¹ :=
    funext fun h => by simp [← mul_assoc]
  rw [he] at h
  exact h

variable [MulAction G M] [ContMDiffSMul I J ∞ G M]

omit [LieGroup I ∞ G] in
/-- An orbit map is differentiable. -/
theorem mdifferentiableAt_orbitMap (x : M) (g : G) :
    MDifferentiableAt I J (fun k : G => k • x) g :=
  (contMDiff_id.smul (I := I) contMDiff_const).mdifferentiableAt (n := ∞) (by simp)

omit [LieGroup I ∞ G] [ContMDiffSMul I J ∞ G M] in
/-- The action of a group element is differentiable. -/
theorem mdifferentiableAt_const_smul (I : ModelWithCorners ℝ E H) [ContMDiffSMul I J ∞ G M]
    (g : G) (x : M) : MDifferentiableAt J J (fun y : M => g • y) x :=
  (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := ∞) g).mdifferentiableAt (by simp)

/-- The derivative of an orbit map is the generating field of the right Maurer–Cartan form. -/
theorem mfderiv_orbitMap_apply (x : M) (g : G) (w : TangentSpace I g) :
    @id F (mfderiv I J (fun k : G => k • x) g w) =
      generatingVectorField I J (G := G) (rightMaurerCartan I g ![w]) (g • x) := by
  have h := mfderiv_comp_apply_of_eq (I'' := J) (g := fun k : G => k • (g • x))
    (f := fun k : G => k * g⁻¹) g (mdifferentiableAt_orbitMap (g • x) 1)
    (mdifferentiableAt_mul_const g⁻¹ g) (mul_inv_cancel g) w
  have he : ((fun k : G => k • (g • x)) ∘ fun k : G => k * g⁻¹) = fun k : G => k • x :=
    funext fun k => by simp [smul_smul]
  rw [he] at h
  exact h

/-- The action carries the generating field of `ξ` to that of `Ad g ξ`. -/
theorem mfderiv_smul_generatingVectorField (g : G) (ξ : GroupLieAlgebra I G) (x : M) :
    @id F (mfderiv J J (fun y : M => g • y) x (generatingVectorField I J ξ x)) =
      generatingVectorField I J (adjointRep I g ξ) (g • x) := by
  have h₁ := mfderiv_comp_apply_of_eq (I'' := J) (g := fun y : M => g • y)
    (f := fun k : G => k • x) 1 (mdifferentiableAt_const_smul I g x)
    (mdifferentiableAt_orbitMap x 1) (one_smul G x) ξ
  have h₂ := mfderiv_comp_apply_of_eq (I'' := J) (g := fun k : G => k • (g • x))
    (f := fun A : G => g * A * g⁻¹) 1 (mdifferentiableAt_orbitMap (g • x) 1)
    (mdifferentiableAt_conj I g 1) (by simp) ξ
  have he : ((fun y : M => g • y) ∘ fun k : G => k • x) =
      (fun k : G => k • (g • x)) ∘ fun A : G => g * A * g⁻¹ :=
    funext fun k => by simp [smul_smul, mul_assoc]
  rw [he] at h₁
  exact h₁.symm.trans h₂

/-- A map to the group that is equivariant for conjugation carries the generating field of `ξ` to
a vector whose left Maurer–Cartan form is `Ad (Φ x)⁻¹ ξ - ξ`. -/
theorem leftMaurerCartan_mfderiv_generatingVectorField {Φ : M → G} {x : M}
    (hΦ : MDifferentiableAt J I Φ x) (heq : ∀ g : G, Φ (g • x) = g * Φ x * g⁻¹)
    (ξ : GroupLieAlgebra I G) :
    leftMaurerCartan I (Φ x) ![mfderiv J I Φ x (generatingVectorField I J ξ x)] =
      @id E (adjointRep I (Φ x)⁻¹ ξ) - @id E ξ := by
  rw [leftMaurerCartan_mfderiv hΦ]
  have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun y => (Φ x)⁻¹ * Φ y)
    (f := fun k : G => k • x) 1 ((mdifferentiableAt_const_mul _ _).comp x hΦ)
    (mdifferentiableAt_orbitMap x 1) (one_smul G x) ξ
  refine h.symm.trans ?_
  have he : ((fun y => (Φ x)⁻¹ * Φ y) ∘ fun k : G => k • x) =
      fun k : G => ((Φ x)⁻¹ * k * (Φ x)⁻¹⁻¹) * k⁻¹ :=
    funext fun k => by simp [heq, mul_assoc]
  rw [he]
  refine (mfderiv_mul_of_eq_one (f := fun k : G => (Φ x)⁻¹ * k * (Φ x)⁻¹⁻¹)
    (g := fun k : G => k⁻¹) (mdifferentiableAt_conj I (Φ x)⁻¹ 1)
    ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)) (by simp) inv_one ξ).trans ?_
  rw [mfderiv_inv_one, sub_eq_add_neg]
  rfl

end LieGroup

end
