import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion

/-!
# The left logarithmic derivative of maps to the group

The rules for `a = θ ∘ dΦ`: composition, products, inverses and conjugation.

## Main results

* `LieGroup.momentDeriv_comp`, `LieGroup.momentDeriv_mul`, `LieGroup.momentDeriv_inv`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v v' w w'

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  {F' K' : Type w'} {N : Type v'} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace N] [ChartedSpace K' N]

/-- The map `a` as the derivative of the map translated to the identity. -/
theorem momentDeriv_eq_mfderiv {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (v : TangentSpace J x) :
    momentDeriv I J Φ x v = @id E (mfderiv J I (fun y => (Φ x)⁻¹ * Φ y) x v) :=
  leftMaurerCartan_mfderiv hΦ v

omit [LieGroup I ∞ G] in
/-- The chain rule for `a`. -/
theorem momentDeriv_comp {Φ : N → G} {f : M → N} {x : M} (hΦ : MDifferentiableAt J' I Φ (f x))
    (hf : MDifferentiableAt J J' f x) (v : TangentSpace J x) :
    momentDeriv I J (Φ ∘ f) x v = momentDeriv I J' Φ (f x) (mfderiv J J' f x v) := by
  simp only [momentDeriv, mfderiv_comp x hΦ hf]
  rfl

/-- The map `a` of a product of two maps. -/
theorem momentDeriv_mul {Φ Ψ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (hΨ : MDifferentiableAt J I Ψ x) (v : TangentSpace J x) :
    momentDeriv I J (fun y => Φ y * Ψ y) x v =
      (adjointEquiv I (Ψ x)).symm (momentDeriv I J Φ x v) + momentDeriv I J Ψ x v := by
  have hm : MDifferentiableAt J I (fun y => Φ y * Ψ y) x :=
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x (hΦ.prodMk hΨ)
  have e : (fun y => (Φ x * Ψ x)⁻¹ * (Φ y * Ψ y)) =
      fun y => ((Ψ x)⁻¹ * ((Φ x)⁻¹ * Φ y) * (Ψ x)⁻¹⁻¹) * ((Ψ x)⁻¹ * Ψ y) :=
    funext fun y => by simp [mul_assoc]
  have hf : MDifferentiableAt J I (fun y => (Φ x)⁻¹ * Φ y) x :=
    (mdifferentiableAt_const_mul _ _).comp x hΦ
  rw [momentDeriv_eq_mfderiv hm, momentDeriv_eq_mfderiv hΦ, momentDeriv_eq_mfderiv hΨ, e]
  refine (mfderiv_mul_of_eq_one (f := fun y => (Ψ x)⁻¹ * ((Φ x)⁻¹ * Φ y) * (Ψ x)⁻¹⁻¹)
    (g := fun y => (Ψ x)⁻¹ * Ψ y) ((mdifferentiableAt_conj I (Ψ x)⁻¹ _).comp x hf)
    ((mdifferentiableAt_const_mul _ _).comp x hΨ) (by simp) (by simp) v).trans ?_
  refine congrArg (fun z : E => z + _) ?_
  exact mfderiv_comp_apply_of_eq (I'' := I) (g := fun A : G => (Ψ x)⁻¹ * A * (Ψ x)⁻¹⁻¹)
    (f := fun y => (Φ x)⁻¹ * Φ y) x (mdifferentiableAt_conj I _ 1) hf (inv_mul_cancel _) v

omit [LieGroup I ∞ G] in
/-- The map `a` of a constant map. -/
theorem momentDeriv_const (g : G) (x : M) (v : TangentSpace J x) :
    momentDeriv I J (fun _ : M => g) x v = 0 := by
  simp [momentDeriv, mfderiv_const]
  exact map_zero (mfderiv I I (fun h : G => g⁻¹ * h) g)

/-- The map `a` of the inverse of a map. -/
theorem momentDeriv_inv {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (v : TangentSpace J x) :
    momentDeriv I J (fun y => (Φ y)⁻¹) x v = -adjointEquiv I (Φ x) (momentDeriv I J Φ x v) := by
  have hi : MDifferentiableAt J I (fun y => (Φ y)⁻¹) x :=
    ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x hΦ
  have h := momentDeriv_mul hΦ hi v
  have e : (fun y => Φ y * (Φ y)⁻¹) = fun _ => (1 : G) := funext fun y => mul_inv_cancel _
  rw [e, momentDeriv_const] at h
  refine eq_neg_of_add_eq_zero_right ?_
  rw [h]
  exact congrArg (fun z : E => z + _) (congrArg (fun g : G => adjointRep I g _) (inv_inv _).symm)

variable [MulAction G M] [ContMDiffSMul I J ∞ G M]

end LieGroup

end
