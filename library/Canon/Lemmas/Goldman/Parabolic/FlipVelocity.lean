import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Lemmas.Goldman.LieGroup.FlipGroup

/-!
# Translations in the group of the isometries of the line

Translations act trivially on the Lie algebra of `ℝ ⋊ ℤˣ` and reflections by `-1`, so the product
of coordinates is an invariant form; a family of homomorphisms by translations has the
differential of the translation as velocity.

## Main results

* `Goldman.FlipGroup.adRepresentation_apply`: the adjoint action.
* `Goldman.FlipGroup.exists_orthogonalStructure`: the invariant form.
* `Goldman.FlipGroup.holonomyVelocity_translation`: the velocity.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Goldman.FlipGroup

/-- The element of sign `ε` fixing the origin. -/
def signElement (ε : ℤˣ) : Flip := ((0 : ℝ), ε)

/-- The translation by `x`. -/
def translation (x : ℝ) : Flip := (x, (1 : ℤˣ))

/-- Translations compose by adding. -/
theorem translation_mul (x y : ℝ) : translation x * translation y = translation (x + y) :=
  Prod.ext (show x + (((1 : ℤˣ) : ℤ) : ℝ) * y = x + y by simp) (mul_one (1 : ℤˣ))

/-- The translation by `0` is the identity. -/
theorem translation_zero : translation 0 = 1 := rfl

/-- The inverse of a translation. -/
theorem translation_inv (x : ℝ) : (translation x)⁻¹ = translation (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [translation_mul, add_neg_cancel, translation_zero])

/-- Translations commute. -/
theorem translation_commute (x y : ℝ) : Commute (translation x) (translation y) := by
  rw [commute_iff_eq, translation_mul, translation_mul, add_comm]

/-- Conjugation multiplies a translation by the sign. -/
theorem conj_translation (g : Flip) (x : ℝ) :
    g * translation x * g⁻¹ = translation (((g.2 : ℤ) : ℝ) * x) := by
  refine Prod.ext ?_ (show g.2 * 1 * g.2 = 1 by rw [mul_one, Int.units_mul_self])
  show g.1 + ((g.2 : ℤ) : ℝ) * x +
      (((g.2 * 1 : ℤˣ) : ℤ) : ℝ) * -(((g.2 : ℤ) : ℝ) * g.1) = ((g.2 : ℤ) : ℝ) * x
  have h : ((g.2 : ℤ) : ℝ) * ((g.2 : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [mul_one]
  linear_combination -g.1 * h

/-- The model of the group. -/
abbrev model : ModelWithCorners ℝ (ℝ × E₀) (ModelProd ℝ E₀) := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]

/-- Translation along a smooth function is smooth. -/
theorem contMDiff_translation {f : W → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff J model ∞ fun w => translation (f w) := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  exact hf.prodMk contMDiff_const

/-- The differential of translation along a function. -/
theorem mfderiv_translation {f : W → ℝ} {w : W} (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f w)
    (v : TangentSpace J w) :
    @id (ℝ × E₀) (mfderiv J model (fun w => translation (f w)) w v) =
      (@id ℝ (mfderiv J 𝓘(ℝ, ℝ) f w v), 0) := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  have hc : MDifferentiableAt J 𝓘(ℝ, E₀) (fun _ : W => (1 : ℤˣ)) w := mdifferentiableAt_const
  refine (congrArg (fun L => @id (ℝ × E₀) (L v)) (hf.mfderiv_prod hc)).trans ?_
  exact Prod.ext rfl (Subsingleton.elim (α := E₀) _ _)

/-- **The adjoint action** is by the sign. -/
theorem adRepresentation_apply (g : Flip) (X : lieAlgebra) :
    LieGroup.adRepresentation model Flip g X = ((g.2 : ℤ) : ℝ) • X := by
  rw [eq_smul_basisVector X, map_smul, smul_comm]
  congr 1
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 := mdifferentiableAt_id
  have hscale : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ((g.2 : ℤ) : ℝ) * t) (0 : ℝ)
      (((g.2 : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (0 : ℝ)).const_smul ((g.2 : ℤ) : ℝ))).hasMFDerivAt
  have hu : @id (ℝ × E₀) (mfderiv 𝓘(ℝ, ℝ) model (fun t => translation t) 0 (1 : ℝ)) =
      ((1 : ℝ), 0) := by
    refine (mfderiv_translation hid (1 : ℝ)).trans ?_
    rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id]
    rfl
  have hm : ContMDiff model model ∞ fun a : Flip => g * a * g⁻¹ :=
    contMDiff_mul_right.comp contMDiff_mul_left
  have hcomp := mfderiv_comp_apply (I' := model) (I'' := model) (0 : ℝ)
    (g := fun a : Flip => g * a * g⁻¹) (f := fun t : ℝ => translation t)
    (hm.mdifferentiable (by simp) _)
    ((contMDiff_translation contMDiff_id).mdifferentiable (by simp) _) (1 : ℝ)
  rw [show (fun a : Flip => g * a * g⁻¹) ∘ (fun t : ℝ => translation t) =
    fun t => translation (((g.2 : ℤ) : ℝ) * t) from funext fun t => conj_translation g t] at hcomp
  refine Eq.trans ?_ ((hcomp.symm.trans ((mfderiv_translation hscale.mdifferentiableAt
    (1 : ℝ)).trans ?_)))
  · exact congrArg _ hu.symm
  · rw [hscale.mfderiv]
    exact Prod.ext rfl (Subsingleton.elim (α := E₀) _ _)

/-- **The product of coordinates is an invariant form.** -/
theorem exists_orthogonalStructure :
    ∃ m : LieGroup.OrthogonalStructure model Flip, m.form basisVector basisVector = 1 := by
  let fst : lieAlgebra →ₗ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E₀).toLinearMap
  have key : ∀ X : lieAlgebra, fst X = 0 → X = 0 := fun X h =>
    Prod.ext h (Subsingleton.elim (α := E₀) _ _)
  have hb : fst basisVector = 1 := rfl
  refine ⟨{
    form := (LinearMap.mul ℝ ℝ).compl₁₂ fst fst
    nondegenerate := ⟨fun X h => key X ?_, fun X h => key X ?_⟩
    isSymm := ⟨fun X Y => mul_comm (fst X) (fst Y)⟩
    adjoint_invariant := fun P X Y => ?_ }, ?_⟩
  · simpa [hb] using h basisVector
  · simpa [hb] using h basisVector
  · have e : ∀ X, LieGroup.adjointRep model P X = ((P.2 : ℤ) : ℝ) • X := fun X =>
      adRepresentation_apply P X
    simp only [e, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  · simp [hb]

/-- **The velocity of translations** is the differential of the translation. -/
theorem holonomyVelocity_translation {π : Type} [Group π] {hol : W → π →* Flip} {γ : π}
    {f : W → ℝ} (h : ∀ w, hol w γ = translation (f w)) (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (w : W)
    (v : TangentSpace J w) :
    holonomyVelocity model J hol w v γ = @id ℝ (mfderiv J 𝓘(ℝ, ℝ) f w v) • basisVector := by
  show mfderiv model model (fun k : Flip => k * (hol w γ)⁻¹) (hol w γ)
    (mfderiv J model (fun q => hol q γ) w v) = _
  have e : (fun q => hol q γ) = fun q => translation (f q) := funext h
  have hd : MDifferentiableAt J model (fun q => hol q γ) w :=
    e ▸ (contMDiff_translation hf).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (I' := model) (I'' := model) w
    (g := fun k : Flip => k * (hol w γ)⁻¹) (f := fun q => hol q γ)
    (contMDiff_mul_right.mdifferentiableAt (n := ∞) (by simp)) hd v
  have hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ fun q => f q - f w := hf.sub contMDiff_const
  rw [show (fun k : Flip => k * (hol w γ)⁻¹) ∘ (fun q => hol q γ) =
    fun q => translation (f q - f w) from funext fun q => by
      show hol q γ * (hol w γ)⁻¹ = _
      rw [h, h, translation_inv, translation_mul, sub_eq_add_neg]] at hcomp
  refine (hcomp.symm.trans (mfderiv_translation (hg.mdifferentiableAt (by simp)) v)).trans ?_
  have hs : mfderiv J 𝓘(ℝ, ℝ) (fun q => f q - f w) w = mfderiv J 𝓘(ℝ, ℝ) f w := by
    rw [show (fun q => f q - f w) = f - fun _ => f w from rfl,
      mfderiv_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
    exact sub_zero _
  rw [hs]
  exact Prod.ext (mul_one _).symm (Subsingleton.elim (α := E₀) _ _)

end Goldman.FlipGroup
