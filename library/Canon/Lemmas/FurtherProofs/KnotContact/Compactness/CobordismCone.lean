/-
The cones at the two ends of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift

/-!
# The cones of a cobordism

The diffeomorphism of a cobordism carries the lower knot and point to the upper ones, and its
cotangent lift carries the cone over the lower ones to that over the upper ones.

## Main results

* `KnotContact.Cobordism.preimage_union`: the preimage of the upper cone is the lower cone.
-/

open Set
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

/-- The cotangent lift of a covector takes the same values at the images of vectors. -/
theorem inner_cotangentLift_fderiv (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (x : Phase)
    (v : Space) : ⟪(cotangentLift φ x).2, fderiv ℝ φ x.1 v⟫ = ⟪x.2, v⟫ := by
  change ⟪(ContinuousLinearMap.adjoint (fderiv ℝ φ x.1)).inverse x.2, _⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (isInvertible_adjoint_fderiv φ x.1).self_apply_inverse]

theorem cotangentLift_snd_eq_zero_iff (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (x : Phase) :
    (cotangentLift φ x).2 = 0 ↔ x.2 = 0 :=
  ⟨not_imp_not.1 (cotangentLift_snd_ne_zero φ), fun h => by rw [cotangentLift, h, map_zero]⟩

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}

/-- A diffeomorphism carries the cones over the conormals of knots to each other. -/
theorem preimage_cotangentLift_conormalCone (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    (h : ∀ s, φ (K₀ 0 s) = K₁ 0 s) : cotangentLift φ ⁻¹' conormalCone K₁ = conormalCone K₀ := by
  ext x
  refine and_congr (not_congr (cotangentLift_snd_eq_zero_iff φ x)) (exists_congr fun s => ?_)
  have hd : deriv (K₁ 0) s = fderiv ℝ φ (K₀ 0 s) (deriv (K₀ 0) s) := by
    rw [show K₁ 0 = φ ∘ K₀ 0 from funext fun s => (h s).symm]
    exact (((contDiff_diffeomorph φ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((K₀.contDiff 0).differentiable (by simp)) s).hasDerivAt).deriv
  have hi : K₁ 0 s = (cotangentLift φ x).1 ↔ K₀ 0 s = x.1 := by
    rw [← h]
    exact φ.injective.eq_iff
  rw [hd, hi]
  exact and_congr_right fun h => by rw [h, inner_cotangentLift_fderiv]

/-- A diffeomorphism carries the fibres over points to each other. -/
theorem preimage_cotangentLift_fibreCone (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    (h : φ p₀ = p₁) : cotangentLift φ ⁻¹' fibreCone p₁ = fibreCone p₀ := by
  ext x
  have h1 : φ x.1 = p₁ ↔ x.1 = p₀ := ⟨fun h1 => φ.injective (h1.trans h.symm), fun h1 => h1 ▸ h⟩
  exact and_congr h1 (not_congr (cotangentLift_snd_eq_zero_iff φ x))

namespace Cobordism

variable {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The lift carries the cone over the lower conormal to that over the upper one. -/
theorem preimage_conormalCone : cotangentLift C.map ⁻¹' conormalCone K₁ = conormalCone K₀ :=
  preimage_cotangentLift_conormalCone C.map C.map_knot

/-- The lift carries the fibre over the lower point to that over the upper one. -/
theorem preimage_fibreCone : cotangentLift C.map ⁻¹' fibreCone p₁ = fibreCone p₀ :=
  preimage_cotangentLift_fibreCone C.map C.map_point

/-- **The cones of a cobordism.**  The preimage of the cone at the upper end under the lift is the
cone at the lower end. -/
theorem preimage_union : cotangentLift C.map ⁻¹' (conormalCone K₁ ∪ fibreCone p₁) =
    conormalCone K₀ ∪ fibreCone p₀ := by
  rw [Set.preimage_union, C.preimage_conormalCone, C.preimage_fibreCone]

end Cobordism

end KnotContact
