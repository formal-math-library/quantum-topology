/-
The operator of the Dehn twist of the torus on the vectors of the solid torus.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreFilling
import Canon.WRT.MappingClassOperator

/-!
# The operator of the Dehn twist of the torus

The operator of the Dehn twist sends the vector of the solid torus with the band around the core
which turns `k` times to the vector of the band which turns `k + 1` times, and the operator of the
inverse to that of the band which turns `k - 1` times.  As these bands have the values `η μ^k δ` in
the 3-sphere, the operators are not scalars and not equal to each other, whatever their integers.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_apply_mk_core`.
* `FurtherTheory.TwistEigenvalue.dehnTwist_ne_smul_id`,
  `FurtherTheory.TwistEigenvalue.dehnTwist_ne_dehnTwist_symm`.
-/

open scoped Manifold ContDiff
open BordismB Set Manifold.FlatTorus WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheory.TwistEigenvalue

variable {p : ℕ} {A : ℂˣ} {n n' : ℤ}
  {T T' : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
    PointStateSpace p A (BandedPoints.empty flatTorusExtended)}

/-- The operator of a diffeomorphism of the torus on the vector of a 3-manifold from which a gluing
with the mapping cylinder gives the same 3-manifold. -/
theorem apply_mk_torusFilling {f : flatTorus.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ flatTorus.carrier}
    {hf : flatTorus.orientation.Preserves flatTorus.orientation f}
    (hT : IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) f hf n T)
    {H : BordismB (ClosedOrientedManifold.empty 2) flatTorus} {m m' : ℤ}
    {L L' : Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier} {j₁ : H.carrier → H.carrier}
    {j₂ : (BordismB.cylinder flatTorus).carrier → H.carrier}
    (hg : (⟨H, m⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended).IsGluing
      { ExtendedBordismB.mappingCylinder (S := flatTorusExtended) (S' := flatTorusExtended) f hf
        with weight := n } ⟨H, m'⟩ j₁ j₂) (h : j₁ '' (L : Set H.carrier) = L') :
    T (mk p A (torusFilling H m L)) = mk p A (torusFilling H m' L') := by
  have hs : (BandedPoints.empty flatTorusExtended).slidStrands f = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0
  exact hT.2 (torusFilling H m L) ⟨H, m'⟩ L' (torusFilling H m' L').2.2.2 j₁ j₂ hg
    (h.symm.trans ((union_empty _).symm.trans (congrArg (j₁ '' (L : Set H.carrier) ∪ ·)
      ((congrArg (j₂ '' ·) hs).trans (image_empty j₂)).symm)))

/-- **The operators of the Dehn twist and of its inverse on the solid torus with a framed core.**
The functional is the gluing with the other solid torus of the 3-sphere. -/
theorem exists_apply_mk_core :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (core : ℤ → Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier),
      ∀ (p : ℕ) (A : ℂˣ),
        (∀ (n : ℤ) (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
            PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
          IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
            preserves_dehnTwist n T → ∀ m : ℤ,
          T (mk p A (torusFilling H m ∅)) = mk p A (torusFilling H (m + n) ∅) ∧
          ∀ k, T (mk p A (torusFilling H m (core k))) =
            mk p A (torusFilling H (m + n) (core (k + 1)))) ∧
        (∀ (n : ℤ) (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
            PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
          IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist.symm
            preserves_dehnTwist.diffeomorph_symm n T → ∀ m : ℤ,
          T (mk p A (torusFilling H m ∅)) = mk p A (torusFilling H (m + n) ∅) ∧
          ∀ k, T (mk p A (torusFilling H m (core k))) =
            mk p A (torusFilling H (m + n) (core (k - 1)))) ∧
        ∃ ℓ : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
          (∀ m k : ℤ, ℓ (mk p A (torusFilling H m (core k))) =
            kappa p A ^ m * (eta p A * (((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
              (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) ∧
          ∀ m : ℤ, ℓ (mk p A (torusFilling H m ∅)) = kappa p A ^ m * eta p A := by
  obtain ⟨H, core, h, h', hℓ⟩ := exists_coreFilling
  refine ⟨H, core, fun p A => ⟨fun n T hT m => ⟨?_, fun k => ?_⟩, fun n T hT m => ⟨?_, fun k => ?_⟩,
    hℓ p A⟩⟩
  · obtain ⟨j₁, j₂, hg, -⟩ := h 0 m n
    exact apply_mk_torusFilling hT hg (image_empty j₁)
  · obtain ⟨j₁, j₂, hg, hj⟩ := h k m n
    exact apply_mk_torusFilling hT hg hj
  · obtain ⟨j₁, j₂, hg, -⟩ := h' 0 m n
    exact apply_mk_torusFilling hT hg (image_empty j₁)
  · obtain ⟨j₁, j₂, hg, hj⟩ := h' k m n
    exact apply_mk_torusFilling hT hg hj

/-- The twist factor of the colour `1` is `-A³`. -/
theorem coe_twistFactor_one (A : ℂˣ) : ((twistFactor A 1 : ℂˣ) : ℂ) = -(A : ℂ) ^ 3 := by
  simp [twistFactor]

/-- The value of a circle is not zero when `A⁴ ≠ -1`. -/
theorem neg_sq_sub_inv_sq_ne_zero (hA : (A : ℂ) ^ 4 ≠ -1) :
    -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => hA (by
  have h0 := A.ne_zero
  rw [Units.val_inv_eq_inv_val] at h
  field_simp at h
  linear_combination -h)

/-- The operator of the Dehn twist is not a scalar. -/
theorem dehnTwist_ne_smul_id
    (hT : IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
      preserves_dehnTwist n T) (hκ : kappa p A ≠ 0) (hη : eta p A ≠ 0) (hδ : (A : ℂ) ^ 4 ≠ -1)
    (hA : (A : ℂ) ^ 3 ≠ -1) (c : ℂ) : T ≠ c • LinearMap.id := by
  obtain ⟨H, core, h⟩ := exists_apply_mk_core
  obtain ⟨h, -, ℓ, hℓ, hℓ'⟩ := h p A
  rintro rfl
  obtain ⟨h0, h1⟩ := h n _ hT 0
  have h0 := congrArg ℓ h0
  have h1 := congrArg ℓ (h1 0)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hℓ, hℓ', zero_add, zpow_zero,
    one_mul, smul_eq_mul, zpow_one, Units.val_one, coe_twistFactor_one] at h0 h1
  rw [mul_right_cancel₀ hη h0] at h1
  have h2 := mul_left_cancel₀ hη (mul_left_cancel₀ (zpow_ne_zero n hκ) h1)
  refine hA ?_
  linear_combination mul_right_cancel₀ (neg_sq_sub_inv_sq_ne_zero hδ) ((one_mul _).trans h2)

/-- The operators of the Dehn twist and of its inverse are different, with any two integers. -/
theorem dehnTwist_ne_dehnTwist_symm
    (hT : IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
      preserves_dehnTwist n T)
    (hT' : IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist.symm
      preserves_dehnTwist.diffeomorph_symm n' T')
    (hκ : kappa p A ≠ 0) (hη : eta p A ≠ 0) (hδ : (A : ℂ) ^ 4 ≠ -1) (hA : (A : ℂ) ^ 6 ≠ 1) :
    T ≠ T' := by
  rintro rfl
  obtain ⟨H, core, h⟩ := exists_apply_mk_core
  obtain ⟨h, h', ℓ, hℓ, hℓ'⟩ := h p A
  have h0 := congrArg ℓ ((h n _ hT 0).1.symm.trans (h' n' _ hT' 0).1)
  have h1 := congrArg ℓ (((h n _ hT 0).2 0).symm.trans ((h' n' _ hT' 0).2 0))
  rw [hℓ', hℓ', zero_add, zero_add] at h0
  rw [hℓ, hℓ, zero_add, zero_add, zero_add, mul_right_cancel₀ hη h0] at h1
  have h2 : ((twistFactor A 1 ^ (1 : ℤ) : ℂˣ) : ℂ) = ((twistFactor A 1 ^ (0 - 1 : ℤ) : ℂˣ) : ℂ) :=
    mul_right_cancel₀ (neg_sq_sub_inv_sq_ne_zero hδ)
      (mul_left_cancel₀ hη (mul_left_cancel₀ (zpow_ne_zero n' hκ) h1))
  rw [zpow_one, zero_sub, zpow_neg, zpow_one, Units.val_inv_eq_inv_val,
    ← mul_eq_one_iff_eq_inv₀ (Units.ne_zero _), coe_twistFactor_one] at h2
  exact hA (by linear_combination h2)

end FurtherTheory.TwistEigenvalue
