/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopExp
import Canon.Lemmas.FurtherProofs.BasicBundle.RootConjugation

/-!
# Automorphisms over root loops

The exponential of the loop `f ⊗ e_i` on `R ⊗ V` takes the action of a loop to that of its conjugate
by the root point `x_i(f)`, up to a scalar.

## Main result

* `HopfAlgebra.CellDatum.covers_loopExp`: **the exponential covers the root point.**
-/

noncomputable section

open WithConv LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A loop has coordinates in a basis of the Lie algebra, which vanish where its values do. -/
theorem exists_loop_coord {σ : Type*} (b : Module.Basis σ ℂ (PointDerivation ℂ H))
    (x : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H) :
    ∃ f : σ →₀ LaurentSeries R, (f.sum fun j c => c ⊗ₜ b j) = x ∧
      ∀ μ : LaurentSeries R →ₗ[ℂ] ℂ, (∀ a, μ (loopForm x a) = 0) → ∀ j, μ (f j) = 0 := by
  obtain ⟨f, rfl⟩ := TensorProduct.eq_repr_basis_right b x
  refine ⟨f, rfl, fun μ hμ j => ?_⟩
  have h0 : Finsupp.linearCombination ℂ b (f.mapRange μ (map_zero μ)) = 0 :=
    PointDerivation.ext fun a => by
      rw [map_zero, LinearMap.zero_apply, ← hμ a, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (fun j => zero_smul ℂ (b j))]
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
      rfl
  simpa using DFunLike.congr_fun (linearIndependent_iff.1 b.linearIndependent _ h0) j

/-- A loop is determined by its values. -/
theorem loopForm_injective : Function.Injective (loopForm (H := H) (R := R)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨f, rfl, hf⟩ := exists_loop_coord (Module.Basis.ofVectorSpace ℂ _) x
  rw [show f = 0 from Finsupp.ext fun j => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ =>
    hf μ (fun a => by rw [hx, LinearMap.zero_apply, map_zero]) j, Finsupp.sum_zero_index]

namespace CellDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) (i : ι)

/-- A root vector is an eigenvector of its coroot. -/
theorem exists_lie_rootVector :
    ∃ h : PointDerivation ℂ H, ⁅h, D.rootVector i⁆ = (2 : ℂ) • D.rootVector i := by
  have h1 := (D.isRootHom i).lie_torusLie (ξ := D.rootVector i) (fun _ => rfl)
    ((Int.castAddHom ℂ).comp (D.P.coroot' i).toAddMonoidHom)
  refine ⟨_, h1.trans ?_⟩
  simp

/-- Root vectors are isotropic. -/
theorem form_rootVector_self {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    (hκ : κ.lieInvariant (PointDerivation ℂ H)) : κ (D.rootVector i) (D.rootVector i) = 0 := by
  obtain ⟨h, hh⟩ := D.exists_lie_rootVector i
  have h1 := hκ h (D.rootVector i) (D.rootVector i)
  rw [hh, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  linear_combination h1 / 4

/-- Root vectors are nilpotent. -/
theorem isNilpotent_ad_rootVector [Algebra.FiniteType ℂ H] :
    IsNilpotent (LieAlgebra.ad ℂ (PointDerivation ℂ H) (D.rootVector i)) := by
  obtain ⟨h, hh⟩ := D.exists_lie_rootVector i
  exact isNilpotent_of_lie_eq_smul (H := LieAlgebra.ad ℂ _ h)
    (two_ne_zero (α := ℂ)) (by
    rw [← map_smul, ← hh, LieHom.map_lie, Ring.lie_def])

/-- Brackets with a root loop are nilpotent. -/
theorem exists_pow_loopAd_eq_zero [Algebra.FiniteType ℂ H] :
    ∃ N : ℕ, ∀ f : LaurentSeries R, loopAd f (D.rootVector i) ^ N = 0 := by
  obtain ⟨N, hN⟩ := D.isNilpotent_ad_rootVector i
  exact ⟨N, fun f => by rw [loopAd, TensorProduct.map_pow, hN, TensorProduct.map_zero_right]⟩

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)

/-- The conjugate of a loop by a root point is unique. -/
theorem eq_truncExp_of_mul_x {f : LaurentSeries R} {N : ℕ}
    {x x' : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H}
    (hN : (loopAd f (D.rootVector i) ^ N) x = 0)
    (h : toConv (loopForm x') * (D.x i f).toConvForm =
      (D.x i f).toConvForm * toConv (loopForm x)) :
    x' = Module.End.truncExp (loopAd f (D.rootVector i)) N x := by
  rw [← D.toConv_loopForm_truncExp_mul i f hN le_rfl] at h
  have h1 := congrArg (· * ((D.x i f)⁻¹).toConvForm) h
  simp only [mul_assoc, ← Points.toConvForm_mul, mul_inv_cancel, Points.toConvForm_one,
    mul_one] at h1
  exact loopForm_injective (WithConv.toConv_injective h1)

/-- **The exponential of a root loop covers its root point.** -/
theorem covers_loopExp [Algebra.FiniteType ℂ H]
    (hn : ∀ (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0)
    (f : LaurentSeries R) : Covers hρ (D.x i f)
      (loopExp hρ (D.form_rootVector_self i hκ) hn f).toLinearMap := fun x x' h => by
  obtain ⟨N, hN⟩ := D.exists_pow_loopAd_eq_zero (R := R) i
  have hx : (loopAd f (D.rootVector i) ^ N) x = 0 := by rw [hN, LinearMap.zero_apply]
  refine ⟨ℓ • expResidue κ f (D.rootVector i) N x, LinearMap.ext fun w => ?_⟩
  rw [D.eq_truncExp_of_mul_x i hx h]
  exact loopExp_seriesAction hρ _ hn f hx w

end CellDatum

end HopfAlgebra
