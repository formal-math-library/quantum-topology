/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Existence
import Canon.Lemmas.FurtherProofs.AffineModules.RootVectors
import Canon.Lemmas.FurtherProofs.AffineModules.Universal
import Canon.Lemmas.FurtherProofs.AffineModules.Vacuum
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentRoots

/-!
# Vacuum modules

If the root vectors of a group are common eigenvectors of the coroots of an affine datum of its Lie
algebra, the integrable modules of weight `0` are vacuum modules of the group, and there is one of
each level.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.isVacuumModule`: **integrable modules of weight zero.**
* `HopfAlgebra.CellDatum.nonempty_vacuumModule`: **the vacuum module of a level.**
-/

noncomputable section

open LieAlgebra LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A positive power of the variable has no pole. -/
theorem LaurentSeries.single_mem_degreeGE_zero {m : ℤ} (hm : 0 ≤ m) :
    HahnSeries.single m (1 : ℂ) ∈ LaurentSeries.degreeGE 0 :=
  LaurentSeries.mem_degreeGE.2 fun k hk => HahnSeries.coeff_single_of_ne (by omega)

open LaurentSeries (single_mem_degreeGE_zero)

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : HopfAlgebra.CellDatum ℂ H ι X Y) {I : Type} [Fintype I] [DecidableEq I]
  {A : AffineDatum I (HopfAlgebra.PointDerivation ℂ H)}
  [IsSimple ℂ (HopfAlgebra.PointDerivation ℂ H)]
  [FiniteDimensional ℂ (HopfAlgebra.PointDerivation ℂ H)]
  (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)

include hA

/-- **An integrable module of weight zero is a vacuum module.** -/
theorem LieAlgebra.AffineDatum.IsIntegrable.isVacuumModule {K : ℕ} {V : Type} [AddCommGroup V]
    [Module ℂ V] {ρ : A.LevelModule (K : ℂ) V} {v : V} (h : A.IsIntegrable ρ 0 v) :
    D.IsVacuumModule ρ v where
  ne_zero := h.ne_zero
  regular_apply f x hf := h.regular_apply f hf x
  eq_top := h.gen
  exists_pow_apply_eq_zero a n u := by
    obtain ⟨c, hc, hz⟩ := hA a
    exact h.exists_pow_mono_of_root (z := fun i => c i)
      (fun h0 => hc (funext fun i => by simpa using congrFun h0 i))
      (fun i => by rw [hz, Int.cast_smul_eq_zsmul]) n u

/-- An integrable module of weight zero as a vacuum module. -/
def LieAlgebra.AffineDatum.IsIntegrable.vacuumModule
    {hκ : A.form.lieInvariant (HopfAlgebra.PointDerivation ℂ H)} {hκs : A.form.IsSymm} {K : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : A.LevelModule (K : ℂ) V} {v : V}
    (h : A.IsIntegrable ρ 0 v) : D.VacuumModule hκ hκs K where
  V := V
  ρ := ρ
  isSmooth := isSmoothModule_of_cyclic h.pos h.gen
  v₀ := v
  isVacuumModule := h.isVacuumModule D hA
  eq_bot_or_top S hS := h.eq_bot_or_top hS
  mem_span u hu := h.mem_span fun o => by
    cases o with
    | none => exact hu _ (single_mem_degreeGE_zero zero_le_one) _
    | some i => exact hu _ (single_mem_degreeGE_zero le_rfl) _
  exists_hom W _ _ π w hw hnil := h.exists_hom π
    ⟨fun c x hc => hw c (LaurentSeries.mem_degreeGE.2 fun k hk => hc k hk.le) x,
      fun i => hw _ (single_mem_degreeGE_zero le_rfl) _,
      fun i => (hw _ (single_mem_degreeGE_zero le_rfl) _).trans (zero_smul ℂ w).symm⟩ fun o => by
    cases o with
    | none =>
      obtain ⟨a, ha⟩ := D.exists_E_mem_span fun a => by
        obtain ⟨c, -, hc⟩ := hA a
        exact ⟨fun i => c i, fun i => by rw [hc, Int.cast_smul_eq_zsmul]⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨k, hk⟩ := hnil a
      refine ⟨k, ?_⟩
      rw [AffineDatum.f, ← hr, AffineDatum.mono_smul, map_smul, smul_pow, LinearMap.smul_apply]
      exact (congrArg _ hk).trans (smul_zero _)
    | some i => exact ⟨1, by rw [pow_one]; exact hw _ (single_mem_degreeGE_zero le_rfl) _⟩

/-- **The vacuum module of a level exists.** -/
theorem HopfAlgebra.CellDatum.nonempty_vacuumModule
    {κ : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ H)}
    {hκ : κ.lieInvariant (HopfAlgebra.PointDerivation ℂ H)} {hκs : κ.IsSymm} (hAκ : A.form = κ)
    (ℓ : ℕ) : Nonempty (D.VacuumModule hκ hκs ℓ) := by
  subst hAκ
  obtain ⟨V, _, _, ρ, v, hv⟩ := A.exists_isIntegrable ℓ ⟨0, by simp⟩
  have h : A.IsIntegrable ρ 0 v := by
    convert hv using 1
    funext i
    simp
  exact ⟨h.vacuumModule D hA⟩
