/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Parts
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# The halves of `C` over the field of rational functions in `s` and `v`

## Main results

* `Homfly.FramedAnnulus.notMem_halves_fractionRing`: the two orientations are separated there.
* `Homfly.FramedAnnulus.exists_algEquiv_X_eq_windingClosure`: the curves `A_m` are free generators.
* `Homfly.FramedAnnulus.eq_top_of_signedPowerSum_mem`: the power sums and their flips generate.
* `Homfly.FramedAnnulus.exists_meridian_scalar`: decorations of the meridian act on the empty link
  by scalars.
-/

open MvPolynomial Skein Homfly.Cables
open EllipticHall (qDiff qDiff_ne_zero)
open EllipticHall.Difference (Coeff)

noncomputable section

namespace Homfly.FramedAnnulus

/-- A variable is not zero in the field of rational functions. -/
theorem algebraMap_X_ne_zero (i : Fin 2) :
    algebraMap Coeff (FractionRing Coeff) (X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Coeff (FractionRing Coeff))).2 (X_ne_zero i)

/-- Over `ℚ(s, v)` the core run backwards is not in `C⁺`, and the core is not in `C⁻`. -/
theorem notMem_halves_fractionRing :
    windingClosure (Units.mk0 _ (algebraMap_X_ne_zero 1)) (Units.mk0 _ (algebraMap_X_ne_zero 0))
        (-1) ∉ positiveSubalgebra (Units.mk0 _ (algebraMap_X_ne_zero 1))
          (Units.mk0 _ (algebraMap_X_ne_zero 0)) ∧
      windingClosure (Units.mk0 _ (algebraMap_X_ne_zero 1)) (Units.mk0 _ (algebraMap_X_ne_zero 0))
        1 ∉ negativeSubalgebra (Units.mk0 _ (algebraMap_X_ne_zero 1))
          (Units.mk0 _ (algebraMap_X_ne_zero 0)) := by
  have : CharZero (FractionRing Coeff) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective Coeff (FractionRing Coeff))
  exact ⟨windingClosure_notMem_positiveSubalgebra rfl rfl (by norm_num),
    windingClosure_notMem_negativeSubalgebra rfl rfl one_pos⟩

/-- **The curves `A_m`, `m ≠ 0`, generate `C` freely**: over `ℚ(s, v)` the skein algebra of the
solid torus is the polynomial algebra in them. -/
theorem exists_algEquiv_X_eq_windingClosure {K : Type*} [Field K] [Algebra Coeff K]
    [IsFractionRing Coeff K] {v s : Kˣ} (hs : (s : K) = algebraMap Coeff K (X 0))
    (hv : (v : K) = algebraMap Coeff K (X 1)) :
    ∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Θ (X m) = windingClosure v s m := by
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective Coeff K)
  let _ : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  let Θ : MvPolynomial {m : ℤ // m ≠ 0} K →ₐ[K] AnnulusAlgebra v s :=
    aeval fun m => windingClosure v s m
  have hΘ : ∀ m, Θ (X m) = windingClosure v s m := fun m => aeval_X _ m
  exact ⟨AlgEquiv.ofBijective Θ ⟨injective_of_apply_X_windingClosure hs hv hΘ,
    AlgHom.range_eq_top _ |>.1 (eq_top_of_windingClosure_mem fun m hm => ⟨X ⟨m, hm⟩, hΘ _⟩)⟩, hΘ⟩

variable {K : Type*} [Field K] [CharZero K] {v s : Kˣ}
  (hgen : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)

include hgen in
/-- The power sums and their flips generate `C`. -/
theorem eq_top_of_signedPowerSum_mem {S : Subalgebra K (AnnulusAlgebra v s)}
    (h : ∀ m : ℤ, m ≠ 0 → signedPowerSum v s m ∈ S) : S = ⊤ :=
  eq_top_of_windingClosure_mem fun m hm =>
    (windingClosure_mem_iff_signedPowerSum_mem (fun _ hn => qDiff_ne_zero s hgen hn) S m.natAbs).2
      (fun k hk _ => h k hk) m hm le_rfl

include hgen in
/-- **Decorations of the meridian act on the empty link by scalars.** -/
theorem exists_meridian_scalar (y : AnnulusAlgebra v s) :
    ∃ c : K, boundaryAction v s (TorusAlgebra.decorate _ _ _ meridianMatrix y) 1 = c • 1 := by
  obtain ⟨P, h0, hP⟩ := TorusAlgebra.exists_slopeFamily (v := v) hgen
  obtain ⟨ρ, hρ⟩ := Homfly.FramedSkein.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell
  let S : Subalgebra K (AnnulusAlgebra v s) :=
    { carrier := {y | ∃ c : K, ρ (TorusAlgebra.decorateAlgHom meridianMatrix y) 1 = c • 1}
      mul_mem' := fun {x y} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨d * c, by
        rw [map_mul, map_mul, Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩
      add_mem' := fun {x y} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
        rw [map_add, map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
      algebraMap_mem' := fun r => ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hS : S = ⊤ := eq_top_of_signedPowerSum_mem hgen fun m hm => by
    refine ⟨EllipticHall.Difference.vacuumEigen s v m, ?_⟩
    rw [← apply_vertical hP hgen hρ (TorusAlgebra.satisfiesBracket_slopeFamily hgen h0 hP) hm,
      TorusAlgebra.decorateAlgHom_apply, ← apply_mul_col hP hgen meridianMatrix hm]
    simp [meridianMatrix]
  obtain ⟨c, hc⟩ : y ∈ S := hS ▸ Algebra.mem_top
  refine ⟨c, ?_⟩
  rw [boundaryAction_eq_collarAction]
  exact (LinearMap.congr_fun (LinearMap.congr_fun hρ _) 1).symm.trans hc

end Homfly.FramedAnnulus
