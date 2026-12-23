/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.ScaledWords
import Canon.Lemmas.FurtherProofs.BundlePicard.TorusFunctions

/-!
# Words with parameters

A word with parameters has no pole if its values have none.  So the values of a character at a
family of words without pole over a torus are a monomial.

## Main results

* `HopfAlgebra.CellDatum.isRegularWord_of_forall`: words whose values have no pole.
* `HopfAlgebra.CellDatum.IsWordCharacter.exists_monomial`: **characters along a torus.**
-/

noncomputable section

open TensorProduct
open AlgebraicGeometry (mem_range_toLoopGroup)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {A S : Type} [CommRing A] [Algebra ℂ A]
  {ε : S → A →ₐ[ℂ] LaurentSeries ℂ} {φ : List (ι × A) → ℂˣ}

/-- The values of pure tensors. -/
theorem evalParam_tmul {R : Type} [CommRing R] [Algebra ℂ R] (y : R →ₐ[ℂ] ℂ) (r : R) (a : A) :
    evalParam A y (r ⊗ₜ a) = y r • a := by
  simp [evalParam]

/-- Expansions at values of the parameters. -/
theorem mapCoeffAlgHom_expand {R : Type} [CommRing R] [Algebra ℂ R] (e : A →ₐ[ℂ] LaurentSeries ℂ)
    (y : R →ₐ[ℂ] ℂ) (a : R ⊗[ℂ] A) :
    mapCoeffAlgHom y (expand e R a) = e (evalParam A y a) := by
  have : @IsScalarTower ℂ ℂ (LaurentSeries ℂ) _ Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have h : (mapCoeffAlgHom y).comp (expand e R) = e.comp (evalParam A y) := by
    refine Algebra.TensorProduct.ext' fun r a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, expand_tmul, map_mul, evalParam_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
    congr 1
    · ext n
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, coeff_mapCoeffAlgHom,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> simp
    · ext n
      simp [Algebra.ofId_apply]
  exact DFunLike.congr_fun h a

/-- **Words whose values have no pole** have no pole, if the values separate the functions of the
parameters. -/
theorem isRegularWord_of_forall {R : Type} [CommRing R] [Algebra ℂ R]
    (hR : ∀ r : R, (∀ y : R →ₐ[ℂ] ℂ, y r = 0) → r = 0) {w : List (ι × R ⊗[ℂ] A)}
    (h : ∀ y : R →ₐ[ℂ] ℂ, D.IsRegularWord ε (w.map (Prod.map id (evalParam A y)))) :
    D.IsRegularWord (fun s => expand (ε s) R) w := fun s => by
  refine mem_range_toLoopGroup (Algebra.adjoin_univ ℂ H) fun a _ => exists_ofPowerSeriesAlgHom_eq
    (HahnSeries.le_orderTop_iff_forall.2 fun n hn => hR _ fun y => ?_)
  have h2 : pointsMap ℂ H (ε s) (D.word (w.map (Prod.map id (evalParam A y)))) =
      pointsMap ℂ H (mapCoeffAlgHom y) (pointsMap ℂ H (expand (ε s) R) (D.word w)) := by
    rw [map_word, map_word, map_word, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => Prod.ext rfl (mapCoeffAlgHom_expand (ε s) y p.2).symm
  obtain ⟨δ, hδ⟩ := h y s
  rw [h2] at hδ
  refine (congrArg (fun g => (Points.toAlgHom g a).coeff n) hδ).symm.trans ?_
  change (HahnSeries.ofPowerSeries ℤ ℂ _).coeff n = 0
  rw [PowerSeries.coeff_coe, if_pos (WithTop.coe_lt_coe.1 hn)]

/-- **Characters along a torus**: the values of a character at a family of words over a torus are a
monomial. -/
theorem IsWordCharacter.exists_monomial (hφ : D.IsWordCharacter ε φ) {σ : Type} [Fintype σ]
    {w : List (ι × TorusFunctions σ ⊗[ℂ] A)} {v : (σ → ℂˣ) → List (ι × A)}
    (hv : ∀ y, w.map (Prod.map id (evalParam A (TorusFunctions.evalAt y))) = v y)
    (h : ∀ y, D.IsRegularWord ε (v y)) :
    ∃ (k : ℂˣ) (m : σ → ℤ), ∀ y, φ (v y) = k * ∏ i, y i ^ m i := by
  obtain ⟨u, hu⟩ := hφ.exists_unit (isRegularWord_of_forall (D := D) (ε := ε) (w := w)
    (fun r hr => TorusFunctions.eq_zero_of_forall fun y => hr _) fun y => by
      obtain ⟨y, rfl⟩ := TorusFunctions.exists_eq_evalAt y
      exact hv y ▸ h y)
  obtain ⟨k, m, hm⟩ := TorusFunctions.exists_monomial u
  refine ⟨k, m, fun y => (Units.ext ?_).trans (hm y)⟩
  rw [← hv, hu]
  rfl

end HopfAlgebra.CellDatum
