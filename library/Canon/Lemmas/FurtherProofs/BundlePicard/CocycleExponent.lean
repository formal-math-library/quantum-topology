/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.ChartCharacter
import Canon.Lemmas.FurtherProofs.BundlePicard.ChartUnits
import Canon.Lemmas.FurtherProofs.BundlePicard.DiscPole
import Canon.Lemmas.FurtherProofs.BundlePicard.Exponents
import Canon.Lemmas.FurtherProofs.BundlePicard.OnePoint

/-!
# The exponent of a cocycle of words

A cocycle of words on a curve has an exponent at each root, and the exponents at a long root
determine the cocycle.

## Main results

* `HopfAlgebra.CellDatum.WordCocycle.exists_hasExponent`: the exponent.
* `HopfAlgebra.CellDatum.WordCocycle.HasExponent.unit_eq_one`: cocycles with exponent zero.
* `HopfAlgebra.CellDatum.WordCocycle.HasExponent.unit_zpow`: **cocycles are determined by their
  exponents.**
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ}

/-- Words whose poles cancel, over the complex numbers. -/
theorem paramWord_poleWord {A : Type} [CommRing A] [Algebra ℂ A] (i : ι) (p z : A) (α β : ℂ) :
    paramWord (1 : ℂ) (D.poleWord i p z α β) =
      D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β := by
  simp [paramWord, poleWord, TensorProduct.tmul_neg]

/-- **A cocycle of words has an exponent** at each root. -/
theorem WordCocycle.exists_hasExponent (τ : D.WordCocycle C) (E : C.Disc) (i : ι) :
    ∃ n : ℤ, τ.HasExponent E i n := by
  obtain ⟨φ, hφ, h, -⟩ := τ.exists_isWordCharacter E
  obtain ⟨n, hn⟩ := hφ.exists_exponent i ()
  refine ⟨n, fun {p z} hpz α β hαβ u₁ hu => ?_⟩
  rw [← paramWord_poleWord] at hu ⊢
  rw [h _ _ hu, hn hpz]

/-- Pairs of functions with a simple pole and a simple zero for two expansions with the same
orders. -/
theorem IsDualPair.of_iff {A : Type} [CommRing A] [Algebra ℂ A] {e e' : A →ₐ[ℂ] LaurentSeries ℂ}
    (h : ∀ a n, e' a ∈ degreeGE n ↔ e a ∈ degreeGE n) {p z : A}
    (hpz : IsDualPair (fun _ : Unit => e') () p z) : IsDualPair (fun _ : Unit => e) () p z where
  pole_mem := (h p (-1)).1 hpz.pole_mem
  zero_mem := (h z 1).1 hpz.zero_mem
  coeff_mul := by
    have h0 : e' (p * z) ∈ degreeGE 0 := by
      rw [map_mul]
      exact mul_mem_degreeGE hpz.pole_mem hpz.zero_mem
    have h1 : e' (p * z - 1) ∈ degreeGE 1 := fun n hn => by
      rw [map_sub, map_one, HahnSeries.coeff_sub, HahnSeries.coeff_one]
      rcases (Int.lt_add_one_iff.1 (show n < 0 + 1 by omega)).lt_or_eq with hn | rfl
      · rw [h0 n hn, if_neg hn.ne, sub_zero]
      · rw [if_pos rfl, map_mul, sub_eq_zero]
        exact hpz.coeff_mul
    have h2 := (h _ 1).1 h1 0 zero_lt_one
    rw [map_sub, map_one, HahnSeries.coeff_sub, HahnSeries.coeff_one, if_pos rfl, sub_eq_zero,
      map_mul] at h2
    exact h2
  mem_of_ne _ h := absurd rfl h

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]

/-- **Cocycles with exponent zero at a long root are trivial.** -/
theorem WordCocycle.HasExponent.unit_eq_one
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) {E : C.Disc} {τ : D.WordCocycle C}
    (h : τ.HasExponent E i 0) {w w' : List (ι × ℂ ⊗[ℂ] C.A)} {u₀ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)}
    {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)} (hw : C.Carries u₀ u₁ (D.word w) (D.word w')) :
    τ.unit w w' u₀ u₁ = 1 := by
  obtain ⟨E', p, hp, hE'⟩ := E.exists_pole
  obtain ⟨φ, hφ, hφτ, hφ₁⟩ := τ.exists_isWordCharacter E'
  obtain ⟨z, hz⟩ := E'.exists_sub_mem (HahnSeries.single 1 1) 2
  have hpz : IsDualPair (fun _ : Unit => E.exp) () p z := .of_iff hE' {
    pole_mem := (congrArg (· ∈ degreeGE (-1)) hp).mpr (single_mem_degreeGE _ _)
    zero_mem := by
      have h1 := add_mem (degreeGE_anti one_le_two hz) (single_mem_degreeGE 1 1)
      rwa [sub_add_cancel] at h1
    coeff_mul := by
      have h1 := hz 1 one_lt_two
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      have h2 := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := E'.exp z) (a := 1) (b := -1)
      rw [one_mul, h1] at h2
      exact (congrArg (fun f => (f * E'.exp z).coeff 0) hp).trans h2
    mem_of_ne := fun _ h => absurd rfl h }
  obtain ⟨l, hl, hl'⟩ := τ.exists_monoidHom (fun v δ hv => by
    rw [hφτ v δ hv]
    refine hφ.eq_one_of_point hD hℓ hκ₀ N hi E'.exists_sub_mem hp hz (fun α β hαβ => ?_)
      (isRegularWord_of_carries E' hv)
    by_contra hne
    obtain ⟨δ, hδ⟩ := hφ₁ _ hne
    rw [← hφτ _ δ hδ] at hne
    rw [paramWord_poleWord] at hδ hne
    exact hne ((h hpz α β hαβ δ hδ).trans (zpow_zero _))) hD E'
  rw [hl hw, eq_one_of_regular hD hℓ hκ₀ N hi E' l hl']
  rfl

/-- The product of powers of two cocycles. -/
def WordCocycle.zpowMul (τ τ' : D.WordCocycle C) (m n : ℤ) : D.WordCocycle C where
  unit w w' u₀ u₁ := τ.unit w w' u₀ u₁ ^ m * τ'.unit w w' u₀ u₁ ^ n
  map_unit := fun f _ _ _ _ h => by
    rw [map_mul, map_zpow, map_zpow, τ.map_unit f h, τ'.map_unit f h]
  unit_mul_unit := fun h h' => by
    rw [← τ.unit_mul_unit h h', ← τ'.unit_mul_unit h h', mul_zpow, mul_zpow, mul_mul_mul_comm]
  unit_zero := fun h h' => by
    rw [τ.unit_zero h h', τ'.unit_zero h h', one_zpow, one_zpow, one_mul]

/-- **Cocycles are determined by their exponents** at a long root. -/
theorem WordCocycle.HasExponent.unit_zpow
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) {E : C.Disc} {τ τ' : D.WordCocycle C} {n n' : ℤ}
    (h : τ.HasExponent E i n) (h' : τ'.HasExponent E i n') {w w' : List (ι × ℂ ⊗[ℂ] C.A)}
    {u₀ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)} {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (hw : C.Carries u₀ u₁ (D.word w) (D.word w')) :
    τ.unit w w' u₀ u₁ ^ n' = τ'.unit w w' u₀ u₁ ^ n := by
  have h0 : (τ.zpowMul τ' n' (-n)).HasExponent E i 0 := fun hpz α β hαβ u₁ hu => by
    change τ.unit _ _ _ _ ^ n' * τ'.unit _ _ _ _ ^ (-n) = _
    rw [h hpz α β hαβ u₁ hu, h' hpz α β hαβ u₁ hu, ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
  have h1 := h0.unit_eq_one hD hℓ hκ₀ N hi hw
  change τ.unit _ _ _ _ ^ n' * τ'.unit _ _ _ _ ^ (-n) = 1 at h1
  rwa [zpow_neg, mul_inv_eq_one] at h1

end HopfAlgebra.CellDatum
