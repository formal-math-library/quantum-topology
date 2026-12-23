/-
The energy operator on modules of an affine Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Casimir
import Canon.Lemmas.FurtherProofs.AffineModules.Generation

/-!
# The energy operator

On a smooth module of an affine Lie algebra, away from the critical level, the Sugawara operator
`L 0` has the commutators of `-t d/dt` with the loops.  Together with the coroots it separates the
contents of the vectors lowered from a highest weight vector, and its values at highest weight
vectors are given by the Casimir element of the finite-dimensional Lie algebra.

## Main definitions

* `LieAlgebra.AffineDatum.energy`: the operator `L 0`.

## Main results

* `LieAlgebra.AffineDatum.energy_loweredSpace`: its values on the vectors of one content.
* `LieAlgebra.AffineDatum.energy_sub`: the difference of its values at two highest weight vectors.
-/

noncomputable section

open scoped TensorProduct
open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The action of the constant loops. -/
def constantRep (ρ : D.LevelModule ℓ M) : g →ₗ⁅ℂ⁆ Module.End ℂ M where
  __ := modeMap ρ 0
  map_lie' {x y} := by
    change ρ.toLieHom (D.mono 0 ⁅x, y⁆) = ⁅ρ.toLieHom (D.mono 0 x), ρ.toLieHom (D.mono 0 y)⁆
    rw [← mono_zero_lie_mono, LieHom.map_lie]

variable [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]

/-- The operator `L 0` of Sugawara. -/
def energy (ρ : D.LevelModule ℓ M) (hρ : IsSmoothModule ρ) : Module.End ℂ M :=
  (currents ρ hρ).sugawara D.form_nondegenerate (Module.finBasis ℂ g) D.form_symm D.coxeter 0

variable {ρ : D.LevelModule ℓ M} {hρ : IsSmoothModule ρ}

/-- The energy of a monomial loop is its degree with the opposite sign. -/
theorem energy_mono (hℓ : ℓ + D.coxeter ≠ 0) (m : ℤ) (x : g) (u : M) :
    energy ρ hρ (ρ.toLieHom (D.mono m x) u) =
      ρ.toLieHom (D.mono m x) (energy ρ hρ u) - (m : ℂ) • ρ.toLieHom (D.mono m x) u := by
  have h := LinearMap.congr_fun ((currents ρ hρ).sugawara_commutator D.form_nondegenerate
    (Module.finBasis ℂ g) D.form_symm D.form_inv
    (D.sum_lie_lie_dualBasis (Module.finBasis ℂ g)) hℓ 0 m x) u
  rw [zero_add, LinearMap.sub_apply, sub_eq_iff_eq_add, LinearMap.smul_apply, neg_smul,
    neg_add_eq_sub] at h
  exact h

/-- The energy operator preserves invariant subspaces. -/
theorem energy_mem {S : Submodule ℂ M} (hS : ∀ x, ∀ u ∈ S, ρ.toLieHom x u ∈ S) {u : M}
    (hu : u ∈ S) : energy ρ hρ u ∈ S := by
  obtain ⟨N, hN, huN⟩ := (currents ρ hρ).exists_bound u
  rw [energy, Currents.sugawara, LinearMap.smul_apply,
    (currents ρ hρ).sugawaraSum_apply_eq_sum D.form_nondegenerate _ D.form_symm 0 hN huN le_rfl
      le_rfl]
  refine S.smul_mem _ (sum_mem fun q _ => ?_)
  simp only [Currents.orderedPair, Currents.pairMode, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Module.End.mul_apply, Module.End.one_apply]
  exact sub_mem (sum_mem fun i _ => hS _ _ (hS _ _ hu)) (S.smul_mem _ hu)

variable {w w' : ι → ℂ} {u v : M}

/-- The energy of a highest weight vector is given by the Casimir element. -/
theorem IsHighest.energy_apply (hv : D.IsHighest ρ w v) :
    energy ρ hρ v = (2 * (ℓ + D.coxeter))⁻¹ • ∑ a, constantRep ρ (Module.finBasis ℂ g a)
      (constantRep ρ (D.form.dualBasis D.form_nondegenerate (Module.finBasis ℂ g) a) v) :=
  (currents ρ hρ).sugawara_zero_apply D.form_nondegenerate (Module.finBasis ℂ g) D.form_symm
    fun _ hm x => hv.pos _ x fun _ hk => HahnSeries.coeff_single_of_ne (hk.trans_lt hm).ne

/-- A highest weight vector is an eigenvector of the energy operator. -/
theorem IsHighest.exists_energy (hv : D.IsHighest ρ w v) : ∃ Δ : ℂ, energy ρ hρ v = Δ • v := by
  obtain ⟨q, hq⟩ := D.exists_casimir (constantRep ρ) (Module.finBasis ℂ g) hv.raise hv.weight
  exact ⟨_, by rw [hv.energy_apply, hq, smul_smul]⟩

/-- The difference of the energies of two highest weight vectors whose weights differ by a
combination of simple roots. -/
theorem energy_sub (hℓ : ℓ + D.coxeter ≠ 0) (hv : D.IsHighest ρ w v) (hu : D.IsHighest ρ w' u)
    (hv0 : v ≠ 0) (hu0 : u ≠ 0) {Δ Δ' : ℂ} (hΔ : energy ρ hρ v = Δ • v)
    (hΔ' : energy ρ hρ u = Δ' • u) (c : ι → ℂ)
    (hc : ∀ i, w' i = w i - ∑ j, c j * D.gen.A j i) :
    2 * (ℓ + D.coxeter) * (Δ - Δ') = ∑ j, c j * (w j + w' j + 2) / D.ratio j := by
  have h2 : 2 * (ℓ + D.coxeter) ≠ 0 := mul_ne_zero two_ne_zero hℓ
  rw [hv.energy_apply, inv_smul_eq_iff₀ h2, smul_smul] at hΔ
  rw [hu.energy_apply, inv_smul_eq_iff₀ h2, smul_smul] at hΔ'
  rw [mul_sub]
  exact D.casimir_sub (constantRep ρ) (constantRep ρ) (Module.finBasis ℂ g) hv0 hu0 hv.raise
    hu.raise hv.weight hu.weight hΔ hΔ' c hc

/-- The energy of the vectors lowered from `v` is larger by the number of the generators of degree
`-1`. -/
theorem energy_loweredSpace [DecidableEq ι] (hℓ : ℓ + D.coxeter ≠ 0) {Δ : ℂ}
    (hΔ : energy ρ hρ v = Δ • v) {c : Option ι → ℕ}
    (hu : u ∈ loweredSpace ρ.toLieHom D.f v c) : energy ρ hρ u = (Δ + c none) • u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hu with
    | base => simpa using hΔ
    | @lower c u o _ ih =>
      cases o with
      | none =>
        refine (energy_mono hℓ (-1) D.E u).trans ?_
        rw [ih, map_smul, ← sub_smul]
        simp [f, add_assoc]
      | some i =>
        refine (energy_mono hℓ 0 (D.gen.f i) u).trans ?_
        rw [ih, map_smul, ← sub_smul]
        simp [f]
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

end LieAlgebra.AffineDatum

end
