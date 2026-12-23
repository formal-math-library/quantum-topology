/-
Sums over a surface group twisted by a family of representations.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Twisted sums over a cocompact group

A group acts on the half-plane through `ι` and on a vector space through `T`.  The sum of the
translates of a function with compact support is equivariant.  Near every point it is a finite sum,
the same for all `T`, so that it depends smoothly on parameters when `T` does.

## Main definitions

* `FurtherTheory.Faithful.orbitSum`: the twisted sum.

## Main results

* `FurtherTheory.Faithful.orbitSum_moebius`: the sum is equivariant.
* `FurtherTheory.Faithful.exists_finset_orbitSum`: near a point it is a finite sum.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- Near a point only finitely many elements of the group lead into a given compact set. -/
theorem exists_finset_nhds (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z, ∀ γ, moebius (ι γ) w ∈ L → γ ∈ S := by
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  exact ⟨S, mem_of_superset (mem_interior_iff_mem_nhds.1 (hKn rfl)) hS⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

variable (ι) in
/-- The sum of the translates of a function with values in a representation of the group. -/
def orbitSum (T : Γ →* Module.End ℝ W) (φ : ℂ → W) (z : ℂ) : W :=
  ∑ᶠ γ, T γ⁻¹ (φ (moebius (ι γ) z))

/-- Near a point the twisted sums are finite sums over one set, for all representations and all
functions with support in a given compact set. -/
theorem exists_finset_orbitSum (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z, ∀ (T : Γ →* Module.End ℝ W) (φ : ℂ → W),
      Function.support φ ⊆ L → orbitSum ι T φ w = ∑ γ ∈ S, T γ⁻¹ (φ (moebius (ι γ) w)) := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  exact ⟨S, hS.mono fun w hw T φ hφ => finsum_eq_sum_of_support_subset _ fun γ hγ =>
    hw γ (hφ fun h0 => hγ (by simp only [h0, map_zero]))⟩

/-- The twisted sum is equivariant. -/
theorem orbitSum_moebius (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {φ : ℂ → W} (hφ : Function.support φ ⊆ L)
    (T : Γ →* Module.End ℝ W) (δ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    orbitSum ι T φ (moebius (ι δ) z) = T δ (orbitSum ι T φ z) := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  have hfin : (Function.support fun γ => T γ⁻¹ (φ (moebius (ι γ) z))).Finite :=
    S.finite_toSet.subset fun γ hγ => hS.self_of_nhds γ (hφ fun h0 => hγ (by
      simp only [h0, map_zero]))
  refine Eq.trans ?_ ((T δ).toAddMonoidHom.map_finsum hfin).symm
  refine finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => ?_
  change _ = T δ (T (γ * δ)⁻¹ _)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left, map_mul,
    moebius_mul _ _ hz]

end FurtherTheory.Faithful
