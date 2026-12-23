/-
Least squares problems in a Hilbert space, with a smooth parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Least squares with a parameter

Let `S q` and `T q` be families of bounded operators of a Hilbert space and `β q` a family of
vectors, all smooth in `q`, with `S q₀` and `T q₀` the identity on a closed subspace `K`.  The
vectors `ξ q` of `K` with `β q - T q (ξ q)` orthogonal to `S q K` are smooth in `q` near `q₀`.

## Main results

* `FurtherTheory.Faithful.exists_contDiffOn_of_normal`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- Over the real numbers the adjoint is a bounded linear map. -/
theorem contDiff_adjoint :
    ContDiff ℝ ∞ (fun T : H →L[ℂ] H => ContinuousLinearMap.adjoint T) :=
  IsBoundedLinearMap.contDiff
    { map_add := map_add _
      map_smul := fun c T => by
        rw [← IsScalarTower.algebraMap_smul ℂ c T, map_smulₛₗ,
          ← IsScalarTower.algebraMap_smul ℂ c (ContinuousLinearMap.adjoint T)]
        simp
      bound := ⟨1, one_pos, fun T => by simp⟩ }

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {q₀ : P}

omit [CompleteSpace H] in
/-- Composites of smooth families of operators are smooth. -/
theorem ContDiffOn.comp_clm {S T : P → H →L[ℂ] H} (hS : ContDiffOn ℝ ∞ S U)
    (hT : ContDiffOn ℝ ∞ T U) : ContDiffOn ℝ ∞ (fun q => S q ∘L T q) U :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := H) (F := H) (G := H)).contDiff.restrict_scalars
    ℝ).comp_contDiffOn (hS.prodMk hT)

omit [CompleteSpace H] in
/-- Values of smooth families of operators are smooth. -/
theorem ContDiffOn.apply_clm {T : P → H →L[ℂ] H} {x : P → H} (hT : ContDiffOn ℝ ∞ T U)
    (hx : ContDiffOn ℝ ∞ x U) : ContDiffOn ℝ ∞ (fun q => T q (x q)) U :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).contDiff.restrict_scalars
    ℝ).comp_contDiffOn (hT.prodMk hx)

/-- **Least squares with a parameter.** -/
theorem exists_contDiffOn_of_normal {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {S T : P → H →L[ℂ] H} {β ξ : P → H} (hU : IsOpen U) (hq₀ : q₀ ∈ U)
    (hS : ContDiffOn ℝ ∞ S U) (hT : ContDiffOn ℝ ∞ T U) (hβ : ContDiffOn ℝ ∞ β U)
    (hS₀ : ∀ η ∈ K, S q₀ η = η) (hT₀ : ∀ η ∈ K, T q₀ η = η) (hξ : ∀ q ∈ U, ξ q ∈ K)
    (h : ∀ q ∈ U, ∀ η ∈ K, inner ℂ (S q η) (β q - T q (ξ q)) = 0) :
    ∃ U' ⊆ U, IsOpen U' ∧ q₀ ∈ U' ∧ ContDiffOn ℝ ∞ ξ U' := by
  set Q := K.starProjection with hQ
  set A : P → H →L[ℂ] H := fun q => Q ∘L ContinuousLinearMap.adjoint (S q) with hA
  set N : P → H →L[ℂ] H := fun q => A q ∘L T q ∘L Q + (1 - Q) with hN
  have hAs : ContDiffOn ℝ ∞ A U :=
    ContDiffOn.comp_clm contDiffOn_const (contDiff_adjoint.comp_contDiffOn hS)
  have hNs : ContDiffOn ℝ ∞ N U :=
    (ContDiffOn.comp_clm hAs (ContDiffOn.comp_clm hT contDiffOn_const)).add contDiffOn_const
  have hQ : ∀ η ∈ K, Q η = η := fun η hη => K.starProjection_eq_self_iff.2 hη
  have hA₀ : ∀ q x, (∀ η ∈ K, inner ℂ (S q η) x = 0) → A q x = 0 := fun q x hx =>
    K.starProjection_apply_eq_zero_iff.2 ((K.mem_orthogonal _).2 fun η hη =>
      (ContinuousLinearMap.adjoint_inner_right (S q) η x).trans (hx η hη))
  have hN₀ : N q₀ = 1 := ContinuousLinearMap.ext fun x => by
    have hx : Q x ∈ K := K.starProjection_apply_mem x
    have h1 : Q (ContinuousLinearMap.adjoint (S q₀) (Q x) - Q x) = 0 :=
      K.starProjection_apply_eq_zero_iff.2 ((K.mem_orthogonal _).2 fun η hη => by
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hS₀ η hη, sub_self])
    rw [map_sub, hQ _ hx, sub_eq_zero] at h1
    simp [hN, hA, hT₀ (Q x) hx, h1]
  have hopen : IsOpen (U ∩ N ⁻¹' {x | IsUnit x}) :=
    hNs.continuousOn.isOpen_inter_preimage hU Units.isOpen
  have hNξ : ∀ q ∈ U, N q (ξ q) = A q (β q) := fun q hq => by
    have h1 := hA₀ q _ (h q hq)
    rw [map_sub, sub_eq_zero] at h1
    simp [hN, hQ _ (hξ q hq), h1]
  refine ⟨U ∩ N ⁻¹' {x | IsUnit x}, inter_subset_left, hopen,
    ⟨hq₀, (congrArg IsUnit hN₀).mpr isUnit_one⟩, fun q hq => ?_⟩
  have e : ∀ p ∈ U ∩ N ⁻¹' {x | IsUnit x}, ξ p = Ring.inverse (N p) (A p (β p)) := fun p hp => by
    rw [← hNξ p hp.1, ← _root_.mul_apply_eq_comp, Ring.inverse_mul_cancel _ hp.2,
      _root_.one_apply_eq_self]
  refine ContDiffWithinAt.congr ?_ e (e q hq)
  have h2 : ContDiffOn ℝ ∞ (fun q => Ring.inverse (N q)) (U ∩ N ⁻¹' {x | IsUnit x}) :=
    fun p ⟨hp, u, hu⟩ => (ContDiffAt.comp (g := Ring.inverse) p
      (hu ▸ (contDiffAt_ringInverse ℂ u).restrict_scalars ℝ)
      (hNs.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  exact (ContDiffOn.apply_clm h2
    ((ContDiffOn.apply_clm hAs hβ).mono inter_subset_left)) q hq

end FurtherTheory.Faithful
