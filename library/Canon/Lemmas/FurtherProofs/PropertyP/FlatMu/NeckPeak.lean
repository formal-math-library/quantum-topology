/-
Flat connections on a neck at which the function of the slice term has a peak.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.WordZero

/-!
# Peaks of the slice term

The function of the slice term of a neck has a peak at the flat connections whose holonomies round
the loops of the upper sheet are `-σ`, where `σ` is a sign which depends on the profile of the term.
The first variations of the holonomies of all loops there are those of two loops at the base point,
up to the exterior derivative of the variation.

## Main definitions

* `FurtherProofs.PropertyP.neckHolonomy`: the holonomies at the base point, times `σ`.
* `FurtherProofs.PropertyP.IsNeckPeak`: the flat connections.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_holonomyDeriv_le`: the first variations of the
  holonomies.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_neckCircle_mul_sub_le`: they nearly commute
  with the holonomy round the circle.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M}
  {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} {A a : ι → M → ℍ[ℝ]}

/-- The derivative of a sum of transports along a line of connections. -/
theorem IsTransportWeight.hasDerivAt_transportSum (hw : IsTransportWeight γ w)
    (hA : IsConnection I q A) (ha : IsConnection I q a) (x : M) :
    HasDerivAt (fun r : ℝ => transportSum q γ w (A + r • a) x)
      (transportSumDeriv q γ w A a x) 0 := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  by_cases hx : x ∈ (γ k).source
  · have h1 := (PathSystem.isImaginaryPath_along (fun i => (hA i).1.continuous)
      (fun i => (hA i).2.1) hx).hasDerivAt_transport_add_smul
        (PathSystem.isImaginaryPath_along (fun i => (ha i).1.continuous) (fun i => (ha i).2.1) hx)
    have h2 : ∀ r : ℝ, (γ k).along (A + r • a) x = (γ k).along A x + r • (γ k).along a x :=
        fun r => by
      funext s
      simp only [PathSystem.along, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_comm r]
    simp only [PathSystem.holonomy, h2]
    exact (h1.const_mul _).const_smul (w k x)
  · simp only [hw.eq_zero hx, zero_smul]
    exact hasDerivAt_const _ _

end Sum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- The derivative of the transport from the base point of a sheet. -/
theorem IsSheet.hasDerivAt_baseTransport {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {d : Fin 3 → G} {p : ℝ × ℂ → N} (hp : IsSheet I d p) (ht : IsTwist e q) {B a : ι → N → ℍ[ℝ]}
    (hB : IsConnection I q B) (ha : IsConnection I q a) {x : ℝ × ℂ}
    (hx : segment ℝ (0, ringPoint) x ⊆ sheet) :
    HasDerivAt (fun r : ℝ => baseTransport (formPullback he p (B + r • a)) x)
      (segmentTransportDeriv (formPullback he p B) (formPullback he p a) (0, ringPoint) x) 0 := by
  simp only [formPullback_add_smul]
  exact hasDerivAt_segmentTransport (hp.isSheetConnection (he := he) ht hB).isConnectionOn
    (hp.isSheetConnection (he := he) ht ha).isConnectionOn hx

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x}

/-- The holonomies of the two loops of the upper sheet at the base point, times the sign `σ`. -/
def neckHolonomy (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up : ℝ × ℂ → N)
    (A : Fin 3 → N → ℍ[ℝ]) (k : Fin 2) : ℍ[ℝ] :=
  σ • baseTransport (formPullback he up A) ((0, ringPoint) - sheetBasis (loopDirection k))

/-- Their derivatives. -/
def neckHolonomyDeriv (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up : ℝ × ℂ → N)
    (B a : Fin 3 → N → ℍ[ℝ]) (k : Fin 2) : ℍ[ℝ] :=
  σ • segmentTransportDeriv (formPullback he up B) (formPullback he up a) (0, ringPoint)
    ((0, ringPoint) - sheetBasis (loopDirection k))

/-- The holonomy round the circle, for the twist `m`. -/
def neckCircle (he : IsLocalFrameOn I E ∞ e univ) (up : ℝ × ℂ → N) (m : ℍ[ℝ])
    (A : Fin 3 → N → ℍ[ℝ]) : ℍ[ℝ] :=
  m⁻¹ * baseTransport (formPullback he up A) ((0, ringPoint) + (1, 0))

/-- A flat connection whose holonomies round the loops of the upper sheet are `-σ`. -/
structure IsNeckPeak (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up : ℝ × ℂ → N)
    (B : Fin 3 → N → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I pairTwist B
  curvature_eq_zero (i j : Fin 3) (y : N) : curvature he B i j y = 0
  neckHolonomy_eq (k : Fin 2) : neckHolonomy he σ up B k = -1

theorem segment_sub_sheetBasis_subset (k : Fin 2) :
    segment ℝ (0, ringPoint) ((0, ringPoint) - sheetBasis (loopDirection k)) ⊆ sheet := by
  fin_cases k
  · exact (convex_coreVertical.segment_subset (ringPoint_mem_coreVertical 0)
      (by simpa [coreVertical, loopDirection, sheetBasis] using ringPoint_mem_coreVertical 0)).trans
        (coreVertical_subset.trans coreSheet_subset)
  · exact (convex_coreHorizontal.segment_subset (ringPoint_mem_coreHorizontal 0)
      (by simpa [coreHorizontal, loopDirection, sheetBasis] using
        ringPoint_mem_coreHorizontal 0)).trans (coreHorizontal_subset.trans coreSheet_subset)

namespace IsFramedNeck

variable [T2Space N] [CompactSpace N] (hN : IsFramedNeck I e pairTwist d d' up low)
  (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ)

omit [T2Space N] [CompactSpace N] in
include hN in
theorem hasDerivAt_neckHolonomy {B a : Fin 3 → N → ℍ[ℝ]} (hB : IsConnection I pairTwist B)
    (ha : IsConnection I pairTwist a) (k : Fin 2) :
    HasDerivAt (fun r : ℝ => neckHolonomy he σ up (B + r • a) k)
      (neckHolonomyDeriv he σ up B a k) 0 :=
  (hN.isSheet_up.hasDerivAt_baseTransport hN.isTwist hB ha
    (segment_sub_sheetBasis_subset k)).const_smul σ

/-- **The first variations of the holonomies** are controlled by those at the base point. -/
theorem exists_norm_holonomyDeriv_le : ∃ C, 0 ≤ C ∧ ∀ κ (hκ : IsLoopProfile κ) B a δ,
    IsNeckPeak he σ up B →
    IsConnection I pairTwist a → (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) →
      ∀ k, ∀ y ∈ (hN.layer he hκ k).region,
        ‖(hN.layer he hκ k).holonomyDeriv B a y‖ ≤ ‖neckHolonomyDeriv he σ up B a k‖ + C * δ := by
  obtain ⟨C, hC, h⟩ := hN.exists_norm_holonomy_add_one_le he σ
  refine ⟨C, hC, fun κ hκ B a δ hB ha hδ k y hy => ?_⟩
  obtain ⟨K, hK, hcurv⟩ :=
    exists_norm_curvature_add_smul_le hB.isConnection hB.curvature_eq_zero ha hδ
  have h1 : HasDerivAt (fun r : ℝ => σ • (hN.layer he hκ k).holonomy (B + r • a) y + 1)
      (σ • (hN.layer he hκ k).holonomyDeriv B a y) 0 := by
    simp only [LoopLayer.holonomy, LoopLayer.along_add, LoopLayer.along_smul]
    exact (((LoopLayer.isImaginaryPath_along hB.isConnection hy).hasDerivAt_transport_add_smul
      (LoopLayer.isImaginaryPath_along ha hy)).const_smul σ).add_const 1
  have h2 := (hN.hasDerivAt_neckHolonomy he σ hB.isConnection ha k).add_const 1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 y)
  have key : ∀ r : ℝ, 0 ≤ r → ‖σ • (hN.layer he hκ k).holonomy (B + r • a) y + 1‖ ≤
      ‖neckHolonomy he σ up (B + r • a) k + 1‖ + C * (r * δ + r ^ 2 * K) := fun r hr =>
    h κ hκ (B + r • a) _ ((hB.isConnection.line ha).isConnection r) (by positivity) (hcurv r hr)
      k y hy
  have h0 : neckHolonomy he σ up (B + (0 : ℝ) • a) k + 1 = 0 := by
    rw [zero_smul, add_zero, hB.neckHolonomy_eq, neg_add_cancel]
  rw [← norm_units_zsmul σ]
  refine norm_le_of_hasDerivAt h1 h2 ?_ h0 fun r hr => key r hr.1.le
  have h3 := key 0 le_rfl
  rw [h0] at h3
  simpa using h3

omit [T2Space N] in
include hN in
/-- The first variations of the holonomies at the base point nearly commute with the holonomy round
the circle. -/
theorem exists_norm_neckCircle_mul_sub_le : ∃ C, 0 ≤ C ∧ ∀ B a δ, IsNeckPeak he σ up B →
    IsConnection I pairTwist a → (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ k,
      ‖neckCircle he up (pairTwist (d 0)) B * neckHolonomyDeriv he σ up B a k -
        neckHolonomyDeriv he σ up B a k * neckCircle he up (pairTwist (d 0)) B‖ ≤ C * δ := by
  obtain ⟨C, hC, hpair⟩ := hN.exists_isNeckPair he
  refine ⟨856 * C, by positivity, fun B a δ hB ha hδ k => ?_⟩
  obtain ⟨K, hK, hcurv⟩ :=
    exists_norm_curvature_add_smul_le hB.isConnection hB.curvature_eq_zero ha hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 (up (0, ringPoint)))
  have hT : HasDerivAt (fun r : ℝ => neckCircle he up (pairTwist (d 0)) (B + r • a)) _ 0 :=
    (hN.isSheet_up.hasDerivAt_baseTransport hN.isTwist hB.isConnection ha
      (x := (0, ringPoint) + (1, 0)) ((convex_coreVertical.segment_subset
        (ringPoint_mem_coreVertical 0)
        (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)).trans
          (coreVertical_subset.trans coreSheet_subset))).const_mul (pairTwist (d 0))⁻¹
  have hU := hN.hasDerivAt_neckHolonomy he σ hB.isConnection ha k
  have h2 : ∀ r : ℝ, 0 ≤ r → ‖neckCircle he up (pairTwist (d 0)) (B + r • a) *
      neckHolonomy he σ up (B + r • a) k - neckHolonomy he σ up (B + r • a) k *
        neckCircle he up (pairTwist (d 0)) (B + r • a)‖ ≤ 856 * C * (r * δ + r ^ 2 * K) :=
      fun r hr => by
    have h3 := (hpair (B + r • a) _ ((hB.isConnection.line ha).isConnection r)
      (by positivity : 0 ≤ r * δ + r ^ 2 * K) (hcurv r hr)).isNeckTransport
    rw [mul_assoc, neckHolonomy, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_units_zsmul]
    fin_cases k
    exacts [h3.T_V, h3.T_U]
  have h3 := norm_le_of_hasDerivAt ((hT.mul hU).sub (hU.mul hT)) (hasDerivAt_const 0 (0 : ℍ[ℝ]))
    (C := 856 * C) (δ := δ) (K := K) (by simpa using h2 0 le_rfl) rfl
    (fun r hr => by simpa using h2 r hr.1.le)
  have h4 : neckHolonomy he σ up (B + (0 : ℝ) • a) k = -1 := by
    rw [zero_smul, add_zero, hB.neckHolonomy_eq]
  rw [h4, zero_smul, add_zero, norm_zero, zero_add] at h3
  refine (congrArg norm ?_).trans_le h3
  noncomm_ring

end IsFramedNeck

end FurtherProofs.PropertyP
