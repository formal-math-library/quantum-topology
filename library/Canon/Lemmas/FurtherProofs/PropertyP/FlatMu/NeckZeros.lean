/-
The derivative of the section of a neck at its zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckPeak

/-!
# The derivative of the section at its zeros

## Main definitions

* `FurtherProofs.PropertyP.neckZero`: the points at which the section of a peak vanishes.
* `FurtherProofs.PropertyP.zeroTurn`: the map between the values at such a point.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_norm_transportSumDeriv_sub_le`: the first variation
  in the connection.
* `FurtherProofs.PropertyP.IsFramedNeck.hasDerivAt_transportSum`: the derivative along the slice.
-/

open scoped ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The transport along the segment to a point is a differentiable function of the point. -/
theorem differentiableAt_segmentTransport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {W : Set F} {p r : F} (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hc : Convex ℝ W) (hp : p ∈ W) (hr : r ∈ W) : DifferentiableAt ℝ (segmentTransport α p) r := by
  refine (contDiffAt_transport (z₀ := r) (b := fun z s => α (p + Real.smoothTransition s • (z - p))
    (deriv Real.smoothTransition s • (z - p))) 1 ?_ fun s hs => ?_).differentiableAt (by simp)
  · filter_upwards [hW.mem_nhds hr] with z hz
    exact hα.isImaginaryPath_segment (hc.segment_subset hp hz)
  · have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h2 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 h1).2
    have h3 : ContDiffAt ℝ ∞ (fun q : F × ℝ => α (p + Real.smoothTransition q.2 • (q.1 - p)))
        (r, s) :=
      (hα.contDiffOn.contDiffAt (hW.mem_nhds (hc.segment_subset hp hr
        (add_smoothTransition_smul_mem_segment p r s)))).comp (r, s) (by fun_prop)
    exact (h3.clm_apply (by fun_prop)).of_le (by simp)

theorem wordZero_mem_sheetCell (n : Fin 2) : (0, wordZero n) ∈ sheetCell := by
  have h : ∀ {r : ℝ} (m : ℤ), r ∈ Icc (2 / 5 : ℝ) (3 / 5) → 1 / 18 < (r - m) * (r - m) :=
    fun {r} m hr => by
      rcases le_or_gt m 0 with h | h
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith [hr.1]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith [hr.2]
  have h1 : ∀ i : Fin 2, stepCenter i ∈ Icc (2 / 5 : ℝ) (3 / 5) := fun i => by
    fin_cases i <;> norm_num [stepCenter]
  have h2 : ∀ i, stepCenter i ∈ pieceInterval i := fun i => by
    fin_cases i <;> norm_num [stepCenter, pieceInterval]
  refine ⟨n, n + 1, by norm_num, h2 n, h2 (n + 1), fun m l => ?_⟩
  rw [Complex.normSq_apply]
  exact (h m (h1 n)).trans_le (le_add_of_nonneg_right (mul_self_nonneg _))

/-- The derivative of the value at a translate, where the value is zero. -/
theorem hasDerivAt_turnValue {m b : ℍ[ℝ]} {J X : ℝ → ℍ[ℝ]} {j x : ℍ[ℝ]} (hJ : HasDerivAt J j 0)
    (hX : HasDerivAt X x 0) (hX0 : X 0 = 0) (r : Fin 2 × Fin 2) :
    HasDerivAt (fun t => turnValue m b (J t) r (X t)) (turnValue m b (J 0) r x) 0 := by
  obtain ⟨r1, r2⟩ := r
  refine HasDerivAt.const_mul _ ?_
  fin_cases r2
  · simpa using hX
  · have h := (hX.const_mul b).mul hJ
    rw [hX0, mul_zero, zero_mul, add_zero] at h
    show HasDerivAt (fun t => b ^ 1 * X t * J t ^ 1) (b ^ 1 * x * J 0 ^ 1) 0
    simp only [pow_one]
    exact h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {ν : Type*} [Fintype ν]
  {γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ}

/-- The holonomy of the lower sheet which anticommutes with that round the circle. -/
def neckTurn (he : IsLocalFrameOn I E ∞ e univ) (low : ℝ × ℂ → N) (b : ℍ[ℝ])
    (A : Fin 3 → N → ℍ[ℝ]) : ℍ[ℝ] :=
  b⁻¹ * baseTransport (formPullback he low A) ((0, ringPoint) + (0, Complex.I))

/-- The points of the slice at which the section of a peak vanishes. -/
def neckZero (d d' : Fin 3 → Fin 2 → ℤˣ) (up : ℝ × ℂ → N) (k : (Fin 2 × Fin 2) × Fin 2) : N :=
  neckElement d d' k.1 • up (0, wordZero k.2)

/-- The map between the values at a zero. -/
def zeroTurn (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up low : ℝ × ℂ → N)
    (d d' : Fin 3 → Fin 2 → ℤˣ) (B : Fin 3 → N → ℍ[ℝ]) (k : (Fin 2 × Fin 2) × Fin 2) (x : ℍ[ℝ]) :
    ℍ[ℝ] :=
  turnValue (pairTwist (d 0)) (pairTwist (d' 2)) (neckTurn he low (pairTwist (d' 2)) B) k.1
    (baseTransport (formPullback he up B) (0, wordZero k.2) *
      (x * signTurn σ (neckTurn he low (pairTwist (d' 2)) B) (wordZero k.2)))

theorem segment_wordZero_subset (n : Fin 2) : segment ℝ (0, ringPoint) (0, wordZero n) ⊆ sheet :=
  (convex_coreVertical.segment_subset (ringPoint_mem_coreVertical 0) (by
    fin_cases n <;> norm_num [coreVertical, wordZero, stepCenter])).trans
      (coreVertical_subset.trans coreSheet_subset)

variable {σ : ℤˣ} (hN : IsFramedNeck I e pairTwist d d' up low)
  (he : IsLocalFrameOn I E ∞ e univ)
include hN

omit [T2Space N] in
/-- **The first variation of the section** at its zeros. -/
theorem IsFramedNeck.exists_norm_transportSumDeriv_sub_le
    (hs : IsNeckSection he σ up low d d' γ w) :
    ∃ C, 0 ≤ C ∧ ∀ B a δ, IsNeckPeak he σ up B → IsConnection I pairTwist a →
      (∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) → ∀ k,
        ‖transportSumDeriv pairTwist γ w B a (neckZero d d' up k) - zeroTurn he σ up low d d' B k
          (wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 (neckHolonomyDeriv he σ up B a 1)
            (neckHolonomyDeriv he σ up B a 0) 0)‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := hs.exists_norm_sub_le
  refine ⟨C, hC, fun B a δ hB ha hδ k => ?_⟩
  obtain ⟨K, hK, hcurv⟩ :=
    exists_norm_curvature_add_smul_le hB.isConnection hB.curvature_eq_zero ha hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 (up (0, ringPoint)))
  have h1 := hs.isTransportWeight.hasDerivAt_transportSum hB.isConnection ha (neckZero d d' up k)
  have hJ : HasDerivAt (fun r : ℝ => neckTurn he low (pairTwist (d' 2)) (B + r • a)) _ 0 :=
    (hN.isSheet_low.hasDerivAt_baseTransport hN.isTwist hB.isConnection ha
      (x := (0, ringPoint) + (0, Complex.I))
      ((convex_coreVertical.segment_subset (ringPoint_mem_coreVertical 0)
        (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)).trans
          (coreVertical_subset.trans coreSheet_subset))).const_mul (pairTwist (d' 2))⁻¹
  have hU := fun i => hN.hasDerivAt_neckHolonomy he σ hB.isConnection ha i
  have hU0 : ∀ i, neckHolonomy he σ up (B + (0 : ℝ) • a) i = -1 := fun i => by
    rw [zero_smul, add_zero, hB.neckHolonomy_eq]
  have hW := hasDerivAt_stepWord_mul σ (hU 1) (hU 0) hJ (hU0 1) (hU0 0) k.2 0
  simp only [smul_zero, add_zero] at hW
  have hE := hN.isSheet_up.hasDerivAt_baseTransport (he := he) hN.isTwist hB.isConnection ha
    (segment_wordZero_subset k.2)
  have hX := hE.mul hW
  have hW0 : stepWord (neckHolonomy he σ up (B + (0 : ℝ) • a) 1)
      (neckHolonomy he σ up (B + (0 : ℝ) • a) 0)
      (neckTurn he low (pairTwist (d' 2)) (B + (0 : ℝ) • a)) (wordZero k.2) *
        signTurn σ (neckTurn he low (pairTwist (d' 2)) (B + (0 : ℝ) • a)) (wordZero k.2) = 0 := by
    rw [hU0, hU0, stepWord_wordZero, zero_mul]
  rw [hW0, mul_zero, zero_add] at hX
  have hV := hasDerivAt_turnValue (m := pairTwist (d 0)) (b := pairTwist (d' 2)) hJ hX
    (by rw [Pi.mul_apply, hW0, mul_zero]) k.1
  have h2 : ∀ r : ℝ, 0 ≤ r → ‖transportSum pairTwist γ w (B + r • a) (neckZero d d' up k) -
      translateValue he σ up low d d' (B + r • a) k.1 0 (0, wordZero k.2)‖ ≤
        C * (r * δ + r ^ 2 * K) := fun r hr =>
    h _ _ ((hB.isConnection.line ha).isConnection r) (by positivity) (hcurv r hr) k.1 0 _
      (wordZero_mem_sheetCell k.2)
  have h4 : HasDerivAt (fun r : ℝ => transportSum pairTwist γ w (B + r • a) (neckZero d d' up k) -
      translateValue he σ up low d d' (B + r • a) k.1 0 (0, wordZero k.2)) _ 0 := h1.sub hV
  have h3 := norm_le_of_hasDerivAt h4 (hasDerivAt_const 0 (0 : ℍ[ℝ])) (C := C) (δ := δ) (K := K)
    (norm_le_zero_iff.1 ((h2 0 le_rfl).trans_eq (by ring))) rfl
    fun r hr => (h2 r hr.1.le).trans_eq (by rw [norm_zero, zero_add])
  rw [norm_zero, zero_add, zero_smul, add_zero] at h3
  exact h3

omit [T2Space N] [CompactSpace N] in
/-- **The derivative of the section** along the slice at its zeros. -/
theorem IsFramedNeck.hasDerivAt_transportSum (hs : IsNeckSection he σ up low d d' γ w)
    {B : Fin 3 → N → ℍ[ℝ]} (hB : IsNeckPeak he σ up B) (k : (Fin 2 × Fin 2) × Fin 2) (ζ : ℂ) :
    HasDerivAt (fun r : ℝ => transportSum pairTwist γ w B
      (neckElement d d' k.1 • up (0, wordZero k.2 + r • ζ)))
        (zeroTurn he σ up low d d' B k
          (wordDeriv (neckTurn he low (pairTwist (d' 2)) B) k.2 0 0 ζ)) 0 := by
  obtain ⟨C, hC, h⟩ := hs.exists_norm_sub_le
  have hU := fun i => hasDerivAt_const (𝕜 := ℝ) 0 (neckHolonomy he σ up B i)
  have hJ := hasDerivAt_const (𝕜 := ℝ) 0 (neckTurn he low (pairTwist (d' 2)) B)
  have hW := hasDerivAt_stepWord_mul σ (hU 1) (hU 0) hJ (hB.neckHolonomy_eq 1)
    (hB.neckHolonomy_eq 0) k.2 ζ
  have hz : HasDerivAt (fun r : ℝ => ((0 : ℝ), wordZero k.2 + r • ζ)) (0, ζ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add (wordZero k.2))
  have hα := (hN.isSheet_up.isSheetConnection (he := he) hN.isTwist hB.isConnection).isConnectionOn
  have hE : DifferentiableAt ℝ (baseTransport (formPullback he up B)) (0, wordZero k.2) :=
    differentiableAt_segmentTransport (hα.mono (coreVertical_subset.trans coreSheet_subset))
      isOpen_coreVertical convex_coreVertical (ringPoint_mem_coreVertical 0) (by
        generalize k.2 = n
        fin_cases n <;> norm_num [coreVertical, wordZero, stepCenter])
  have hz0 : ((0 : ℝ), wordZero k.2 + (0 : ℝ) • ζ) = (0, wordZero k.2) := by simp
  have hE' := (hE.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hz hz0.symm).mul hW
  have hW0 : stepWord (neckHolonomy he σ up B 1) (neckHolonomy he σ up B 0)
      (neckTurn he low (pairTwist (d' 2)) B) (wordZero k.2 + (0 : ℝ) • ζ) *
        signTurn σ (neckTurn he low (pairTwist (d' 2)) B) (wordZero k.2 + (0 : ℝ) • ζ) = 0 := by
    rw [zero_smul, add_zero, hB.neckHolonomy_eq, hB.neckHolonomy_eq, stepWord_wordZero, zero_mul]
  rw [hW0, mul_zero, zero_add] at hE'
  have hV := hasDerivAt_turnValue (m := pairTwist (d 0)) (b := pairTwist (d' 2)) hJ hE'
    (by rw [Pi.mul_apply, hW0, mul_zero]) k.1
  have hcell : ∀ᶠ r : ℝ in 𝓝 0, ((0 : ℝ), wordZero k.2 + r • ζ) ∈ sheetCell := by
    refine hz.continuousAt.eventually_mem (IsOpen.mem_nhds ?_ (hz0 ▸ wordZero_mem_sheetCell k.2))
    simp only [sheetCell, ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_sheetPiece i j
  refine (hV.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hcell] with r hr
    have h1 := h B 0 hB.isConnection le_rfl (fun i j y => by rw [hB.curvature_eq_zero, norm_zero])
      k.1 0 _ hr
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  · simp only [Function.comp_apply, hz0]
    rfl

end FurtherProofs.PropertyP
