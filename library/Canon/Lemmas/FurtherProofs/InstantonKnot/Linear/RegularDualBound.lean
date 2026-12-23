/-
One lower bound for the adjoints at all solutions with regular limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CalmDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NearDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TranslateDualBound

/-!
# One dual bound for all solutions

Let the critical connections on the slices of the ends be non-degenerate, and let the limits of
solutions up to later and later times, on the manifold and along the ends, be regular.  Then the
adjoints of the linearised equation at all these solutions are bounded below with one constant, at
sections which vanish near these times.

If not, some sections of norm one at such solutions have images under the adjoint which tend to
zero.  Cut-offs with a small derivative and the bounds of the limits show that on windows of a
fixed length the norm of these sections tends to zero.  Long windows cover the ends.  Where the
energy is small the solution is almost constant, which bounds the norm; the energy bounds the number
of the other windows.  So the whole norm tends to zero.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimitsBefore.exists_hasDualBound`:
  solutions up to times on some of the ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_hasDualBound`:
  solutions on one manifold.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_of_nonpos lateTime_nonpos lateTime_of_ge
  lateTime_pos_iff monotone_lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The tiles of a function, enlarged by the factor four, overlap at most nine times. -/
private theorem tsum_setLIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    (hs : Measurable s) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∑' j : ℕ, ∫⁻ x in {x | |s x - (t + r * j)| ≤ 4 * r}, f x ∂μ ≤ 9 * ∫⁻ x, f x ∂μ := by
  have hm (j : ℕ) : MeasurableSet {x | |s x - (t + r * j)| ≤ 4 * r} :=
    measurableSet_le (hs.sub_const (t + r * j)).norm measurable_const
  simp only [← lintegral_indicator (hm _)]
  rw [← lintegral_tsum fun j => hf.indicator (hm j), ← lintegral_const_mul'' _ hf]
  refine lintegral_mono fun x => ?_
  set m := ⌈(s x - t) / r - 4⌉₊
  rw [tsum_eq_sum (s := Finset.Icc m (m + 8)) fun j hj => indicator_of_notMem (fun h => hj ?_) _]
  · refine (Finset.sum_le_card_nsmul _ _ (f x) fun j _ => indicator_le_self _ _ x).trans_eq ?_
    rw [Nat.card_Icc, show m + 8 + 1 - m = 9 by lia, nsmul_eq_mul, Nat.cast_ofNat]
  · obtain ⟨h1, h2⟩ := abs_le.1 (show |s x - (t + r * j)| ≤ 4 * r from h)
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_, ?_⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ hr]
      linarith
    · have h3 := Nat.le_ceil ((s x - t) / r - 4)
      rw [sub_le_iff_le_add, div_le_iff₀ hr] at h3
      have h4 : r * (j : ℝ) ≤ r * (m + 8) := by linarith
      exact_mod_cast le_of_mul_le_mul_left h4 hr

/-- A cut-off between the radii one and two. -/
private theorem exists_cutoff : ∃ (f : ℝ → ℝ) (D : ℝ≥0), ContDiff ℝ ∞ f ∧ (∀ s, |deriv f s| ≤ D) ∧
    (∀ s, |f s| ≤ 1) ∧ (∀ s, |s| ≤ 1 → f s = 1) ∧ ∀ s, 2 ≤ |s| → f s = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := (f.contDiff (n := (⊤ : ℕ∞)) |>.continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  refine ⟨f, ⟨D, (norm_nonneg _).trans (hD 0)⟩, f.contDiff, hD, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · exact f.one_of_mem_closedBall (by simpa using hs)
  · exact f.zero_of_le_dist (by simpa using hs)

private theorem sq_le {x a b : ℝ≥0∞} {c D : ℝ≥0} (h : x ≤ c * (a + D * b)) :
    x ^ 2 ≤ 4 * c ^ 2 * (a ^ 2 + D ^ 2 * b ^ 2) := by
  have h1 : a + D * b ≤ 2 * max a (D * b) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max a (D * b) ^ 2 ≤ a ^ 2 + D ^ 2 * b ^ 2 := by
    rw [← mul_pow]
    rcases max_choice a (D * b) with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  calc x ^ 2 ≤ (c * (2 * max a (D * b))) ^ 2 := pow_le_pow_left' (h.trans (by gcongr)) 2
    _ = 4 * c ^ 2 * max a (D * b) ^ 2 := by ring
    _ ≤ _ := by gcongr

private theorem tendsto_width (D : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => ((D / r : ℝ≥0) : ℝ≥0∞) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ≥0 => D / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).const_mul D
  simpa using ENNReal.tendsto_coe.2 (h1.pow 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {R : ℝ} {A η q : M → FormSpace} {c : ℝ≥0}

/-- The section `q` is the value at `η` of the adjoint of the linearised equation at `A`. -/
private structure IsAdjoint (P : Perturbation F) (A η q : M → FormSpace) : Prop where
  isSmooth : F.values.IsSmooth η
  re_eq_zero (x : M) (i : Fin 4) : (η x i).re = 0
  hasCompactSupport : HasCompactSupport η
  memLp : MemLp q 2 T.volume
  integral_eq (a : M → FormSpace) : F.IsConnection a → HasCompactSupport a →
    ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, q x⟫ ∂T.volume

private theorem IsAdjoint.const_smul (h : IsAdjoint P A η q) (s : ℝ) :
    IsAdjoint P A (fun x => s • η x) fun x => s • q x where
  isSmooth := h.isSmooth.const_smul s
  re_eq_zero x i := by simp [h.re_eq_zero x i]
  hasCompactSupport := h.hasCompactSupport.smul_left (f := fun _ => s)
  memLp := h.memLp.const_smul s
  integral_eq a ha hac := by
    simp only [real_inner_smul_right, integral_const_mul, h.integral_eq a ha hac]

section Clock

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (W) in
/-- The time on the ends in `S`, started later. -/
private def clock (S : Set κ) : M → ℝ := lateTimeOn W.time (fun k => (W.toEnd k).toEnd) S

private theorem clock_of_mem {S : Set κ} {k : κ} (hk : k ∈ S) {x : M}
    (hx : x ∈ (W.endAt k).map.target) : clock W S x = lateTime (W.time x - 1) :=
  (congrArg (· - (1 : ℝ)) (indicator_of_mem (mem_biUnion hk hx) _)).trans (add_sub_cancel_right _ _)

private theorem clock_cases (S : Set κ) (x : M) : clock W S x = -1 ∨
    (∃ k ∈ S, x ∈ (W.endAt k).map.target) ∧ clock W S x = lateTime (W.time x - 1) := by
  by_cases hx : x ∈ ⋃ k ∈ S, (W.toEnd k).toEnd.map.target
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
    exact .inr ⟨⟨k, hk, hx⟩, clock_of_mem hk hx⟩
  · exact .inl ((congrArg (· - (1 : ℝ)) (indicator_of_notMem hx _)).trans (zero_sub 1))

private theorem clock_mem (S : Set κ) (x : M) : clock W S x ∈ Icc (-1) (max 0 (W.time x)) := by
  rcases clock_cases (W := W) S x with h | ⟨-, h⟩ <;> rw [h]
  · exact ⟨le_rfl, (neg_nonpos.2 zero_le_one).trans (le_max_left _ _)⟩
  · refine ⟨?_, ?_⟩
    · rw [← lateTime_of_nonpos (min_le_right (W.time x - 1) 0)]
      exact monotone_lateTime (min_le_left _ _)
    · rcases le_total (W.time x - 1) 2 with h | h
      · exact (lateTime_nonpos h).trans (le_max_left _ _)
      · rw [lateTime_of_ge h]
        exact le_max_of_le_right (by linarith)

private theorem clock_map (S : Set κ) {k : κ} {t : ℝ} (y z : (N k).Slice) (ht : 0 < ε k * t) :
    clock W S ((W.endAt k).map (t, y)) = clock W S ((W.endAt k).map (t, z)) := by
  have hs (y : (N k).Slice) := ((W.endAt k).mem_source_map (t, y)).2 ht
  have h1 (y : (N k).Slice) := (W.endAt k).map.map_source (hs y)
  have h2 (y : (N k).Slice) : W.time ((W.endAt k).map (t, y)) = ε k * t :=
    W.isEndSystem.apply_map k (t, y) (hs y)
  by_cases hk : k ∈ S
  · rw [clock_of_mem hk (h1 y), clock_of_mem hk (h1 z), h2, h2]
  · have h3 (y : (N k).Slice) : clock W S ((W.endAt k).map (t, y)) = -1 := by
      refine (clock_cases S _).resolve_right fun ⟨⟨l, hl, hx⟩, _⟩ => ?_
      exact disjoint_left.1 (W.isEndSystem.disjoint (ne_of_mem_of_not_mem hl hk)) hx (h1 y)
    rw [h3, h3]

end Clock

variable [BoundarylessManifold I M] [T2Space M]

/-- If there is no dual bound, then there is a section of norm one with a small image under the
adjoint. -/
private theorem exists_isAdjoint {U : Set M} (hA : ¬P.HasDualBound A U c) :
    ∃ η q, IsAdjoint P A η q ∧ tsupport η ⊆ U ∧ ∫⁻ x, ‖η x‖ₑ ^ 2 ∂T.volume = 1 ∧
      ∫⁻ x, ‖q x‖ₑ ^ 2 ∂T.volume ≤ (c : ℝ≥0∞)⁻¹ ^ 2 := by
  simp only [Perturbation.HasDualBound, not_forall, not_le] at hA
  obtain ⟨η, q, h1, h2, h3, hU, h4, h5, h6⟩ := hA
  have h : IsAdjoint P A η q := ⟨h1, h2, h3, h4, h5⟩
  have hm : eLpNorm η 2 T.volume ≠ ⊤ := (h1.memLp 2 h3).2.ne
  have h0 : eLpNorm η 2 T.volume ≠ 0 := (zero_le.trans_lt h6).ne'
  set s := (eLpNorm η 2 T.volume).toReal⁻¹
  have hs : ‖s‖ₑ = (eLpNorm η 2 T.volume)⁻¹ := by
    rw [enorm_inv (ENNReal.toReal_ne_zero.2 ⟨h0, hm⟩), Real.enorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hm]
  refine ⟨_, _, h.const_smul s, (tsupport_smul_subset_right (fun _ => s) η).trans hU, ?_, ?_⟩
  · rw [← eLpNorm_two_sq, show (fun x => s • η x) = s • η from rfl, eLpNorm_const_smul, hs,
      ENNReal.inv_mul_cancel h0 hm, one_pow]
  · rw [← eLpNorm_two_sq, show (fun x => s • q x) = s • q from rfl, eLpNorm_const_smul, hs]
    refine pow_le_pow_left' (ENNReal.le_inv_iff_mul_le.2 ?_) 2
    rw [← ENNReal.inv_mul_cancel h0 hm, mul_assoc, mul_comm _ (c : ℝ≥0∞)]
    gcongr

section

variable [SigmaCompactSpace M]

/-- **Localisation.** The dual bound on `U`, applied to the product of `η` and a cut-off. -/
private theorem IsAdjoint.lintegral_le (h : IsAdjoint P A η q) (hA : F.IsConnection A)
    {U Z Z' : Set M} {D : ℝ≥0} (hc : P.HasDualBound A U c) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψ1 : ∀ x, |ψ x| ≤ 1)
    (hD : ∀ x, ∑ i, frameDeriv T.frame i ψ x ^ 2 ≤ D ^ 2)
    (hP : ∀ a, F.IsConnection a → HasCompactSupport a →
      P.deriv A (fun x => ψ x • a x) = fun x => ψ x • P.deriv A a x)
    (hZ : ∀ x ∈ Z, ψ x = 1) (hZm : MeasurableSet Z) (hZ' : tsupport ψ ⊆ Z')
    (hZ'm : MeasurableSet Z') (hU : Z' ⊆ U) :
    ∫⁻ x in Z, ‖η x‖ₑ ^ 2 ∂T.volume ≤ 4 * c ^ 2 * (∫⁻ x in Z', ‖q x‖ₑ ^ 2 ∂T.volume +
      D ^ 2 * ∫⁻ x in Z', ‖η x‖ₑ ^ 2 ∂T.volume) := by
  have h1 := sq_le (hc.eLpNorm_smul_le hA hψ hD hP h.isSmooth h.re_eq_zero
    h.hasCompactSupport ((tsupport_smul_subset_left ψ η).trans (hZ'.trans hU)) h.memLp
      h.integral_eq)
  rw [eLpNorm_two_sq, eLpNorm_two_sq, eLpNorm_two_sq] at h1
  have h2 {f : M → FormSpace} {g : M → FormSpace} (hfg : ∀ x, ‖g x‖ₑ ≤ ‖f x‖ₑ)
      (h0 : ∀ x ∉ tsupport ψ, g x = 0) :
      ∫⁻ x, ‖g x‖ₑ ^ 2 ∂T.volume ≤ ∫⁻ x in Z', ‖f x‖ₑ ^ 2 ∂T.volume := by
    rw [← lintegral_indicator hZ'm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Z'
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left' (hfg x) 2
    · rw [h0 x fun hx' => hx (hZ' hx')]
      simp
  refine le_trans ?_ (h1.trans ?_)
  · refine le_trans ?_ (setLIntegral_le_lintegral Z _)
    refine (setLIntegral_congr_fun hZm fun x hx => ?_).le
    simp only [hZ x hx, one_smul]
  · gcongr 4 * c ^ 2 * (?_ + D ^ 2 * ?_)
    · refine h2 (fun x => ?_) fun x hx => ?_
      · rw [enorm_smul]
        refine mul_le_of_le_one_left' ?_
        rw [← ofReal_norm, ENNReal.ofReal_le_one]
        exact hψ1 x
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · exact h2 (fun x => enorm_indicator_le_enorm_self _ _) fun x hx => indicator_of_notMem hx _

end

variable [J.Boundaryless]

/-- The derivative of the perturbation commutes with functions which are constant before some time
and on the slices after it. -/
private theorem exists_deriv_smul (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) :
    ∃ R', R ≤ R' ∧ ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ →
      (∀ x y, W.time x ≤ R' → W.time y ≤ R' → ψ x = ψ y) →
      (∀ k t y z, 0 < ε k * t → ψ ((W.endAt k).map (t, y)) = ψ ((W.endAt k).map (t, z))) →
      ∀ A a, F.IsConnection A → F.IsConnection a → HasCompactSupport a →
        P.deriv A (fun x => ψ x • a x) = fun x => ψ x • P.deriv A a x := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact (W.isEndSystem.isCompact_le R)
  obtain ⟨R', hR'⟩ := (hL.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R R', le_max_left _ _, fun ψ hψ h0 h1 A a hA ha hc => ?_⟩
  have ha' : F.IsConnection fun x => ψ x • a x := ha.smul hψ
  have hae {b : M → FormSpace} (hb : F.IsConnection b) (hbc : HasCompactSupport b) :
      ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖b y‖ₑ) x ≠ ⊤ :=
    Perturbation.ae_majorant_ne_top (P := P) hb.1 (hb.1.memLp 2 hbc).2.ne
  have h2 : ∀ᵐ x ∂T.volume, P.deriv A (fun x => ψ x • a x) x = ψ x • P.deriv A a x := by
    filter_upwards [hae ha hc, hae ha' (hc.smul_left (f := ψ))] with x hx hx'
    rcases le_or_gt (W.time x) R with hτ | hτ
    · have h3 : P.deriv A ((fun y => ψ y • a y) + (-ψ x) • a) x = 0 := by
        rw [← enorm_eq_zero, ← nonpos_iff_eq_zero]
        refine (P.enorm_deriv_le x hA (ha'.add (ha.const_smul _))).trans_eq ?_
        rw [hPL _ (fun _ => 0) (fun y hy => ?_) hτ]
        · simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
        · have h4 : ψ y = ψ x := h0 y x ((hR' (mem_image_of_mem _ hy)).trans (le_max_right _ _))
            (hτ.trans (le_max_left _ _))
          simp [h4]
      rw [P.deriv_add hA ha' (ha.const_smul _), P.deriv_smul _ hA ha] at h3
      simpa [add_eq_zero_iff_eq_neg] using h3
    · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hτ)
      have ht : R < ε k * t := hτ.trans_eq (W.isEndSystem.apply_map k (t, y) hp)
      refine ((hP k).deriv_eq hR hA ha' ht hx').trans (Eq.trans ?_
        (congrArg (ψ ((W.endAt k).map (t, y)) • ·) ((hP k).deriv_eq hR hA ha ht hx)).symm)
      have h3 : (W.toEnd k).slice (fun y => ψ y • a y) t =
          ψ ((W.endAt k).map (t, y)) • (W.toEnd k).slice a t := funext fun z => PiLp.ext fun i =>
        congrArg (fun r : ℝ => r • a ((W.endAt k).map (t, z)) i.succ)
          (h1 k t z y (hR.trans_lt ht))
      rw [h3, (W.toEnd k).term.deriv_smul _ ((W.toEnd k).isConnection_slice hA (hR.trans_lt ht))
        ((W.toEnd k).isConnection_slice ha (hR.trans_lt ht))]
      exact PiLp.ext (Fin.cases (smul_zero (A := ℍ[ℝ]) (ψ ((W.endAt k).map (t, y)))).symm
        fun _ => rfl)
  have h3 := ((P.isSmooth_deriv hA ha').sub ((P.isSmooth_deriv hA ha).smul hψ)).continuous_norm
  exact funext fun x => sub_eq_zero.1 (norm_eq_zero.1 (congrFun
    ((h3.ae_eq_iff_eq T.volume continuous_const).1 (h2.mono fun x hx => by
      simp [hx])) x))

variable [SigmaCompactSpace M]

/-- **Localisation** to the part before some time and to the windows of the ends. -/
private theorem exists_localisation (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hR : 0 ≤ R) : ∃ R' D : ℝ≥0, ∀ r : ℝ≥0, R' ≤ r → ∀ {A η q : M → FormSpace} {c : ℝ≥0},
      F.IsConnection A → IsAdjoint P A η q →
      (P.HasDualBound A {x | W.time x ≤ 5 * r} c →
        ∫⁻ x in {x | W.time x ≤ r}, ‖η x‖ₑ ^ 2 ∂T.volume ≤ 4 * c ^ 2 *
          (∫⁻ x, ‖q x‖ₑ ^ 2 ∂T.volume + (D / r : ℝ≥0) ^ 2 * ∫⁻ x, ‖η x‖ₑ ^ 2 ∂T.volume)) ∧
      ∀ k (t : ℝ), 4 * r ≤ t → P.HasDualBound A (W.piece k (Ioo (t - 3 * r) (t + 3 * r))) c →
        ∫⁻ x in W.piece k (Icc (t - r) (t + r)), ‖η x‖ₑ ^ 2 ∂T.volume ≤ 4 * c ^ 2 *
          (∫⁻ x in {x | |W.time x - t| ≤ 3 * r}, ‖q x‖ₑ ^ 2 ∂T.volume +
            (D / r : ℝ≥0) ^ 2 * ∫⁻ x in {x | |W.time x - t| ≤ 3 * r}, ‖η x‖ₑ ^ 2 ∂T.volume) := by
  obtain ⟨f, D, hf, hfD, hf1, hf1', hf0⟩ := exists_cutoff
  obtain ⟨R₁, hR₁, hder⟩ := exists_deriv_smul hP hR
  refine ⟨max R₁.toNNReal 3, D, fun r hr A η q c hA h => ?_⟩
  have hr1 : R₁ ≤ r := (Real.le_coe_toNNReal R₁).trans (by exact_mod_cast (max_le_iff.1 hr).1)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (max_le_iff.1 hr).2
  have hτ := W.isEndSystem.contMDiff.continuous
  have key (S : Set κ) (t : ℝ) (ht : t = 0 ∨ R₁ + 2 * r ≤ t) {U Z Z' : Set M}
      (hc : P.HasDualBound A U c) (hZ : ∀ x ∈ Z, |clock W S x - t| ≤ r) (hZm : MeasurableSet Z)
      (hZ' : ∀ x, |clock W S x - t| ≤ 2 * r → x ∈ Z') (hZ'm : MeasurableSet Z') (hU : Z' ⊆ U) :
      ∫⁻ x in Z, ‖η x‖ₑ ^ 2 ∂T.volume ≤ 4 * c ^ 2 * (∫⁻ x in Z', ‖q x‖ₑ ^ 2 ∂T.volume +
        (D / r : ℝ≥0) ^ 2 * ∫⁻ x in Z', ‖η x‖ₑ ^ 2 ∂T.volume) := by
    have hs := (W.isEndSystem.isNeckTime_lateTimeOn S).sub_const t
    have hψ : ContMDiff I 𝓘(ℝ) ∞ fun x => f ((clock W S x - t) / r) :=
      (hf.comp (contDiff_id.div_const (r : ℝ))).contMDiff.comp hs.contMDiff
    have h0 (x : M) (hx : W.time x ≤ R₁) : f ((clock W S x - t) / r) = if t = 0 then 1 else 0 := by
      obtain ⟨h1, h2⟩ := clock_mem (W := W) S x
      have h3 : clock W S x ≤ R₁ := h2.trans (max_le (hR.trans hR₁) hx)
      split_ifs with h
      · refine hf1' _ ?_
        rw [h, sub_zero, abs_div, abs_of_pos (by linarith : (0 : ℝ) < r), div_le_one (by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine hf0 _ ?_
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < r), le_div_iff₀ (by linarith)]
        exact le_abs.2 (.inr (by linarith [ht.resolve_left h]))
    refine h.lintegral_le hA hc hψ (fun x => hf1 _) (fun x => ?_) (fun a => hder _ hψ
      (fun x y hx hy => (h0 x hx).trans (h0 y hy).symm) (fun k s y z hs => ?_) A a hA)
        (fun x hx => hf1' _ ?_) hZm (fun x hx => hZ' x ?_) hZ'm hU
    · exact_mod_cast hs.sum_sq_frameDeriv_comp_le (by linarith : (0 : ℝ) < r) hf hfD x
    · rw [clock_map S y z hs]
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < r), div_le_one (by linarith)]
      exact hZ x hx
    · refine closure_minimal (t := {x | |clock W S x - t| ≤ 2 * r}) (fun x hx => ?_)
        (isClosed_le hs.contMDiff.continuous.abs continuous_const) hx
      by_contra! h1
      refine hx (hf0 _ ?_)
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < r), le_div_iff₀ (by linarith)]
      exact (not_le.1 h1).le
  refine ⟨fun hc => ?_, fun k t ht hc => ?_⟩
  · refine (key univ 0 (.inl rfl) hc (fun x hx => ?_) (measurableSet_le hτ.measurable
      measurable_const) (fun x hx => ?_) (measurableSet_le hτ.measurable measurable_const)
        subset_rfl).trans ?_
    · obtain ⟨h1, h2⟩ := clock_mem (W := W) univ x
      rw [sub_zero]
      exact abs_le.2 ⟨by linarith, h2.trans (max_le (by linarith) hx)⟩
    · by_contra! h1
      have h2 : 5 * r < W.time x := not_le.1 h1
      obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.symm ▸
        (by linarith : 0 < W.time x) : x ∈ ⋃ k, (W.endAt k).map.target)
      rw [clock_of_mem (mem_univ k) hk, lateTime_of_ge (by linarith)] at hx
      linarith [(abs_le.1 hx).2]
    · gcongr <;> exact Measure.restrict_le_self
  · have hm {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (W.piece k s) :=
      (W.endAt k).map.open_target.measurableSet.inter (hτ.measurable hs)
    refine (key {k} (t - 3) (.inr (by linarith)) hc (fun x hx => ?_) (hm measurableSet_Icc)
      (Z' := W.piece k (Icc (t - 2 * r) (t + 2 * r))) (fun x hx => ?_) (hm measurableSet_Icc)
        fun x hx => ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩).trans ?_
    · obtain ⟨hx, h1, h2⟩ := hx
      rw [clock_of_mem (mem_singleton k) hx, lateTime_of_ge (by linarith)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 hx
      obtain ⟨⟨l, rfl, hx'⟩, h3⟩ := (clock_cases (W := W) {k} x).resolve_left fun h => by linarith
      have h4 := lateTime_pos_iff.1 (h3 ▸ by linarith : 0 < lateTime (W.time x - 1))
      rw [lateTime_of_ge h4.le] at h3
      exact ⟨hx', by linarith, by linarith⟩
    · have h1 : W.piece k (Icc (t - 2 * r) (t + 2 * r)) ⊆ {x | |W.time x - t| ≤ 3 * r} :=
        fun x ⟨_, h1, h2⟩ => (abs_le.2 ⟨by linarith, by linarith⟩ : |W.time x - t| ≤ 3 * r)
      gcongr

open QuaternionBundle Ends

omit [SigmaCompactSpace M] in
/-- **Dual bounds on the calm windows** of the ends. -/
private theorem exists_hasDualBound_of_calm [Finite κ]
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ (c : ℝ≥0) (e : ℝ≥0∞) (R' : ℝ), 0 < e ∧ ∀ A, F.IsConnection A → ∀ k t r, R' ≤ r → 5 * r ≤ t →
      (∀ x ∈ W.piece k (Ioo (t - 4 * r) (t + 4 * r)), P.equation A x = 0) →
      ∫⁻ x in W.piece k (Ioo (t - 4 * r) (t + 4 * r)), F.endDensity W.time A x ∂T.volume ≤ e →
        P.HasDualBound A (W.piece k (Ioo (t - 3 * r) (t + 3 * r))) c := by
  obtain ⟨e, he, δ, hδ, C, hC, r₀, hcalm⟩ := exists_norm_sub_le_of_calm hP hN hc
  choose c δ' hδ' hdual using fun k => haveI := hc k; (N k).exists_hasDualBound (hN k)
  obtain ⟨c', hc'⟩ := (finite_range c).bddAbove
  obtain ⟨R', hR'⟩ : ∃ R', ∀ r, R' ≤ r → (∀ k, C * Real.exp (-(δ * (r / 2))) ≤ δ' k) ∧
      |r₀| ≤ r ∧ R + 1 ≤ r ∧ 2 ≤ r := by
    have h1 : Tendsto (fun r => C * Real.exp (-(δ * (r / 2)))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.atTop_div_const two_pos).const_mul_atTop hδ)).const_mul C
    rw [mul_zero] at h1
    exact eventually_atTop.1 ((eventually_all.2 fun k => h1.eventually_le_const (hδ' k)).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))))
  refine ⟨c', e, R', he, fun A hA k t r hr ht h0 hE => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR' r hr
  have h5 := le_abs_self r₀
  obtain ⟨x, g, hg, hgx⟩ := (hcalm A hA k (t - 7 / 2 * r) (by linarith)).1
    (t + 7 / 2 * r) (by linarith)
    (fun x hx => h0 x ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩) fun s hs hs' =>
      (lintegral_mono_set (t := W.piece k (Ioo (t - 4 * r) (t + 4 * r))) fun x hx =>
        ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩).trans hE
  obtain ⟨D, hD, hDA, -⟩ := W.exists_isConnection (k := k) hA
  have hΘ : IsOpen {s | ε k * s ∈ Ioo (t - 3 * r) (t + 3 * r)} :=
    isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  refine hasDualBound_piece (hP k) hR hA isOpen_Ioo (fun s hs => ?_)
    (fun p hp => (hDA p ?_).eq_of_nhds) ((hdual k D x _ hΘ hD
      ⟨g, hg, fun s hs y => ?_⟩).mono (fun p hp => ⟨hp, mem_univ _⟩) (hc' (mem_range_self k)))
  · rw [mem_Ioi]
    linarith [hs.1]
  · linarith [hp.1]
  · obtain ⟨h6, h7⟩ : ε k * s ∈ Ioo (t - 3 * r) (t + 3 * r) := hs
    have h8 : D (s, y) = (A ∘ (W.endAt k).map) (s, y) :=
      (hDA (s, y) (by linarith : 1 ≤ ε k * s)).eq_of_nhds
    rw [gaugeTransform_apply_congr g h8]
    refine (hgx (s, y) ⟨by linarith, by linarith⟩).trans (le_trans ?_ (h1 k))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith)) hδ.le

section Limits

variable {ι : Type*} {l : Filter ι} {Z : Set κ} {b : ι → ℝ} {K : ι → Set (M → FormSpace)}
  (hK : W.HasLimitsBefore l P Z b K) {i : ℕ → ι} (hi : Tendsto i (hyperfilter ℕ) l)
  {A : ℕ → M → FormSpace} (hA : ∀ n, A n ∈ K (i n))
include hK hi hA

/-- The dual bound of the limit on the compact parts of the manifold. -/
private theorem exists_eventually_hasDualBound {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ c, ∀ r : ℝ, ∀ᶠ n in hyperfilter ℕ, P.HasDualBound (A n) {x | W.time x ≤ r} c := by
  obtain ⟨B, hB, hlim⟩ := hK.exists_limit hi hA
  obtain ⟨c, hc⟩ := hB.exists_hasDualBound hC
  refine ⟨2 * c, fun r => ?_⟩
  obtain ⟨L, δ, hL, hδ, h⟩ := hc.exists_of_near hB.choose (W.isEndSystem.isCompact_le r)
  obtain ⟨r', hr'⟩ := (hL.image W.isEndSystem.contMDiff.continuous).bddAbove
  filter_upwards [hlim r' δ hδ] with n ⟨g, hg, hgB⟩
  exact h _ (hK.isConnection (hA n)) ⟨g, hg, fun x hx => hgB x (hr' (mem_image_of_mem _ hx))⟩

omit [SigmaCompactSpace M] in
/-- The dual bound of the limit near times which tend to infinity. -/
private theorem exists_eventually_hasDualBound_piece
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) {k : κ} {t : ℕ → ℝ}
    (ht : Tendsto t (hyperfilter ℕ) atTop)
    (hb : k ∈ Z → Tendsto (fun n => b (i n) - t n) (hyperfilter ℕ) atTop) :
    ∃ c, ∀ r : ℝ, ∀ᶠ n in hyperfilter ℕ,
      P.HasDualBound (A n) (W.piece k (Ioo (t n - r) (t n + r))) c := by
  obtain ⟨B, hB, hlim⟩ := hK.exists_limit_far (k := k) hi hA ht hb
  obtain ⟨C, hC⟩ := (N k).frame.exists_isSobolevPiece_cylinder
  obtain ⟨c, hc⟩ := hB.exists_hasDualBound ((N k).bundle.cylinder.imaginaryForms.isEmbedded hC)
  refine ⟨2 * c, fun r => ?_⟩
  obtain ⟨L, δ, hL, hδ, h⟩ := hc.exists_of_near hB.choose
    ((isCompact_Icc (a := -r) (b := r)).prod (isCompact_univ (X := (N k).Slice)))
  obtain ⟨r', hr'⟩ := (hL.image continuous_fst).isBounded.exists_norm_le
  have hε := mul_self_eq_one_iff.1 (W.sign_mul_self k)
  filter_upwards [hlim r' δ hδ, ht.eventually_ge_atTop (R + 1 + max |r| |r'|)]
    with n ⟨g, hg, hgB⟩ hn
  have hr := le_max_left |r| |r'|
  have hr2 := le_max_right |r| |r'|
  have hs := hK.isConnection (hA n)
  obtain ⟨D, hD, hDA, -⟩ := W.exists_isConnection (k := k) hs
  have h1 := h _ (hD.comp_translate (ε k * t n)) ⟨g, hg, fun p hp => ?_⟩
  · refine hasDualBound_piece (hP k) hR hs isOpen_Ioo (fun s hs => ?_)
      (fun p hp => (hDA p ?_).eq_of_nhds) (SliceDatum.hasDualBound_of_translate (ε k * t n)
        (h1.mono (fun p hp => ?_) le_rfl))
    · rw [mem_Ioi]
      linarith [hs.1, le_abs_self r]
    · linarith [hp.1, le_abs_self r]
    · refine ⟨?_, mem_univ _⟩
      obtain ⟨h2, h3⟩ : ε k * (p.1 + ε k * t n) ∈ Ioo (t n - r) (t n + r) := hp
      rcases hε with h | h <;> rw [h] at h2 h3 <;> constructor <;> linarith
  · have h2 := hr' _ (mem_image_of_mem _ hp)
    have h3 : 1 ≤ ε k * (p.1 + ε k * t n) := by
      obtain ⟨h3, h4⟩ := abs_le.1 (h2.trans (le_abs_self r'))
      rcases hε with h | h <;> rw [h] <;> linarith
    have h4 : (D ∘ translate (N k).Slice (ε k * t n)) p =
        A n ((W.endAt k).map (p.1 + ε k * t n, p.2)) :=
      (hDA (p.1 + ε k * t n, p.2) h3).eq_of_nhds
    exact (congrArg (‖· - B p‖) (gaugeTransform_apply_congr g h4)).trans_le (hgB p h2)

/-- Sections with a small image under the adjoint do not concentrate. -/
private theorem eventually_lintegral_le [Finite κ]
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {η q : ℕ → M → FormSpace} {m : ℕ → ℝ}
    (h : ∀ n, IsAdjoint P (A n) (η n) (q n))
    (hηb : ∀ n, tsupport (η n) ⊆ W.beforeOn Z (b (i n) - m n))
    (hm : Tendsto m (hyperfilter ℕ) atTop) (hη : ∀ n, ∫⁻ x, ‖η n x‖ₑ ^ 2 ∂T.volume = 1)
    (hq : Tendsto (fun n => ∫⁻ x, ‖q n x‖ₑ ^ 2 ∂T.volume) (hyperfilter ℕ) (𝓝 0)) (r : ℝ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ n in hyperfilter ℕ,
      ∫⁻ x in {x | W.time x ≤ r}, ‖η n x‖ₑ ^ 2 ∂T.volume ≤ δ ∧
        ∀ k t, ∫⁻ x in W.piece k (Icc (t - r) (t + r)), ‖η n x‖ₑ ^ 2 ∂T.volume ≤ δ := by
  obtain ⟨R', D, hloc⟩ := exists_localisation hP hR
  have hwidth (c : ℝ≥0) (s : ℝ) : ∃ ρ : ℝ≥0, R' ≤ ρ ∧ s ≤ ρ ∧ ∀ᶠ n in hyperfilter ℕ,
      4 * c ^ 2 * (∫⁻ x, ‖q n x‖ₑ ^ 2 ∂T.volume + (D / ρ : ℝ≥0) ^ 2 * 1) ≤ δ := by
    have h0 : Tendsto (fun ρ : ℝ≥0 => (4 * c ^ 2 * (0 + (D / ρ : ℝ≥0) ^ 2 * 1) : ℝ≥0∞)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_width D)
        (.inr (by finiteness : (4 * c ^ 2 : ℝ≥0∞) ≠ ⊤))
    obtain ⟨ρ, h1, h2, h3⟩ := ((h0.eventually_lt_const hδ).and
      ((eventually_ge_atTop R').and (eventually_ge_atTop s.toNNReal))).exists
    refine ⟨ρ, h2, (Real.le_coe_toNNReal s).trans h3, ?_⟩
    exact (ENNReal.Tendsto.const_mul (hq.add_const _) (.inr (by finiteness))).eventually_le_const h1
  have hcon (n : ℕ) := hK.isConnection (hA n)
  have hcore (s : ℝ) : ∀ᶠ n in hyperfilter ℕ,
      ∫⁻ x in {x | W.time x ≤ s}, ‖η n x‖ₑ ^ 2 ∂T.volume ≤ δ := by
    obtain ⟨c, hc⟩ := exists_eventually_hasDualBound hK hi hA hC
    obtain ⟨ρ, h1, h2, h3⟩ := hwidth c s
    filter_upwards [h3, hc (5 * ρ)] with n h3 h4
    have h5 := (hloc ρ h1 (hcon n) (h n)).1 h4
    rw [hη n] at h5
    exact (lintegral_mono_set fun x hx => hx.trans h2).trans (h5.trans h3)
  refine (hcore r).and ?_
  by_contra h0
  rw [← Ultrafilter.eventually_not] at h0
  simp only [not_forall, not_le] at h0
  obtain ⟨k, hk⟩ := Ultrafilter.eventually_exists_iff.1 h0
  obtain ⟨t, ht⟩ := hk.choice
  by_cases hlim : Tendsto t (hyperfilter ℕ) atTop
  · have hb (hkZ : k ∈ Z) : Tendsto (fun n => b (i n) - t n) (hyperfilter ℕ) atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-r) hm)
      filter_upwards [ht] with n hn
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ W.piece k (Icc (t n - r) (t n + r)), η n x ≠ 0 := by
        by_contra! h1
        exact hn.not_ge ((setLIntegral_eq_zero ((W.endAt k).map.open_target.measurableSet.inter
          (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Icc)) fun x hx => by
            simp [h1 x hx]).trans_le zero_le)
      have h1 := hηb n (subset_tsupport _ hx0) k hkZ
      have h2 : W.time x < b (i n) - m n := not_le.1 fun h => h1 ⟨hx.1, h⟩
      linarith [hx.2.1]
    obtain ⟨c, hc⟩ := exists_eventually_hasDualBound_piece hK hi hA hP hR hlim hb
    obtain ⟨ρ, h1, h2, h3⟩ := hwidth c r
    obtain ⟨n, h3, h4, h5, h6⟩ :=
      (h3.and ((hc (3 * ρ)).and (ht.and (hlim.eventually_ge_atTop (4 * ρ))))).exists
    refine h5.not_ge ((lintegral_mono_set fun x hx => ?_).trans
      (((hloc ρ h1 (hcon n) (h n)).2 k (t n) h6 h4).trans (le_trans ?_ h3)))
    · exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · rw [← hη n]
      gcongr <;> exact Measure.restrict_le_self
  · rw [tendsto_atTop, not_forall] at hlim
    obtain ⟨s, hs⟩ := hlim
    rw [← Ultrafilter.eventually_not] at hs
    obtain ⟨n, h1, h2, h3⟩ := (ht.and (hs.and (hcore (s + r)))).exists
    refine h1.not_ge ((lintegral_mono_set fun x hx => ?_).trans h3)
    show W.time x ≤ s + r
    linarith [hx.2.2]

end Limits

/-- **One dual bound for all solutions** up to times on some of the ends, before these times. -/
theorem QuaternionBundle.Ends.HasLimitsBefore.exists_hasDualBound [Finite κ] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {Z : Set κ} {b : ι → ℝ} {K : ι → Set (M → FormSpace)}
    (hK : W.HasLimitsBefore l P Z b K) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ (c : ℝ≥0) (D : ℝ), ∀ᶠ i in l, ∀ A ∈ K i, P.HasDualBound A (W.beforeOn Z (b i - D)) c := by
  wlog hR : 0 ≤ R generalizing R
  · exact this (R := max R 0) (fun k A hA t y ht => hP k A hA t y ((le_max_left _ _).trans_lt ht))
      (le_max_right _ _)
  have := Fintype.ofFinite κ
  by_contra! hcon
  have h1 : ∃ᶠ p in (atTop : Filter ℕ) ×ˢ l, ∃ A ∈ K p.2,
      ¬P.HasDualBound A (W.beforeOn Z (b p.2 - p.1)) p.1 := fun h => by
    obtain ⟨n, hn⟩ := h.curry.exists
    exact hcon n n hn
  obtain ⟨p, hp, h1⟩ := exists_seq_forall_of_frequently h1
  have hm : Tendsto (fun n => (p n).1) (hyperfilter ℕ) atTop :=
    (tendsto_fst.comp hp).mono_left Nat.hyperfilter_le_atTop
  have hi : Tendsto (fun n => (p n).2) (hyperfilter ℕ) l :=
    (tendsto_snd.comp hp).mono_left Nat.hyperfilter_le_atTop
  choose A hA h1 using h1
  choose η q h hηb hη hq using fun n => exists_isAdjoint (h1 n)
  have hq0 : Tendsto (fun n => ∫⁻ x, ‖q n x‖ₑ ^ 2 ∂T.volume) (hyperfilter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hq
    simpa using ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_inv_nat_nhds_zero.comp hm)
  obtain ⟨R', D, hloc⟩ := exists_localisation hP hR
  obtain ⟨c, e, R'', he, hcalm⟩ := exists_hasDualBound_of_calm hP hR hN hc
  obtain ⟨e', he'⟩ := hK.exists_lintegral_le
  set Q : ℝ≥0∞ := 1 + Fintype.card κ * (9 * (8 * c ^ 2 + e' / e))
  have hQ : Q ≠ ⊤ := by finiteness
  set θ := 2⁻¹ * Q⁻¹
  have hθ : 0 < θ := ENNReal.mul_pos (by simp) (ENNReal.inv_ne_zero.2 hQ)
  -- the width of the tiles
  obtain ⟨r, hr, hr1, hr2, hr3⟩ := (((tendsto_width D).eventually_le_const hθ).and
    ((eventually_ge_atTop R').and ((eventually_ge_atTop R''.toNNReal).and
      (eventually_gt_atTop 0)))).exists
  replace hr2 : R'' ≤ r := (Real.le_coe_toNNReal R'').trans hr2
  replace hr3 : (0 : ℝ) < r := hr3
  have hm' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hm
  obtain ⟨n, ⟨hcore, hwin⟩, hqn, hmn, hbn, hen⟩ := ((eventually_lintegral_le hK hi hA hP hR hC h hηb
    hm' hη hq0 (5 * r) hθ).and ((hq0.eventually_le_const hθ).and
      ((hm'.eventually_ge_atTop (5 * r)).and (((hK.tendsto.comp hi).eventually_gt_atTop 3).and
        (hi.eventually he'))))).exists
  have hs := hK.isConnection (hA n)
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  set B := W.beforeOn Z (b (p n).2) with hB
  have hBm : MeasurableSet B := (W.isOpen_beforeOn hbn).measurableSet
  let Y (j : ℕ) : Set M := {x | |W.time x - (5 * r + r * j)| ≤ 4 * r}
  let d := B.indicator (F.endDensity W.time (A n))
  have hw (k : κ) (j : ℕ) : ∫⁻ x in W.piece k (Icc (5 * r + r * j - r) (5 * r + r * j + r)),
      ‖η n x‖ₑ ^ 2 ∂T.volume ≤ 4 * c ^ 2 * (∫⁻ x in Y j, ‖q n x‖ₑ ^ 2 ∂T.volume +
        θ * ∫⁻ x in Y j, ‖η n x‖ₑ ^ 2 ∂T.volume) + θ / e * ∫⁻ x in Y j, d x ∂T.volume := by
    have hj : (0 : ℝ) ≤ r * j := by positivity
    by_cases hkZ : k ∈ Z ∧ b (p n).2 < 5 * r + r * j + 4 * r
    · refine (setLIntegral_eq_zero ((W.endAt k).map.open_target.measurableSet.inter
        (hτ measurableSet_Icc)) fun x hx => ?_).trans_le zero_le
      have h1 : η n x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hηb n hx' k hkZ.1
        ⟨hx.1, by
          have h1 := hx.2.1
          have h2 : 5 * r ≤ ((p n).1 : ℝ) := hmn
          show b (p n).2 - (p n).1 ≤ W.time x
          linarith [hkZ.2]⟩
      simp [h1]
    have hB' : W.piece k (Ioo (5 * r + r * j - 4 * r) (5 * r + r * j + 4 * r)) ⊆ B :=
      fun x hx k' hk' hx' => by
        by_cases hkk' : k' = k
        · subst hkk'
          exact hkZ ⟨hk', (show b (p n).2 ≤ W.time x from hx'.2).trans_lt hx.2.2⟩
        · exact disjoint_left.1 (W.isEndSystem.disjoint hkk') hx'.1 hx.1
    rcases le_or_gt (∫⁻ x in Y j, d x ∂T.volume) e with hE | hE
    · refine le_add_right (((hloc r hr1 hs (h n)).2 k (5 * r + r * j) (by linarith)
        (hcalm _ hs k _ r hr2 (by linarith) (fun x hx => hK.equation_eq_zero (hA n) x (hB' hx))
          (le_trans ?_ hE))).trans ?_)
      · refine (setLIntegral_mono' ((W.endAt k).map.open_target.measurableSet.inter
          (hτ measurableSet_Ioo)) fun x hx => (indicator_of_mem (hB' hx) _).ge).trans
            (lintegral_mono_set fun x ⟨_, h1, h2⟩ => ?_)
        exact (abs_le.2 ⟨by linarith, by linarith⟩ : |W.time x - (5 * r + r * j)| ≤ 4 * r)
      · have hY : {x | |W.time x - (5 * r + r * j)| ≤ 3 * r} ⊆ Y j := fun x hx =>
          (show |W.time x - (5 * r + r * j)| ≤ 3 * r from hx).trans (by linarith)
        gcongr
    · refine le_add_left ((lintegral_mono_set fun x hx => ?_).trans
        ((hwin k (5 * r + r * j)).trans ?_))
      · exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
      · calc θ = θ / e * e := (ENNReal.div_mul_cancel he.ne' hE.ne_top).symm
          _ ≤ _ := by gcongr
  have hsum (k : κ) : ∑' j : ℕ, ∫⁻ x in W.piece k (Icc (5 * r + r * j - r) (5 * r + r * j + r)),
      ‖η n x‖ₑ ^ 2 ∂T.volume ≤ θ * (9 * (8 * c ^ 2 + e' / e)) := by
    refine (ENNReal.tsum_le_tsum (hw k)).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_add,
      ENNReal.tsum_mul_left]
    have h1 := tsum_setLIntegral_le (μ := T.volume) hτ ((h n).memLp.1.enorm.pow_const 2) hr3 (5 * r)
    have h2 := tsum_setLIntegral_le (μ := T.volume) hτ
      ((h n).isSmooth.stronglyMeasurable.enorm.pow_const 2).aemeasurable hr3 (5 * r)
    have h3 := tsum_setLIntegral_le (μ := T.volume) hτ
      ((measurable_endDensity hs hτ).indicator hBm).aemeasurable hr3 (5 * r)
    rw [hη n] at h2
    rw [lintegral_indicator hBm] at h3
    refine (add_le_add (mul_le_mul_right (add_le_add (h1.trans (mul_le_mul_right hqn 9))
      (mul_le_mul_right h2 θ)) _) (mul_le_mul_right (h3.trans (mul_le_mul_right (hen _ (hA n)) 9))
        _)).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hcover : univ ⊆ {x | W.time x ≤ 5 * r} ∪
      ⋃ k, ⋃ j : ℕ, W.piece k (Icc (5 * r + r * j - r) (5 * r + r * j + r)) := fun x _ => by
    rcases le_or_gt (W.time x) (5 * r) with hx | hx
    · exact .inl hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.symm ▸
      (by linarith : 0 < W.time x) : x ∈ ⋃ k, (W.endAt k).map.target)
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hx.le) hr3.le)
    have h2 := Nat.lt_floor_add_one ((W.time x - 5 * r) / r)
    rw [le_div_iff₀ hr3] at h1
    rw [div_lt_iff₀ hr3] at h2
    exact .inr (mem_iUnion₂.2 ⟨k, ⌊(W.time x - 5 * r) / r⌋₊, hk, by linarith, by linarith⟩)
  have h2 : ∫⁻ x in ⋃ k, ⋃ j : ℕ, W.piece k (Icc (5 * r + r * j - r) (5 * r + r * j + r)),
      ‖η n x‖ₑ ^ 2 ∂T.volume ≤ Fintype.card κ * (θ * (9 * (8 * c ^ 2 + e' / e))) := by
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k _ => (lintegral_iUnion_le _ _).trans (hsum k)
  have h1 : 1 ≤ θ * Q :=
    calc 1 = ∫⁻ x in univ, ‖η n x‖ₑ ^ 2 ∂T.volume := by rw [setLIntegral_univ, hη n]
      _ ≤ θ + Fintype.card κ * (θ * (9 * (8 * c ^ 2 + e' / e))) :=
        (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans (add_le_add hcore h2))
      _ = θ * Q := by ring
  rw [mul_assoc, ENNReal.inv_mul_cancel (by simp [Q]) hQ, mul_one] at h1
  exact h1.not_gt (by norm_num)

/-- **One dual bound for all solutions.** -/
theorem QuaternionBundle.Ends.HasRegularLimits.exists_hasDualBound [Finite κ]
    {K : Set (M → FormSpace)} (hK : W.HasRegularLimits P K)
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ c, ∀ A ∈ K, P.HasDualBound A univ c := by
  obtain ⟨c, D, h⟩ := hK.hasLimitsBefore.exists_hasDualBound hP hN hc hC
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨c, fun A hA => W.beforeOn_empty ▸ hn A hA⟩

end FurtherProofs.InstantonKnot
