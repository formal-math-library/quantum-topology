/-
Cuts of a field close to the orbits which it does not meet.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Opposite
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Retime

/-!
# Thin cores

The orbits which stay below a cut of a field form a compact set. Retiming the cut by a large
function gives cuts below which there is only a small neighbourhood of this set. When the function
vanishes at one point `w` of the level, the new cut still passes through `w` and lies below the old
one elsewhere.

## Main results

* `FurtherTheory.FloerNaturality.exists_thin_low`, `FurtherTheory.FloerNaturality.exists_thin_high`:
  cuts through a given point close to the orbits below and above a cut.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {h : M → ℝ}

/-- The points whose orbits stay below the cut. -/
def lowSpine (φ : ℝ → M → M) (h : M → ℝ) : Set M := {x | ∀ t, h (φ t x) < 0}

/-- The points whose orbits stay above the cut. -/
def highSpine (φ : ℝ → M → M) (h : M → ℝ) : Set M := {x | ∀ t, 0 < h (φ t x)}

/-- A point at which the cut is not positive and whose orbit does not meet the level is in the low
spine. -/
theorem mem_lowSpine_of_notMem_crossed (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : h x ≤ 0) (hxc : x ∉ IsFlowCut.crossed φ h) : x ∈ lowSpine φ h := fun t => by
  have hc : Continuous fun t => h (φ t x) := hh.contMDiff.continuous.comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  by_contra! ht
  exact hxc (intermediate_value_univ 0 t hc ⟨by simpa [hφ.map_zero] using hx, ht⟩)

variable [CompactSpace M]

/-- After a long time only the points near the low spine are below the cut. -/
theorem exists_forall_mem_of_lowSpine (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {O : Set M}
    (hO : IsOpen O) (hsp : lowSpine φ h ⊆ O) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, h (φ t x) ≤ 0 → x ∈ O := by
  let C : ℕ → Set M := fun m => {x | h (φ m x) ≤ 0} \ O
  have hmono : ∀ {s t : ℝ} {x : M}, s ≤ t → h (φ t x) ≤ 0 → h (φ s x) ≤ 0 := fun {s t x} hst ht => by
    by_contra! hs
    rcases hst.eq_or_lt with rfl | hlt
    · exact hs.not_ge ht
    · exact (hh.pos_of_lt hφ hs.le hlt).not_ge ht
  have hC : ∀ m, IsClosed (C m) := fun m => (isClosed_le (hh.contMDiff.continuous.comp
    (hφ.continuous.comp (continuous_const.prodMk continuous_id))) continuous_const).sdiff hO
  obtain ⟨m, hm⟩ : ∃ m, C m = ∅ := by
    by_contra! hne
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun m x hx => ⟨hmono (by push_cast; linarith) hx.1, hx.2⟩) (fun m => hne m)
      (hC 0).isCompact hC
    rw [mem_iInter] at hx
    refine (hx 0).2 (hsp fun t => ?_)
    obtain ⟨m, hm⟩ := exists_nat_gt t
    by_contra! ht
    exact (hh.pos_of_lt hφ ht hm).not_ge (hx m).1
  refine ⟨m, m.cast_nonneg, fun t ht x hx => by_contra fun hxO => ?_⟩
  exact (hm ▸ ⟨hmono ht hx, hxO⟩ : x ∈ (∅ : Set M))

variable [T2Space M]

/-- **Thin low cores.** A cut through `w` is moved down along the orbits off `w`, so far that below
it there remains only a given neighbourhood of the low spine and of the backward orbit of `w`. -/
theorem exists_thin_low (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {w : M} (hw : h w = 0) {O : Set M}
    (hO : IsOpen O) (hsp : lowSpine φ h ⊆ O) (hwO : ∀ t ≤ 0, φ t w ∈ O) :
    ∃ a, IsFlowCut X a ∧ (∀ x, a x ≤ 0 → x ∈ O) ∧ a w = 0 ∧ (∀ x, a x ≤ 0 → x ≠ w → h x < 0) ∧
      ∀ x ∉ IsFlowCut.crossed φ h, a x = h x := by
  obtain ⟨T, hT0, hT⟩ := exists_forall_mem_of_lowSpine hh hφ hO hsp
  -- near the common point the orbits stay in the neighbourhood for that time
  have hnear : ∀ᶠ x in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) T, φ (-s) x ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hφ.continuous.comp (continuous_snd.neg.prodMk continuous_fst)).continuousAt.eventually
        (hO.mem_nhds (hwO (-s) (neg_nonpos.2 hs.1)))
  obtain ⟨W, hW, hWo, hwW⟩ := eventually_nhds_iff.1 hnear
  obtain ⟨τ, hτ, hτr, hτ0, hτ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := w)) hWo.isClosed_compl
    (disjoint_left.2 fun x hx hxW => hxW (by rwa [mem_singleton_iff.1 hx]))
  have hτI : ∀ x, 0 ≤ τ x := fun x => (hτr ⟨x, rfl⟩).1
  obtain ⟨a, ha, hout, hin⟩ := exists_retimed_by hh hφ
    (w := fun x => -((T + 1) * τ x)) (contMDiff_const.mul hτ).neg
  have hwc : w ∈ IsFlowCut.crossed φ h := ⟨0, by rwa [hφ.map_zero]⟩
  have hwt : IsFlowCut.crossTime φ h w = 0 := hh.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
  have key : ∀ x ∈ IsFlowCut.crossed φ h, a x ≤ 0 →
      (T + 1) * τ (φ (-IsFlowCut.crossTime φ h x) x) ≤ -IsFlowCut.crossTime φ h x := fun x hx hax => by
    by_contra! hlt
    exact ((hin x hx).1.2 (by linarith)).not_ge hax
  refine ⟨a, ha, fun x hx => ?_, (hin w hwc).2.2 ?_, fun x hx hxw => ?_, hout⟩
  · by_cases hxc : x ∈ IsFlowCut.crossed φ h
    swap
    · exact hsp (mem_lowSpine_of_notMem_crossed hh hφ (hout x hxc ▸ hx) hxc)
    have h1 := key x hxc hx
    set s := -IsFlowCut.crossTime φ h x
    set y := φ s x
    have hy : h y = 0 := IsFlowCut.apply_crossTime hxc
    have hxy : φ (-s) y = x := hφ.neg_apply s x
    have hfar : T < s → x ∈ O := fun hlt => by
      refine hT s hlt.le x ?_
      exact hy.le
    by_cases hyW : y ∈ W
    · rcases le_or_gt s T with hle | hlt
      · rw [← hxy]
        exact hW y hyW s ⟨(mul_nonneg (by linarith) (hτI y)).trans h1, hle⟩
      · exact hfar hlt
    · rw [(hτ1 y).1 hyW] at h1
      exact hfar (by linarith)
  · rw [hwt, neg_zero, hφ.map_zero, (hτ0 w).1 rfl]
    simp
  · by_cases hxc : x ∈ IsFlowCut.crossed φ h
    swap
    · have := mem_lowSpine_of_notMem_crossed hh hφ (hout x hxc ▸ hx) hxc 0
      rwa [hφ.map_zero] at this
    have h1 := key x hxc hx
    set s := -IsFlowCut.crossTime φ h x
    set y := φ s x
    have hy : h y = 0 := IsFlowCut.apply_crossTime hxc
    have hs0 : 0 ≤ s := (mul_nonneg (by linarith) (hτI y)).trans h1
    have hs : 0 < s := lt_of_le_of_ne hs0 fun h0 => hxw <| by
      have h2 : τ y = 0 := by
        have h3 : (T + 1) * τ y ≤ 0 := h1.trans_eq h0.symm
        nlinarith [hτI y]
      have h3 : y = w := (hτ0 y).2 h2
      have h4 : y = x := by
        show φ s x = x
        rw [← h0, hφ.map_zero]
      exact h4.symm.trans h3
    by_contra! h0
    have := hh.pos_of_lt hφ (x := x) (s := 0) (t := s) (by rwa [hφ.map_zero]) hs
    exact this.ne' hy

/-- **Thin high cores.** A cut through `w` is moved up along the orbits off `w`, so far that above
it there remains only a given neighbourhood of the high spine and of the forward orbit of `w`. -/
theorem exists_thin_high (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {w : M} (hw : h w = 0) {O : Set M}
    (hO : IsOpen O) (hsp : highSpine φ h ⊆ O) (hwO : ∀ t, 0 ≤ t → φ t w ∈ O) :
    ∃ b, IsFlowCut X b ∧ (∀ x, 0 ≤ b x → x ∈ O) ∧ b w = 0 ∧ (∀ x, 0 ≤ b x → x ≠ w → 0 < h x) ∧
      ∀ x ∉ IsFlowCut.crossed φ h, b x = h x := by
  have hc : ∀ x, x ∈ IsFlowCut.crossed (fun t => φ (-t)) (fun x => -h x) ↔
      x ∈ IsFlowCut.crossed φ h := fun x =>
    ⟨fun ⟨t, ht⟩ => ⟨-t, neg_eq_zero.1 ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩⟩
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := exists_thin_low hh.opposite hφ.reverse (w := w) (by simp [hw])
    hO (fun x hx => hsp fun t => by simpa using hx (-t)) fun t ht => hwO (-t) (neg_nonneg.2 ht)
  refine ⟨fun x => -a x, by simpa using ha.opposite, fun x hx => h1 x (neg_nonneg.1 hx),
    by simp [h2], fun x hx hxw => neg_lt_zero.1 (h3 x (neg_nonneg.1 hx) hxw), fun x hx => ?_⟩
  show -a x = h x
  rw [h4 x ((hc x).not.2 hx), neg_neg]

end FurtherTheory.FloerNaturality

end
