/-
A crossing made by a finger of a band satisfies every clause of a skein triple but one.
-/
import Canon.Lemmas.FurtherTheory.SkeinFinger.Bands
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Analysis.GaussLinking.Values

/-!
# A crossing made by a finger is no skein triple

Two unlinked rings `A` and `B` of `ℝ³`, `A` sending a finger over `B`, look inside a cube like the
standard crossing, the lower strip being a lengthwise piece of `B`.  The two framed knots which
agree with them outside the cube and show the smoothings inside are planar, so both have
self-linking number `0`; the three links are therefore no skein triple, whose smoothings would
differ by `2` modulo `4` in this count of components.

## Main results

* `FurtherTheory.SkeinFinger.isOrientedBall_polar`, `crossingLink_inter`, `zeroLink_inter`,
  `inftyLink_inter`, `crossingLink_diff_eq_zeroLink`, `crossingLink_diff_eq_inftyLink`,
  `exists_bands_crossStrip_under`: the clauses of a skein triple that hold.
* `FurtherTheory.SkeinFinger.selfLinking_cases_false`: the conclusion on components and
  self-linking numbers that fails.
-/

open Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.SkeinFinger

open Skein (smoothAbs hill hillWave one_le_smoothAbs smoothAbs_le smoothAbs_neg
  smoothAbs_eq_abs_of_le FramedLink bandSet saturation crossingTangle zeroSmoothing inftySmoothing
  standardBall)

/-! ### The swept sets upstairs -/

/-- The point `p` brought down by `k` periods. -/
def lowered (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 - 96 * k, p 2]

/-- The part of the middle slab `|x| < 4` showing the given picture at every multiple of `96`. -/
def slabSet (pic : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| < 4 ∧ ∃ k : ℤ, |p 1 - 96 * k| ≤ 64 ∧ lowered k p ∈ pic}

/-- The ring with its finger, outside the middle slab. -/
def farSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 4 ≤ |p 0| ∧ p 2 = 0 ∧ ∃ X, lower X ≤ p 0 ∧ p 0 ≤ 24 ∧ fingerY X (p 0) = p 1}

/-- The whole set showing the given picture. -/
def fullSet (pic : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  slabSet pic ∪ farSet

/-- The set showing a picture is invariant under the deck translations. -/
theorem fullSet_add {pic : Set (EuclideanSpace ℝ (Fin 3))} {p γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ turnLattice) (h : p ∈ fullSet pic) :
    p + γ ∈ fullSet pic := by
  obtain ⟨k, h0, h1, h2⟩ := (mem_turnLattice_iff γ).1 hγ
  rcases h with ⟨hx, n, hy, hp⟩ | ⟨hx, hz, X, hl, hu, hY⟩
  · refine Or.inl ⟨by simpa [h0] using hx, n + k, ?_, ?_⟩
    · push_cast
      simpa [h1, mul_add, sub_add_eq_sub_sub, add_sub_add_right_eq_sub, sub_right_comm] using hy
    · have e : lowered (n + k) (p + γ) = lowered n p := by
        ext i
        fin_cases i <;> simp [lowered, h0, h1, h2]
        ring
      rwa [e]
  · refine Or.inr ⟨by simpa [h0] using hx, by simp [h2, hz], X + 96 * k, ?_, ?_, ?_⟩
    · simpa [h0, lower_add] using hl
    · simpa [h0] using hu
    · simp [h0, h1, fingerY_add, hY]

/-- A set lying in the set showing a picture, whose translates cover it, saturates to it. -/
theorem saturation_eq_fullSet {S pic : Set (EuclideanSpace ℝ (Fin 3))} (h1 : S ⊆ fullSet pic)
    (h2 : fullSet pic ⊆ saturation turnLattice S) : saturation turnLattice S = fullSet pic := by
  refine Subset.antisymm ?_ h2
  rintro p ⟨γ, hγ, hp⟩
  simpa using fullSet_add (neg_mem hγ) (h1 hp)

/-- Within `64` of a multiple of `96` the periodic hill is a translate of the hill. -/
theorem hillWave_of_abs_le (k : ℤ) {τ : ℝ} (h : |96 * τ - 96 * k| ≤ 64) :
    hillWave (1 / 96) τ = hill (96 * τ - 96 * k) := by
  rcases le_or_gt |τ - k| (1 / 2) with h' | h'
  · rw [Skein.hillWave_eq (by norm_num) (by norm_num) k h']
    congr 1
    ring
  · rw [lt_abs] at h'
    rw [abs_le] at h
    have hne : round τ ≠ k := by
      intro e
      have := abs_le.1 (abs_sub_round τ)
      rw [e] at this
      rcases h' with h' | h' <;> linarith
    have hd : (1 : ℝ) ≤ |(round τ : ℝ) - k| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    rw [Skein.hillWave_eq_zero (by norm_num) ?_, Skein.hill_of_one_le]
    · rw [le_abs]
      rcases h' with h' | h'
      · left; linarith
      · right; linarith
    · rw [le_abs] at hd ⊢
      have := abs_le.1 (abs_sub_round τ)
      rcases hd with hd | hd
      · right; linarith
      · left; linarith

/-- The crossing bands reach every point over the finger domain, at the height of the hill. -/
theorem mem_bandSet_fingerBand {X v : ℝ} (hl : lower X ≤ v) (hu : v ≤ 24) :
    !₂[v, fingerY X v, hill v] ∈ bandSet crossingBands := by
  obtain ⟨⟨τ, t⟩, ht, hq⟩ := exists_domainPoint_eq hl hu
  refine ⟨0, τ, t, ht, ?_⟩
  simp [crossingBands_zero, fingerBand, spaceBand, fingerPlane, hq, layout]

/-- The bands of the crossing show the standard crossing at every period. -/
theorem saturation_crossingBands :
    saturation turnLattice (bandSet crossingBands) = fullSet crossingTangle := by
  refine saturation_eq_fullSet ?_ ?_
  · rintro _ ⟨i, τ, t, ht, rfl⟩
    revert i
    rw [Fin.forall_fin_two, crossingBands_zero, crossingBands_one]
    constructor
    · obtain ⟨hl, hu⟩ := lower_le_domainPoint (q := (τ, t)) ht
      simp only [fingerBand, spaceBand, fingerPlane]
      generalize domainPoint (τ, t) = p at hl hu
      obtain ⟨X, v⟩ := p
      simp only [layout]
      rcases lt_or_ge |v| 4 with hv | hv
      · obtain ⟨m, a, ha, e, -⟩ := exists_window_four hl (abs_lt.1 hv).2
        refine Or.inl ⟨by simpa using hv, m, ?_, Or.inl ⟨?_, ?_⟩⟩
        · simp [e]; linarith
        · simp [lowered, e]; linarith
        · simp [lowered]
      · refine Or.inr ⟨by simpa using hv, ?_, X, by simpa using hl, by simpa using hu, by simp⟩
        simpa using Skein.hill_of_one_le (le_trans (by norm_num) hv)
    · obtain ⟨m, hm⟩ := exists_int_abs_sub_le (96 * τ)
      have hx : |t / 4| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      simp only [verticalBand, spaceBand, verticalPlane]
      refine Or.inl ⟨by simp; linarith, m, by simp; linarith, Or.inr ⟨?_, ?_⟩⟩
      · simp [lowered]
        linarith
      · simp only [lowered, hillWave_of_abs_le m (hm.trans (by norm_num))]
        simp
  · rintro p (⟨hx, k, hy, hp⟩ | ⟨hx, hz, X, hl, hu, hY⟩)
    · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · simp [lowered] at hp1 hp2
        obtain ⟨X, hl, hY⟩ := exists_fingerY_eq (m := k) (v := p 0) (y := p 1 - 96 * k) hx.le
          (by linarith)
        rw [add_sub_cancel] at hY
        refine Skein.subset_saturation _ _ ?_
        convert mem_bandSet_fingerBand hl (by linarith [(abs_lt.1 hx).2]) using 1
        ext i
        fin_cases i <;> simp [hY, hp2]
      · simp [lowered] at hp1 hp2
        refine Skein.subset_saturation _ _ ⟨1, p 1 / 96, 4 * p 0, ?_, ?_⟩
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · have e : hillWave (1 / 96) (p 1 / 96) = hill (p 1 - 96 * k) := by
            have e96 : 96 * (p 1 / 96) = p 1 := by ring
            have h := hillWave_of_abs_le k (τ := p 1 / 96) (by rwa [e96])
            rwa [e96] at h
          rw [one_div] at e
          ext i
          fin_cases i <;>
            simp [crossingBands_one, verticalBand, spaceBand, verticalPlane, e, hp2]
          ring
    · refine Skein.subset_saturation _ _ ?_
      convert mem_bandSet_fingerBand hl hu using 1
      ext i
      fin_cases i <;> simp [hY, hz, Skein.hill_of_one_le (le_trans (by norm_num) hx)]

/-- The `0`-smoothing is the planar picture at height `0`. -/
theorem mem_zeroSmoothing_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ zeroSmoothing ↔ p 2 = 0 ∧ ZeroPicture (p 0) (p 1) :=
  Iff.rfl

/-- The `∞`-smoothing is the mirrored planar picture at height `0`. -/
theorem mem_inftySmoothing_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ inftySmoothing ↔ p 2 = 0 ∧ ZeroPicture (p 0) (-p 1) := by
  refine and_congr Iff.rfl ?_
  show |(|p 0 + p 1|) - smoothAbs (p 1 - p 0)| ≤ 1 / 2 ↔ _
  rw [ZeroPicture, show -p 1 - p 0 = -(p 0 + p 1) by ring, abs_neg,
    show p 0 + -p 1 = -(p 1 - p 0) by ring, smoothAbs_neg]

/-- The turned band shows the `0`-smoothing at every period. -/
theorem saturation_zeroBands :
    saturation turnLattice (bandSet zeroBands) = fullSet zeroSmoothing := by
  refine saturation_eq_fullSet ?_ ?_
  · rintro _ ⟨i, τ, t, ht, rfl⟩
    obtain ⟨hl, hu⟩ := lower_le_domainPoint (q := (τ, t)) ht
    simp only [zeroBands, spaceBand, turnedPlane, fingerPlane]
    generalize domainPoint (τ, t) = p at hl hu
    obtain ⟨X, v⟩ := p
    rcases shift_layout_cases hl with ⟨hv, e⟩ | ⟨hv, e⟩ | ⟨hv, hs⟩
    · rw [e]
      refine Or.inr ⟨by simp [layout]; linarith [le_abs_self v], by simp, X,
        by simpa [layout] using hl, by simpa [layout] using hu, by simp [layout]⟩
    · rw [e]
      refine Or.inr ⟨by simp [layout]; linarith [neg_abs_le v], by simp,
        X + 96 * ((-1 : ℤ) : ℝ), ?_, by simpa [layout] using hu, ?_⟩
      · rw [lower_add]
        simpa [layout] using hl
      · rw [fingerY_add]
        simp [layout]
    · obtain ⟨m, a, ha, -, e⟩ := exists_window_four hl (abs_lt.1 hv).2
      obtain ⟨hx, j, hj, hz⟩ := turn_slab hv ha
      simp only [layout, e]
      refine Or.inl ⟨by simpa using hx, m + j, ?_, ?_⟩
      · simpa [mul_add, ← sub_sub, add_sub_assoc] using
          (show |(turn (v, a)).2 + 96 * (m : ℝ) - 96 * ((m + j : ℤ) : ℝ)| ≤ 64 by
            push_cast; ring_nf; ring_nf at hj; exact hj)
      · rw [mem_zeroSmoothing_iff]
        refine ⟨by simp [lowered], ?_⟩
        convert hz using 1 <;> simp [lowered]
        ring
  · rintro p (⟨hx, k, hy, hp⟩ | ⟨hx, hz, X, hl, hu, hY⟩)
    · obtain ⟨hz, hpic⟩ := (mem_zeroSmoothing_iff _).1 hp
      simp [lowered] at hz hpic
      obtain ⟨v, a, j, hv, ha, he⟩ := exists_turn_eq hx hy hpic
      obtain ⟨X, hl, hY⟩ := exists_fingerY_eq (m := k) hv.le ha
      obtain ⟨⟨τ, t⟩, ht, hq⟩ := exists_domainPoint_eq hl (by linarith [(abs_lt.1 hv).2])
      refine ⟨!₂[0, 96 * (j : ℝ), 0], (mem_turnLattice_iff _).2 ⟨j, by simp⟩, 0, τ, t, ht, ?_⟩
      have e : shift (fingerPlane (τ, t)) = (p 0, p 1 + 96 * (j : ℝ)) := by
        simp only [fingerPlane, hq, layout, hY]
        rw [shift_window (m := k) (by rw [add_sub_cancel_left]; linarith), add_sub_cancel_left, he]
        refine Prod.ext ?_ ?_ <;> simp
        ring
      ext i
      fin_cases i <;> simp [zeroBands, spaceBand, turnedPlane, e, hz]
    · obtain ⟨⟨τ, t⟩, ht, hq⟩ := exists_domainPoint_eq hl hu
      rcases shift_layout_cases hl with ⟨-, e⟩ | ⟨-, e⟩ | ⟨hv, -⟩
      · refine Skein.subset_saturation _ _ ⟨0, τ, t, ht, ?_⟩
        ext i
        fin_cases i <;> simp [zeroBands, spaceBand, turnedPlane, fingerPlane, hq, e]
        all_goals simp [layout, hY, hz]
      · refine ⟨!₂[0, -96, 0], (mem_turnLattice_iff _).2 ⟨-1, by simp⟩, 0, τ, t, ht, ?_⟩
        ext i
        fin_cases i <;> simp [zeroBands, spaceBand, turnedPlane, fingerPlane, hq, e]
        all_goals simp [layout, hY, hz]
      · linarith

/-- The reflection of the second coordinate. -/
def mirrorY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, -p 1, p 2]

/-- The reflection is an involution. -/
theorem mirrorY_mirrorY (p : EuclideanSpace ℝ (Fin 3)) : mirrorY (mirrorY p) = p := by
  ext i
  fin_cases i <;> simp [mirrorY]

/-- The reflection turns lowering into raising. -/
theorem lowered_mirrorY (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    lowered (-k) (mirrorY p) = mirrorY (lowered k p) := by
  ext i
  fin_cases i <;> simp [lowered, mirrorY]
  ring

/-- The mirrored band is the reflection of the turned band. -/
theorem inftyBands_eq (i : Fin 1) (q : ℝ × ℝ) : inftyBands i q = mirrorY (zeroBands i q) := by
  ext k
  fin_cases k <;> simp [inftyBands, zeroBands, spaceBand, mirroredPlane, mirrorY]

/-- The reflection carries the set of the `0`-smoothing into that of the `∞`-smoothing. -/
theorem mirrorY_mem_fullSet {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ fullSet zeroSmoothing) :
    mirrorY p ∈ fullSet inftySmoothing := by
  rcases h with ⟨hx, k, hy, hp⟩ | ⟨hx, hz, X, hl, hu, hY⟩
  · refine Or.inl ⟨by simpa [mirrorY] using hx, -k, ?_, ?_⟩
    · rw [← abs_neg]
      simpa [mirrorY, neg_add_eq_sub, add_comm] using hy
    · rw [lowered_mirrorY, mem_inftySmoothing_iff]
      rw [mem_zeroSmoothing_iff] at hp
      simpa [mirrorY] using hp
  · refine Or.inr ⟨by simpa [mirrorY] using hx, by simpa [mirrorY] using hz, -X,
      by simpa [mirrorY, lower_neg] using hl, by simpa [mirrorY] using hu,
      by simp [mirrorY, fingerY_neg, hY]⟩

/-- The reflection carries the set of the `∞`-smoothing into that of the `0`-smoothing. -/
theorem mirrorY_mem_fullSet_zero {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ fullSet inftySmoothing) :
    mirrorY p ∈ fullSet zeroSmoothing := by
  rcases h with ⟨hx, k, hy, hp⟩ | ⟨hx, hz, X, hl, hu, hY⟩
  · refine Or.inl ⟨by simpa [mirrorY] using hx, -k, ?_, ?_⟩
    · rw [← abs_neg]
      simpa [mirrorY, neg_add_eq_sub, add_comm] using hy
    · rw [lowered_mirrorY, mem_zeroSmoothing_iff]
      rw [mem_inftySmoothing_iff] at hp
      simpa [mirrorY] using hp
  · refine Or.inr ⟨by simpa [mirrorY] using hx, by simpa [mirrorY] using hz, -X,
      by simpa [mirrorY, lower_neg] using hl, by simpa [mirrorY] using hu,
      by simp [mirrorY, fingerY_neg, hY]⟩

/-- The reflection is additive. -/
theorem mirrorY_add (p γ : EuclideanSpace ℝ (Fin 3)) : mirrorY (p + γ) = mirrorY p + mirrorY γ := by
  ext i
  fin_cases i <;> simp [mirrorY]
  ring

/-- The reflection preserves the deck translations. -/
theorem mirrorY_mem_turnLattice {γ : EuclideanSpace ℝ (Fin 3)} (h : γ ∈ turnLattice) :
    mirrorY γ ∈ turnLattice := by
  obtain ⟨k, h0, h1, h2⟩ := (mem_turnLattice_iff γ).1 h
  exact (mem_turnLattice_iff _).2 ⟨-k, by simp [mirrorY, h0, h1, h2]⟩

/-- The mirrored band shows the `∞`-smoothing at every period. -/
theorem saturation_inftyBands :
    saturation turnLattice (bandSet inftyBands) = fullSet inftySmoothing := by
  refine saturation_eq_fullSet ?_ ?_
  · rintro _ ⟨i, τ, t, ht, rfl⟩
    rw [inftyBands_eq]
    refine mirrorY_mem_fullSet ?_
    rw [← saturation_zeroBands]
    exact Skein.subset_saturation _ _ ⟨i, τ, t, ht, rfl⟩
  · intro p hp
    have h := mirrorY_mem_fullSet_zero hp
    rw [← saturation_zeroBands] at h
    obtain ⟨γ, hγ, i, τ, t, ht, he⟩ := h
    refine ⟨mirrorY γ, mirrorY_mem_turnLattice hγ, i, τ, t, ht, ?_⟩
    rw [inftyBands_eq, he, mirrorY_add, mirrorY_mirrorY]

/-! ### Inside and outside the cube -/

/-- In the cube the set showing a picture is the picture. -/
theorem fullSet_inter_standardBall (pic : Set (EuclideanSpace ℝ (Fin 3))) :
    fullSet pic ∩ standardBall = pic ∩ standardBall := by
  ext p
  constructor
  · rintro ⟨⟨hx, k, hy, hp⟩ | ⟨hx, -⟩, hC⟩
    · have hC' := (Skein.mem_standardBall_iff p).1 hC
      rw [abs_le] at hy
      have h1 := abs_le.1 hC'.2.1
      have a1 : ((k : ℤ) : ℝ) < 1 := by linarith
      have a2 : -1 < ((k : ℤ) : ℝ) := by linarith
      have a1' : k < 1 := by exact_mod_cast a1
      have a2' : -1 < k := by exact_mod_cast a2
      obtain rfl : k = 0 := by omega
      refine ⟨?_, hC⟩
      convert hp
      ext i
      fin_cases i <;> simp [lowered]
    · have hC' := ((Skein.mem_standardBall_iff p).1 hC).1
      linarith
  · rintro ⟨hp, hC⟩
    obtain ⟨h0, h1, -⟩ := (Skein.mem_standardBall_iff p).1 hC
    refine ⟨Or.inl ⟨by linarith, 0, by push_cast; rw [mul_zero, sub_zero]; linarith, ?_⟩, hC⟩
    convert hp
    ext i
    fin_cases i <;> simp [lowered]

/-- The two axes of the plane, thickened to half-width `1/4`. -/
def Cross (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p 2 = 0 ∧ (|p 1| ≤ 1 / 4 ∨ |p 0| ≤ 1 / 4)

/-- Outside the cube the crossing is the two thickened axes. -/
theorem crossingTangle_iff_cross {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ standardBall) :
    p ∈ crossingTangle ↔ Cross p := by
  rw [Skein.mem_standardBall_iff] at h
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨?_, Or.inl h1⟩
      by_contra hz
      rw [h2, Skein.hill_eq_zero_iff, not_le] at hz
      refine h ⟨by linarith, by linarith, ?_⟩
      rw [h2, abs_of_nonneg (Skein.hill_nonneg _)]
      linarith [Skein.hill_le_one (p 0)]
    · refine ⟨?_, Or.inr h1⟩
      by_contra hz
      rw [h2, neg_eq_zero, Skein.hill_eq_zero_iff, not_le] at hz
      refine h ⟨by linarith, by linarith, ?_⟩
      rw [h2, abs_neg, abs_of_nonneg (Skein.hill_nonneg _)]
      linarith [Skein.hill_le_one (p 1)]
  · rintro ⟨hz, hc⟩
    have hbig : 3 < |p 0| ∨ 3 < |p 1| := by
      by_contra hn
      simp only [not_or, not_lt] at hn
      exact h ⟨hn.1, hn.2, by rw [hz, abs_zero]; norm_num⟩
    rcases hc with hc | hc
    · refine Or.inl ⟨hc, ?_⟩
      rw [hz, Skein.hill_of_one_le]
      rcases hbig with hb | hb <;> linarith
    · refine Or.inr ⟨hc, ?_⟩
      rw [hz, Skein.hill_of_one_le, neg_zero]
      rcases hbig with hb | hb <;> linarith

/-- Far out the planar picture of the `0`-smoothing is the two thickened axes. -/
theorem zeroPicture_iff_cross {x y : ℝ} (h : 3 < |x| ∨ 3 < |y|) :
    ZeroPicture x y ↔ |y| ≤ 1 / 4 ∨ |x| ≤ 1 / 4 := by
  have e : |(|y - x|) - (|x + y|)| = 2 * min |x| |y| := by
    rcases abs_cases x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
      rcases abs_cases y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
      rcases abs_cases (y - x) with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;>
      rcases abs_cases (x + y) with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
      rcases min_choice |x| |y| with hm | hm <;>
      rcases abs_cases (|y - x| - |x + y|) with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
      linarith [min_le_left |x| |y|, min_le_right |x| |y|]
  have h2 : (|y| ≤ 1 / 4 ∨ |x| ≤ 1 / 4) ↔ 2 * min |x| |y| ≤ 1 / 2 := by
    rw [or_comm, ← min_le_iff]
    constructor <;> intro <;> linarith
  rw [h2, ← e, ZeroPicture]
  rcases le_or_gt (3 / 2) |x + y| with hu | hu
  · rw [smoothAbs_eq_abs_of_le hu]
  · have s1 := one_le_smoothAbs (x + y)
    have s2 := smoothAbs_le (x + y)
    have hd : 9 / 2 < |y - x| := by
      rw [abs_lt] at hu
      rcases h with h | h <;> rw [lt_abs] at h ⊢ <;> rcases h with h | h
      · right; linarith
      · left; linarith
      · left; linarith
      · right; linarith
    constructor <;> intro hh <;> rw [abs_le] at hh <;> linarith

/-- Outside the cube both smoothings are the two thickened axes. -/
theorem smoothing_iff_cross {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ standardBall) :
    (p ∈ zeroSmoothing ↔ Cross p) ∧ (p ∈ inftySmoothing ↔ Cross p) := by
  rw [Skein.mem_standardBall_iff] at h
  have hbig : p 2 = 0 → 3 < |p 0| ∨ 3 < |p 1| := fun hz => by
    by_contra hn
    simp only [not_or, not_lt] at hn
    exact h ⟨hn.1, hn.2, by rw [hz, abs_zero]; norm_num⟩
  constructor
  · rw [mem_zeroSmoothing_iff, Cross]
    exact and_congr_right fun hz => zeroPicture_iff_cross (hbig hz)
  · rw [mem_inftySmoothing_iff, Cross]
    exact and_congr_right fun hz => by
      simpa using zeroPicture_iff_cross (x := p 0) (y := -p 1) (by simpa using hbig hz)

/-- Pictures agreeing outside the cube give sets agreeing outside its translates. -/
theorem fullSet_diff_eq {pic pic' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p, p ∉ standardBall → (p ∈ pic ↔ p ∈ pic')) :
    fullSet pic \ saturation turnLattice standardBall =
      fullSet pic' \ saturation turnLattice standardBall := by
  ext p
  have key : p ∉ saturation turnLattice standardBall → ∀ k, lowered k p ∉ standardBall := by
    intro hp k hk
    refine hp ⟨!₂[0, -(96 * (k : ℝ)), 0], (mem_turnLattice_iff _).2 ⟨-k, by simp⟩, ?_⟩
    convert hk using 1
    ext i
    fin_cases i <;> simp [lowered]
    ring
  constructor <;> rintro ⟨⟨hx, k, hy, hp⟩ | hf, hC⟩
  · exact ⟨Or.inl ⟨hx, k, hy, (h _ (key hC k)).1 hp⟩, hC⟩
  · exact ⟨Or.inr hf, hC⟩
  · exact ⟨Or.inl ⟨hx, k, hy, (h _ (key hC k)).2 hp⟩, hC⟩
  · exact ⟨Or.inr hf, hC⟩

/-! ### The links -/

/-- The two rings, one with a finger over the other. -/
def crossingLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_polar.link isBandFamilyMod_crossingBands

/-- The knot agreeing with `crossingLink` outside the cube and showing the `0`-smoothing inside. -/
def zeroLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_polar.link isBandFamilyMod_zeroBands

/-- The knot agreeing with `crossingLink` outside the cube and showing the `∞`-smoothing inside. -/
def inftyLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_polar.link isBandFamilyMod_inftyBands

/-- The covering is an oriented coordinate ball. -/
theorem isOrientedBall_polar :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) polar := by
  have h := isLatticeCover_polar.isOrientedBall preserves_polar 0 (l := 1) one_pos
    polar_lattice_coord_lt
  have e : (fun p : EuclideanSpace ℝ (Fin 3) => polar (0 + (1 : ℝ) • p)) = polar := by
    funext p
    rw [one_smul, zero_add]
  rwa [e] at h

/-- In the cube the rings show the standard crossing. -/
theorem crossingLink_inter :
    (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
      polar '' (crossingTangle ∩ standardBall) := by
  rw [crossingLink, isLatticeCover_polar.coe_link, isLatticeCover_polar.image_inter_image,
    saturation_crossingBands, fullSet_inter_standardBall]

/-- In the cube the first knot shows the `0`-smoothing. -/
theorem zeroLink_inter :
    (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
      polar '' (zeroSmoothing ∩ standardBall) := by
  rw [zeroLink, isLatticeCover_polar.coe_link, isLatticeCover_polar.image_inter_image,
    saturation_zeroBands, fullSet_inter_standardBall]

/-- In the cube the second knot shows the `∞`-smoothing. -/
theorem inftyLink_inter :
    (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
      polar '' (inftySmoothing ∩ standardBall) := by
  rw [inftyLink, isLatticeCover_polar.coe_link, isLatticeCover_polar.image_inter_image,
    saturation_inftyBands, fullSet_inter_standardBall]

/-- Outside the cube the rings and the first knot agree. -/
theorem crossingLink_diff_eq_zeroLink :
    (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall =
      (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall := by
  rw [crossingLink, zeroLink, isLatticeCover_polar.coe_link, isLatticeCover_polar.coe_link]
  refine isLatticeCover_polar.image_diff_image_eq ?_
  rw [saturation_crossingBands, saturation_zeroBands]
  exact fullSet_diff_eq fun p hp =>
    (crossingTangle_iff_cross hp).trans (smoothing_iff_cross hp).1.symm

/-- Outside the cube the rings and the second knot agree. -/
theorem crossingLink_diff_eq_inftyLink :
    (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall =
      (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall := by
  rw [crossingLink, inftyLink, isLatticeCover_polar.coe_link, isLatticeCover_polar.coe_link]
  refine isLatticeCover_polar.image_diff_image_eq ?_
  rw [saturation_crossingBands, saturation_inftyBands]
  exact fullSet_diff_eq fun p hp =>
    (crossingTangle_iff_cross hp).trans (smoothing_iff_cross hp).2.symm

/-- The lower strip of the crossing is a lengthwise piece of the second ring. -/
theorem exists_bands_crossStrip_under :
    ∃ b : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
      (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
      Skein.IsCrossStrip b polar Skein.underStrip := by
  refine ⟨fun i p => polar (crossingBands i p),
    isLatticeCover_polar.isBandFamily isBandFamilyMod_crossingBands,
    (Skein.bandSet_comp polar _).symm, 1, 0, 1 / 96, 1, by norm_num, by norm_num,
    fun t ht s hs => ?_⟩
  refine congrArg polar ?_
  have e : 96 * (1 / 96 * t) = t := by ring
  have h : hillWave (1 / 96) (1 / 96 * t) = hill t := by
    have h' := hillWave_of_abs_le 0 (τ := 1 / 96 * t) (by
      rw [e, abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2])
    rwa [e, Int.cast_zero, mul_zero, sub_zero] at h'
  ext i
  fin_cases i <;>
    simp [crossingBands_one, verticalBand, spaceBand, verticalPlane, Skein.underStrip]
  · simpa using h

/-- The crossing link has two components. -/
theorem numComponents_crossingLink : crossingLink.numComponentsB = 2 :=
  FramedLink.numComponents_eq (isLatticeCover_polar.isBandFamily isBandFamilyMod_crossingBands)
    (Skein.bandSet_comp polar _).symm

/-- The first smoothing is a knot. -/
theorem numComponents_zeroLink : zeroLink.numComponentsB = 1 :=
  FramedLink.numComponents_eq (isLatticeCover_polar.isBandFamily isBandFamilyMod_zeroBands)
    (Skein.bandSet_comp polar _).symm

/-- The second smoothing is a knot. -/
theorem numComponents_inftyLink : inftyLink.numComponentsB = 1 :=
  FramedLink.numComponents_eq (isLatticeCover_polar.isBandFamily isBandFamilyMod_inftyBands)
    (Skein.bandSet_comp polar _).symm

/-- A knot made of one horizontal band has self-linking number `0`. -/
theorem selfLinking_of_planar
    {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : Skein.IsBandFamilyMod turnLattice b)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = polar '' bandSet b)
    (hz : ∀ i q, b i q 2 = 0) : L.selfLinking = 0 := by
  have h := L.selfLinking_eq (isLatticeCover_polar.isBandFamily hb)
    (hL.trans (Skein.bandSet_comp polar _).symm) (z := 0) ?_
  · simpa using h
  rw [Skein.totalLinkingIntegral]
  simp only [Finset.univ_unique, Finset.sum_singleton, Int.cast_zero, mul_zero]
  refine GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => ?_) (fun s => ?_) <;>
    simp [Skein.edgeCurve, Knot.coords3_apply, polar_apply_two, hz]

/-- The first knot has self-linking number `0`. -/
theorem selfLinking_zeroLink : zeroLink.selfLinking = 0 :=
  selfLinking_of_planar isBandFamilyMod_zeroBands rfl fun i q => by simp [zeroBands, spaceBand]

/-- The second knot has self-linking number `0`. -/
theorem selfLinking_inftyLink : inftyLink.selfLinking = 0 :=
  selfLinking_of_planar isBandFamilyMod_inftyBands rfl fun i q => by simp [inftyBands, spaceBand]

/-- The counts of components and the self-linking numbers of the three links fit no crossing. -/
theorem selfLinking_cases_false :
    ¬ ((zeroLink.numComponentsB + 1 = crossingLink.numComponentsB ∧
          inftyLink.numComponentsB + 1 = crossingLink.numComponentsB ∧
          zeroLink.selfLinking = crossingLink.selfLinking - 1 ∧
          inftyLink.selfLinking = crossingLink.selfLinking + 1) ∨
        (zeroLink.numComponentsB = crossingLink.numComponentsB + 1 ∧
          inftyLink.numComponentsB = crossingLink.numComponentsB ∧
          zeroLink.selfLinking = crossingLink.selfLinking - 1 ∧
          inftyLink.selfLinking = crossingLink.selfLinking - 1) ∨
        (zeroLink.numComponentsB = crossingLink.numComponentsB ∧
          inftyLink.numComponentsB = crossingLink.numComponentsB + 1 ∧
          zeroLink.selfLinking = crossingLink.selfLinking + 1 ∧
          inftyLink.selfLinking = crossingLink.selfLinking + 1)) := by
  rw [numComponents_crossingLink, numComponents_zeroLink, numComponents_inftyLink,
    selfLinking_zeroLink, selfLinking_inftyLink]
  rintro (⟨-, -, h0, hi⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · have : (2 : ZMod 4) = 0 := by linear_combination h0 - hi
    exact absurd this (by decide)
  · omega
  · omega

end FurtherTheory.SkeinFinger
