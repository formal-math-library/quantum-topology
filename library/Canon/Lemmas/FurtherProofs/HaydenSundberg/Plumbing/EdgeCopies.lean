/-
The compressed sheets of the plumbing model and the tubes of its two discs.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.EdgePush
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Surgeries
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Tubes

/-!
# The two compressed sheets and the tubes

Compressed along a thin tube about one of its two discs the sheet keeps a part of the band, between
the copies of the disc and the edges.  When the copies are pushed to the edges this becomes the
compression at the full width.

## Main definitions

* `IsLate H`: the homeomorphism `H` rests outside a compact set of late times.

## Main results

* `exists_homeomorph_firstSurgery`, `exists_homeomorph_secondSurgery`: the two compressions.
-/

open Set Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The homeomorphism `H` moves only points of a compact set at positive times. -/
def IsLate (H : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ) : Prop :=
  ∃ K : Set (ℂ × ℝ × ℝ), IsCompact K ∧ K ⊆ {p | 0 < p.2.2} ∧ ∀ p ∉ K, H p = p

namespace IsLate

variable {H H' : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ}

theorem symm (h : IsLate H) : IsLate H.symm := by
  obtain ⟨K, hK, hK', h⟩ := h
  exact ⟨K, hK, hK', fun p hp => H.symm_apply_eq.2 (h p hp).symm⟩

theorem trans (h : IsLate H) (h' : IsLate H') : IsLate (H.trans H') := by
  obtain ⟨K, hK, hK0, h⟩ := h
  obtain ⟨K', hK', hK0', h'⟩ := h'
  refine ⟨K ∪ K', hK.union hK', union_subset hK0 hK0', fun p hp => ?_⟩
  rw [Homeomorph.trans_apply, h p fun h => hp (.inl h), h' p fun h => hp (.inr h)]

end IsLate

section General

variable (τ : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ) {h : ℂ × ℝ → ℝ}

/-- The place of a point of the disc or of a parallel copy. -/
def tubePlace (z : ℝ × ℝ) (u : ℝ) : ℂ × ℝ := ((τ (z, u, 0)).1, (τ (z, u, 0)).2.1)

/-- The coordinates of a tube straightened in the direction of time. -/
def timeFrame (hh : Continuous h) (h1 : ∀ z u, (τ (z, u, 0)).2.2 = 1 + h (tubePlace τ z u))
    (h2 : ∀ P : ℂ × ℝ, (τ.symm (P.1, P.2, 1 + h P)).2.2 = 0) :
    (ℝ × ℝ) × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun p := ((tubePlace τ p.1 p.2.1).1, (tubePlace τ p.1 p.2.1).2,
    1 + h (tubePlace τ p.1 p.2.1) + p.2.2)
  invFun q := ((τ.symm (q.1, q.2.1, 1 + h (q.1, q.2.1))).1,
    (τ.symm (q.1, q.2.1, 1 + h (q.1, q.2.1))).2.1, q.2.2 - (1 + h (q.1, q.2.1)))
  left_inv p := by
    have h3 : ((tubePlace τ p.1 p.2.1).1, (tubePlace τ p.1 p.2.1).2,
        1 + h (tubePlace τ p.1 p.2.1)) = τ (p.1, p.2.1, 0) := by
      rw [← h1]
      rfl
    simp [h3]
  right_inv q := by
    have h3 : ((τ.symm (q.1, q.2.1, 1 + h (q.1, q.2.1))).1,
        (τ.symm (q.1, q.2.1, 1 + h (q.1, q.2.1))).2.1, (0 : ℝ)) =
          τ.symm (q.1, q.2.1, 1 + h (q.1, q.2.1)) := by
      rw [← h2 (q.1, q.2.1)]
    simp [tubePlace, h3]
  continuous_toFun := by
    unfold tubePlace
    fun_prop
  continuous_invFun := by fun_prop

variable {τ}

/-- The copies of a disc are pushed to the edges of its band, if the rest `B` of the sheet stays
away from the disc. -/
private theorem exists_homeomorph_surgery (hh : Continuous h)
    (h1 : ∀ z u, (τ (z, u, 0)).2.2 = 1 + h (tubePlace τ z u))
    (h2 : ∀ P : ℂ × ℝ, (τ.symm (P.1, P.2, 1 + h P)).2.2 = 0) {c : ℂ × ℝ → ℝ} {B s : Set (ℂ × ℝ)}
    {ε w η : ℝ} (hε : 0 < ε) (hw : ε < w) (hη : 0 < η)
    (hS : sheet = {p | (p.1, p.2.1) ∈ knot ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} ∪
      {p | (h (p.1, p.2.1) = 0 ∧ |c (p.1, p.2.1)| ≤ 1 ∨ (p.1, p.2.1) ∈ B) ∧ p.2.2 = 1})
    (hsB : s ⊆ B) (hBs : ∀ P ∈ B, P ∈ s ∨ h P = 0 ∧ |c P| ≤ 1)
    (hin : ∀ P ∈ knot ∪ s, h P = 0 → 1 ≤ |c P|) (hc : ∀ z u, |c (tubePlace τ z u)| = |u| / w)
    (h0 : ∀ z u, h (tubePlace τ z u) = 0 ↔ ‖z‖ = 1)
    (h0' : ∀ z u, 0 ≤ h (tubePlace τ z u) ↔ ‖z‖ ≤ 1)
    (hlow : ∀ z u, ‖z‖ ≤ 1 + η → η < 1 + h (tubePlace τ z u))
    (hnear : ∀ z u, ‖z‖ < 1 + η → |u| < w + η → tubePlace τ z u ∈ knot ∪ B →
      h (tubePlace τ z u) < η → h (tubePlace τ z u) = 0) :
    ∃ H, IsLate H ∧ H '' compress sheet τ ε = surgery s c h := by
  have hw0 : 0 < w := hε.trans hw
  set f := timeFrame τ hh h1 h2
  have hf : ∀ p : (ℝ × ℝ) × ℝ × ℝ, f p = ((tubePlace τ p.1 p.2.1).1, (tubePlace τ p.1 p.2.1).2,
    1 + h (tubePlace τ p.1 p.2.1) + p.2.2) := fun p => rfl
  have hfτ : ∀ p : (ℝ × ℝ) × ℝ × ℝ, p.2.2 = 0 → τ p = f p := fun p hp => by
    rw [hf, ← h1, hp, add_zero, show p = (p.1, p.2.1, 0) by rw [← hp]]
    rfl
  have hcomp : compress sheet τ ε = compress sheet f ε := by
    have h3 : ∀ A : Set ((ℝ × ℝ) × ℝ × ℝ), A ⊆ {p | p.2.2 = 0} → τ '' A = f '' A := fun A hA =>
      image_congr fun p hp => hfτ p (hA hp)
    rw [compress, compress, rimStrip, rimStrip, parallelDiscs, parallelDiscs,
      h3 _ fun p hp => hp.2.2, h3 _ fun p hp => hp.2.2]
  obtain ⟨H, hH, hH'⟩ := exists_homeomorph_compress_edge (F := sheet) f hε hw hη
    (fun p a1 a2 a3 hp => by
      have a4 := abs_lt.1 a3
      rw [hS] at hp
      rcases hp with ⟨hP, h3, h4⟩ | ⟨hP, h3⟩
      · have h5 : 1 + h (tubePlace τ p.1 p.2.1) + p.2.2 ≤ 1 := h4
        have h6 := hnear _ _ a1 a2 (.inl hP) (by linarith)
        refine ⟨(h0 _ _).1 h6, fun h7 => ?_⟩
        have h8 := hin _ (.inl hP) h6
        change 1 ≤ |c (tubePlace τ p.1 p.2.1)| at h8
        rw [hc, one_le_div hw0] at h8
        exact absurd h7 h8.not_gt
      · have h5 : 1 + h (tubePlace τ p.1 p.2.1) + p.2.2 = 1 := h3
        have h6 : h (tubePlace τ p.1 p.2.1) = 0 :=
          hP.elim (fun h => h.1) fun hP => hnear _ _ a1 a2 (.inr hP) (by linarith)
        exact ⟨(h0 _ _).1 h6, fun _ => by linarith⟩)
    (fun p a1 a2 a3 => by
      have h3 := (h0 p.1 p.2.1).2 a1
      rw [hS]
      refine .inr ⟨.inl ⟨h3, ?_⟩, ?_⟩
      · change |c (tubePlace τ p.1 p.2.1)| ≤ 1
        rw [hc]
        exact (div_le_one hw0).2 a2
      · change 1 + h (tubePlace τ p.1 p.2.1) + p.2.2 = 1
        rw [h3, a3, add_zero, add_zero])
  refine ⟨H, ⟨f '' closedBall 0 (1 + η) ×ˢ (Icc (-(w + η)) (w + η) ×ˢ Icc (-η) η), ?_, ?_,
    fun p hp => ?_⟩, ?_⟩
  · exact ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)).image f.continuous
  · rintro _ ⟨p, ⟨a1, -, a3⟩, rfl⟩
    have := hlow p.1 p.2.1 (mem_closedBall_zero_iff.1 a1)
    change 0 < 1 + h (tubePlace τ p.1 p.2.1) + p.2.2
    linarith [a3.1]
  · obtain ⟨p, rfl⟩ := f.surjective p
    by_contra hn
    obtain ⟨a1, a2, a3⟩ := hH' p hn
    exact hp (mem_image_of_mem f ⟨mem_closedBall_zero_iff.2 a1.le, abs_le.1 a2.le, abs_le.1 a3.le⟩)
  · rw [hcomp, hH]
    ext q
    obtain ⟨p, rfl⟩ := f.surjective q
    have hP : ((f p).1, (f p).2.1) = tubePlace τ p.1 p.2.1 := rfl
    have ht : (f p).2.2 = 1 + h (tubePlace τ p.1 p.2.1) + p.2.2 := rfl
    rw [mem_compress_iff, hS, surgery]
    simp only [mem_union, mem_ofPred_eq, hP, ht, hc, ← h0 p.1 p.2.1, ← h0' p.1 p.2.1,
      div_le_one hw0, div_eq_one_iff_eq hw0.ne']
    have h3 : tubePlace τ p.1 p.2.1 ∈ knot ∪ s → h (tubePlace τ p.1 p.2.1) = 0 → w ≤ |p.2.1| :=
      fun hP h => by
        have := hin _ hP h
        rwa [hc, one_le_div hw0] at this
    have h4 := hsB (a := tubePlace τ p.1 p.2.1)
    have h5 := hBs (tubePlace τ p.1 p.2.1)
    rw [hc, div_le_one hw0] at h5
    generalize tubePlace τ p.1 p.2.1 = P at *
    constructor
    · rintro (⟨⟨h6, h7⟩ | ⟨h6, h7⟩, h8⟩ | ⟨h6, h7, h8⟩)
      · exact .inl (.inl ⟨h6, h7⟩)
      · have h9 : P ∈ s ∨ h P = 0 ∧ |p.2.1| ≤ w := h6.elim .inr h5
        rcases h9 with h9 | ⟨h9, h10⟩
        · exact .inl (.inr ⟨h9, h7⟩)
        · refine .inr ⟨h10.antisymm ?_, h9.ge, by linarith⟩
          by_contra hn
          exact h8 ⟨h9, not_le.1 hn, by linarith⟩
      · exact .inr ⟨h7, h6, by linarith⟩
    · rintro ((⟨h6, h7⟩ | ⟨h6, h7⟩) | ⟨h6, h7, h8⟩)
      · exact .inl ⟨.inl ⟨h6, h7⟩, fun h => (h3 (.inl h6) h.1).not_gt h.2.1⟩
      · exact .inl ⟨.inr ⟨.inr (h4 h6), h7⟩, fun h => (h3 (.inr h6) h.1).not_gt h.2.1⟩
      · exact .inr ⟨h7, h6, by linarith⟩

end General

/-- A place is not farther from the axis than its two coordinates in the first rectangle. -/
private theorem abs_im_le (P : ℂ × ℝ) : |P.1.im| ≤ |(firstCoord P).re| + |(firstCoord P).im| :=
  (Complex.abs_im_le_norm _).trans ((norm_firstCoord P).symm.trans_le
    (Complex.norm_le_abs_re_add_abs_im _))

/-- The two sides of the first rectangle, its ends, and its inside. -/
private theorem of_firstDepth_eq_zero {P : ℂ × ℝ} (h : firstDepth P = 0) :
    |(firstCoord P).re| ≤ 2 ∧ (P.2 = 0 ∨ P.2 = 3 ∨ |(firstCoord P).re| = 2) := by
  have h1 := min_le_right (min (P.2 * (3 - P.2)) (3 / 4)) (2 - |(firstCoord P).re|)
  rw [firstDepth] at h
  rw [h] at h1
  refine ⟨by linarith, ?_⟩
  rcases min_choice (min (P.2 * (3 - P.2)) (3 / 4)) (2 - |(firstCoord P).re|) with h2 | h2
  · rcases min_choice (P.2 * (3 - P.2)) (3 / 4) with h3 | h3
    · rw [h2, h3] at h
      rcases mul_eq_zero.1 h with h | h
      exacts [.inl h, .inr (.inl (by linarith))]
    · rw [h2, h3] at h
      norm_num at h
  · exact .inr (.inr (by linarith))

/-- The ends of the second rectangle and its sides. -/
private theorem of_secondDepth_eq_zero {P : ℂ × ℝ} (h : secondDepth P = 0) :
    P.2 = 0 ∨ P.2 = 2 ∨ |P.1.im| = 4 := by
  rw [secondDepth] at h
  rcases min_choice (P.2 * (2 - P.2)) (4 - |P.1.im|) with h2 | h2
  · rw [h2] at h
    rcases mul_eq_zero.1 h with h | h
    exacts [.inl h, .inr (.inl (by linarith))]
  · exact .inr (.inr (by linarith))

/-- The bottom of the second band runs through the end of the first rectangle, and its top is far
from the first disc. -/
private theorem firstDepth_of_eq {P : ℂ × ℝ} (h : |P.1.re| ≤ 1) :
    (P.2 = 0 → firstDepth P = 0) ∧ (P.2 = 2 → firstDepth P = 3 / 4) := by
  constructor
  · intro h0
    rw [firstDepth, firstCoord_of_le (h0.trans_le (by norm_num)), h0, zero_mul,
      min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4), min_eq_left (by linarith)]
  · intro h0
    rw [firstDepth, firstCoord_of_ge (by linarith), h0,
      min_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 2 * (3 - 2)), min_eq_left (by linarith)]

/-- The depth of a rectangle in the coordinates of the square. -/
private theorem min_iff_norm {x a A C : ℝ} (hA : 0 ≤ A ↔ |a| ≤ 1) (hA' : A = 0 ↔ |a| = 1)
    (hC : 0 ≤ C ↔ |x| ≤ 1) (hC' : C = 0 ↔ |x| = 1) :
    (min A C = 0 ↔ ‖(x, a)‖ = 1) ∧ (0 ≤ min A C ↔ ‖(x, a)‖ ≤ 1) := by
  have h : 0 ≤ min A C ↔ ‖(x, a)‖ ≤ 1 := by
    rw [le_min_iff, Prod.norm_def, max_le_iff, and_comm, hA, hC]
    rfl
  refine ⟨?_, h⟩
  constructor
  · intro h0
    have h1 := h.1 h0.ge
    refine h1.antisymm ?_
    rcases min_choice A C with h2 | h2
    · exact (hA'.1 (h2 ▸ h0)).ge.trans (norm_snd_le (x, a))
    · exact (hC'.1 (h2 ▸ h0)).ge.trans (norm_fst_le (x, a))
  · intro h0
    refine le_antisymm ?_ (h.2 h0.le)
    rw [Prod.norm_def] at h0
    rcases max_choice ‖x‖ ‖a‖ with h2 | h2
    · exact (min_le_right _ _).trans (hC'.2 (h2.symm.trans h0)).le
    · exact (min_le_left _ _).trans (hA'.2 (h2.symm.trans h0)).le

/-- **The first compressed sheet** is the sheet compressed in a thin tube about the first disc. -/
theorem exists_homeomorph_firstSurgery {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ H, IsLate H ∧ H '' compress sheet firstTube ε = firstSurgery := by
  have hp : ∀ x a u, ∃ k, k = 1 + (a + max 0 a) ∧
      tubePlace firstTube (x, a) u = ((turn k : ℂ) * (⟨2 * x, 4 * u⟩ : ℂ), k) := fun x a u => by
    refine ⟨_, rfl, ?_⟩
    have h : 1 + (a + max 0 a) + 0 = 1 + (a + max 0 a) := add_zero _
    rw [← h]
    rfl
  have hd : ∀ x a u, (firstDepth (tubePlace firstTube (x, a) u) = 0 ↔ ‖(x, a)‖ = 1) ∧
      (0 ≤ firstDepth (tubePlace firstTube (x, a) u) ↔ ‖(x, a)‖ ≤ 1) := fun x a u => by
    obtain ⟨k, hk, hk'⟩ := hp x a u
    have h1 : (0 ≤ k * (3 - k) ↔ |a| ≤ 1) ∧ (k * (3 - k) = 0 ↔ |a| = 1) := by
      rcases le_total a 0 with h | h
      · rw [hk, max_eq_left h, add_zero, abs_of_nonpos h,
          mul_nonneg_iff_of_pos_right (by linarith), mul_eq_zero_iff_right (by linarith)]
        constructor <;> constructor <;> intro h1 <;> linarith
      · rw [hk, max_eq_right h, abs_of_nonneg h, mul_nonneg_iff_of_pos_left (by linarith),
          mul_eq_zero_iff_left (by linarith)]
        constructor <;> constructor <;> intro h1 <;> linarith
    have h2 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos two_pos]
    rw [hk', firstDepth_turn_mul]
    refine min_iff_norm ?_ ?_ ?_ ?_
    · rw [le_min_iff, h1.1]
      exact and_iff_left (by norm_num)
    · rw [← h1.2]
      constructor <;> intro h3
      · rcases min_choice (k * (3 - k)) (3 / 4) with h4 | h4
        · exact h4 ▸ h3
        · norm_num [h4] at h3
      · rw [h3]
        norm_num
    · change 0 ≤ 2 - |2 * x| ↔ _
      rw [h2]
      constructor <;> intro h3 <;> linarith
    · change 2 - |2 * x| = 0 ↔ _
      rw [h2]
      constructor <;> intro h3 <;> linarith
  refine exists_homeomorph_surgery (η := 1 / 16) continuous_firstDepth (fun z u => ?_) (fun P => ?_)
    hε hε' (by norm_num) rfl (B := secondBand) (fun P h => h.1) (fun P hP => ?_) (fun P hP h => ?_)
    (fun z u => ?_) (fun z u => ?_) (fun z u => ?_) (fun z u hz => ?_) fun z u hz hu hP h => ?_
  · exact sub_zero _
  · exact sub_self _
  · by_cases h : P.2 = 0 → 1 ≤ |P.1.im|
    · exact .inl ⟨hP, h⟩
    · rw [not_forall, exists_prop, not_le] at h
      refine .inr ⟨(firstDepth_of_eq hP.2).1 h.1, ?_⟩
      rw [firstCoord_of_le (h.1.trans_le (by norm_num))]
      exact h.2.le
  · have key : secondDepth P = 0 → |P.1.re| ≤ 1 → (P.2 = 0 → 1 ≤ |P.1.im|) →
        1 ≤ |(firstCoord P).im| := fun h1 h2 h3 => by
      rcases of_secondDepth_eq_zero h1 with h4 | h4 | h4
      · rw [firstCoord_of_le (h4.trans_le (by norm_num))]
        exact h3 h4
      · rw [(firstDepth_of_eq h2).2 h4] at h
        norm_num at h
      · linarith [abs_im_le P, (of_firstDepth_eq_zero h).1]
    rcases hP with (hP | hP) | hP
    exacts [hP.2.1.ge, key hP.1 hP.2.1.le hP.2.2, key hP.1.1 hP.1.2 hP.2]
  · obtain ⟨k, -, hk⟩ := hp z.1 z.2 u
    change |(firstCoord (tubePlace firstTube (z.1, z.2) u)).im| = _
    rw [hk, firstCoord_turn_mul, abs_mul, abs_of_pos four_pos]
    ring
  · exact (hd z.1 z.2 u).1
  · exact (hd z.1 z.2 u).2
  · obtain ⟨k, hk, hk'⟩ := hp z.1 z.2 u
    have h1 : |z.1| ≤ 1 + 1 / 16 := (norm_fst_le z).trans hz
    have h2 := abs_le.1 ((norm_snd_le z).trans hz)
    change _ < 1 + firstDepth (tubePlace firstTube (z.1, z.2) u)
    rw [hk', firstDepth_turn_mul, ← sub_lt_iff_lt_add']
    refine lt_min (lt_min ?_ (by norm_num)) ?_
    · rcases le_total z.2 0 with h | h
      · rw [hk, max_eq_left h]
        nlinarith
      · rw [hk, max_eq_right h]
        nlinarith
    · change _ < 2 - |2 * z.1|
      rw [abs_mul, abs_of_pos two_pos]
      linarith
  · have key : secondDepth (tubePlace firstTube z u) = 0 → |(tubePlace firstTube z u).1.re| ≤ 1 →
        firstDepth (tubePlace firstTube z u) = 0 := fun h1 h2 => by
      rcases of_secondDepth_eq_zero h1 with h4 | h4 | h4
      · exact (firstDepth_of_eq h2).1 h4
      · rw [(firstDepth_of_eq h2).2 h4] at h
        norm_num at h
      · obtain ⟨k, -, hk⟩ := hp z.1 z.2 u
        have h5 := abs_im_le (tubePlace firstTube z u)
        rw [h4, show z = (z.1, z.2) from rfl, hk, firstCoord_turn_mul] at h5
        change 4 ≤ |2 * z.1| + |4 * u| at h5
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (four_pos (α := ℝ))] at h5
        have h1 : |z.1| < 1 + 1 / 16 := (norm_fst_le z).trans_lt hz
        linarith
    rcases hP with (hP | hP) | hP
    exacts [hP.1, key hP.1 hP.2.1.le, key hP.1 hP.2]

/-- **The second compressed sheet** is the sheet compressed in a thin tube about the second disc. -/
theorem exists_homeomorph_secondSurgery {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ H, IsLate H ∧ H '' compress sheet secondTube ε = secondSurgery := by
  have hp : ∀ x a u, tubePlace secondTube (x, a) u = (⟨2 * u, 4 * x⟩, a + 1) := fun x a u => by
    have h : a + 1 + 0 = a + 1 := add_zero _
    rw [← h]
    rfl
  have hd : ∀ x a u, (secondDepth (tubePlace secondTube (x, a) u) = 0 ↔ ‖(x, a)‖ = 1) ∧
      (0 ≤ secondDepth (tubePlace secondTube (x, a) u) ↔ ‖(x, a)‖ ≤ 1) := fun x a u => by
    have h2 : |4 * x| = 4 * |x| := by rw [abs_mul, abs_of_pos four_pos]
    have h1 : (a + 1) * (2 - (a + 1)) = 1 - |a| ^ 2 := by
      rw [sq_abs]
      ring
    have h3 := abs_nonneg a
    rw [hp, secondDepth, h1]
    refine min_iff_norm ?_ ?_ ?_ ?_
    · constructor <;> intro h <;> nlinarith
    · constructor <;> intro h <;> nlinarith
    · change 0 ≤ 4 - |4 * x| ↔ _
      rw [h2]
      constructor <;> intro h3 <;> linarith
    · change 4 - |4 * x| = 0 ↔ _
      rw [h2]
      constructor <;> intro h3 <;> linarith
  have hS : sheet = {p | (p.1, p.2.1) ∈ knot ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} ∪
      {p | (secondDepth (p.1, p.2.1) = 0 ∧ |(p.1, p.2.1).1.re| ≤ 1 ∨ (p.1, p.2.1) ∈ firstBand) ∧
        p.2.2 = 1} := by
    rw [sheet, union_comm firstBand]
    rfl
  have hbot : ∀ {P}, |(firstCoord P).im| ≤ 1 → P.2 = 0 → secondDepth P = 0 := fun h1 h2 => by
    rw [firstCoord_of_le (h2.trans_le (by norm_num))] at h1
    rw [secondDepth, h2, zero_mul, min_eq_left (by linarith)]
  refine exists_homeomorph_surgery (η := 1 / 16) (c := fun P => P.1.re) continuous_secondDepth
    (fun z u => ?_) (fun P => ?_) hε hε' (by norm_num) hS (fun P h => h.1) (fun P hP => ?_)
    (fun P hP h => ?_) (fun z u => ?_) (fun z u => ?_) (fun z u => ?_) (fun z u hz => ?_)
    fun z u hz hu hP h => ?_
  · exact add_zero _
  · exact sub_self _
  · by_cases h : P.2 = 0 → 1 ≤ |P.1.re|
    · exact .inl ⟨hP, h⟩
    · rw [not_forall, exists_prop, not_le] at h
      exact .inr ⟨hbot hP.2 h.1, h.2.le⟩
  · have key : firstDepth P = 0 → |(firstCoord P).im| ≤ 1 → (P.2 = 0 → 1 ≤ |P.1.re|) →
        1 ≤ |P.1.re| := fun h1 h2 h3 => by
      obtain ⟨h5, h6⟩ := of_firstDepth_eq_zero h1
      rcases of_secondDepth_eq_zero h with h4 | h4 | h4
      · exact h3 h4
      · rw [firstCoord_of_ge (by linarith), h4] at h6
        rcases h6 with h6 | h6 | h6 <;> linarith
      · linarith [abs_im_le P]
    rcases hP with (hP | hP) | hP
    exacts [key hP.1 hP.2.1.le hP.2.2, hP.2.1.ge, key hP.1.1 hP.1.2 hP.2]
  · change |(tubePlace secondTube (z.1, z.2) u).1.re| = _
    rw [hp, abs_mul, abs_of_pos two_pos]
    ring
  · exact (hd z.1 z.2 u).1
  · exact (hd z.1 z.2 u).2
  · have h1 : |z.1| ≤ 1 + 1 / 16 := (norm_fst_le z).trans hz
    have h2 := abs_le.1 ((norm_snd_le z).trans hz)
    change _ < 1 + secondDepth (tubePlace secondTube (z.1, z.2) u)
    rw [hp, secondDepth, ← sub_lt_iff_lt_add']
    refine lt_min ?_ ?_
    · change _ < (z.2 + 1) * (2 - (z.2 + 1))
      nlinarith
    · change _ < 4 - |4 * z.1|
      rw [abs_mul, abs_of_pos four_pos]
      linarith
  · have key : firstDepth (tubePlace secondTube z u) = 0 →
        |(firstCoord (tubePlace secondTube z u)).im| ≤ 1 →
        secondDepth (tubePlace secondTube z u) = 0 := fun h1 h2 => by
      have h7 := abs_im_le (tubePlace secondTube z u)
      have h8 : |z.2| < 1 + 1 / 16 := (norm_snd_le z).trans_lt hz
      have h9 : |(tubePlace secondTube z u).1.re| < 2 := by
        rw [show z = (z.1, z.2) from rfl, hp, abs_mul, abs_of_pos two_pos]
        linarith
      have h10 : (tubePlace secondTube z u).2 = z.2 + 1 := by rw [show z = (z.1, z.2) from rfl, hp]
      obtain ⟨h5, h6⟩ := of_firstDepth_eq_zero h1
      rcases h6 with h6 | h6 | h6
      · exact hbot h2 h6
      · linarith [(abs_lt.1 h8).2]
      · have h11 : 3 / 4 < (tubePlace secondTube z u).2 := by
          by_contra hn
          rw [firstCoord_of_le (not_lt.1 hn)] at h6
          exact h9.ne h6
        have h12 : (tubePlace secondTube z u).2 < 5 / 4 := by
          by_contra hn
          rw [firstCoord_of_ge (not_lt.1 hn)] at h6
          exact h9.ne h6
        refine absurd h (not_lt.2 (le_min ?_ ?_))
        · nlinarith
        · linarith
    rcases hP with (hP | hP) | hP
    exacts [key hP.1 hP.2.1.le, hP.1, key hP.1 hP.2]

end FurtherProofs.HaydenSundberg.Plumbing

end
