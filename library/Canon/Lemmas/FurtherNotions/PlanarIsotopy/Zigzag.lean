/-
Full turns and zigzags by twists.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Pieces
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.TurnPicture

/-!
# Full turns and zigzags by twists

Two elementary moves are carried out by twists: the full turn of a disc and the zigzag of a strand.

## Main definitions

* `FurtherNotions.PlanarIsotopy.bentRay`: the two halves of the line after the twist.
* `FurtherNotions.PlanarIsotopy.IsBent`: a set which consists of the line after the twist.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_turn`: a full turn of a disc is carried out by a
  diffeomorphism.
* `FurtherNotions.PlanarIsotopy.isDrawing_line`, `FurtherNotions.PlanarIsotopy.exists_isDrawing_planeTwist`,
  `FurtherNotions.PlanarIsotopy.exists_zigzag`: so is a zigzag of a strand.
-/

open Set Filter Topology ShadedPlanar ShortProofs.TuraevViroExtended
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The full turn

A drawing of a single disc is carried, by a full twist about its vertex, onto a drawing of the same
disc with all its strands led once around it, in either direction. -/

section Turn

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {B : Set ℝ} {S : Set ℂ} {i : ι}

/-- The lists of events of the full turns. -/
theorem forall₂_turn {R : Slice ι → ℂ → Prop} {p : ℂ} {a b : ℕ → ℂ} {n q : ℕ}
    (ha : ∀ j < n, R (Slice.min j) (a j)) (hp : R (Slice.disc n i) p)
    (hb : ∀ j < n, R (Slice.max (q + j)) (b j)) :
    List.Forall₂ R (mins 0 n ++ Slice.disc n i :: maxes q n)
      ((List.range n).map a ++ p :: (List.range n).reverse.map b) := by
  refine List.rel_append ?_ (List.Forall₂.cons hp ?_)
  · rw [mins, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    rw [zero_add]
    exact ha j (List.mem_range.1 hj)
  · rw [maxes, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    exact hb j (List.mem_range.1 (List.mem_reverse.1 hj))

/-- **The full turn.** A drawing of a single disc is carried onto a drawing of the disc with all its
strands led once around it, clockwise from the disc for `σ = 1` and anticlockwise for `σ = -1`. -/
theorem IsDrawing.exists_turn (h : IsDrawing X v s t r ∅ [Slice.disc 0 i] B S) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ S' : Set ℂ, IsDrawing X v s t r ∅ (mins 0 (2 * (X i).2) ++
        Slice.disc (2 * (X i).2) i :: maxes (if σ = 1 then 2 * (X i).2 else 0) (2 * (X i).2)) B S' ∧
      IsCarried s t r {i} v S v S' := by
  obtain ⟨hp, hv, hreg, -⟩ := h.single
  obtain ⟨η, hη, hcone⟩ := h.exists_eq_cone
  obtain ⟨hs, ht⟩ : s < (v i).im ∧ (v i).im < t := by
    obtain ⟨e, -, he, -, hst⟩ := h.exists_events
    obtain ⟨z, rfl⟩ : ∃ z, e = [z] := List.length_eq_one_iff.1 he.length_eq.symm
    have h1 : v i = z := (List.forall₂_cons.1 he).1.2.2.1
    exact h1 ▸ hst z (List.mem_singleton_self z)
  have hr := h.abs_re_lt _ hp
  set n := 2 * (X i).2 with hn
  set p := v i with hpv
  have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
  -- the radius of the twist
  obtain ⟨l, hlη, hlr, hls, hlt⟩ : ∃ l : ℝ, Real.exp (l + Real.pi / (4 * (n + 1))) < η ∧
      |p.re| + Real.exp (l + Real.pi / (4 * (n + 1))) < r ∧
      s + Real.exp (l + Real.pi / (4 * (n + 1))) < p.im ∧
      p.im + Real.exp (l + Real.pi / (4 * (n + 1))) < t := by
    obtain ⟨m, hm, hm'⟩ := exists_between (lt_min (lt_min hη (sub_pos.2 hr))
      (lt_min (sub_pos.2 hs) (sub_pos.2 ht)))
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := by simpa only [lt_min_iff] using hm'
    refine ⟨Real.log m - Real.pi / (4 * (n + 1)), ?_, ?_, ?_, ?_⟩ <;>
      rw [sub_add_cancel, Real.exp_log hm] <;> linarith
  obtain ⟨F, hF, hFfar, hFnear, hFn, hFray⟩ := exists_twist h0 Real.two_pi_pos.le l p hσ
  have hmem : ∀ z, F z ∈ F '' S ↔ z ∈ S := fun z => F.injective.mem_set_image
  have hmove : ∀ z, F z = z ∨ ‖z - p‖ < Real.exp (l + Real.pi / (4 * (n + 1))) := fun z =>
    (le_or_gt _ _).imp_left (hFfar z)
  have hbox : ∀ z, ‖z - p‖ < Real.exp (l + Real.pi / (4 * (n + 1))) →
      |z.re| < r ∧ s < z.im ∧ z.im < t ∧ z.im < p.im + η := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - p)).trans_lt hz
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm (z - p)).trans_lt hz)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    have h3 := abs_sub_abs_le_abs_sub z.re p.re
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- the picture near and below the vertex
  have hT : IsTurned p σ l η n (F '' S) := by
    refine F.surjective.forall.2 fun z hz => ?_
    have hz' : z.im < p.im + η := by
      rcases hmove z with h1 | h1
      · rwa [h1] at hz
      · exact (hbox z h1).2.2.2
    rw [hmem, hcone z hz', mem_cone_iff hσ]
    refine or_congr ?_ (exists_congr fun j => exists_congr fun u => ?_)
    · rw [← norm_eq_zero, ← hFn, norm_eq_zero, sub_eq_zero]
    · rw [turnedRay, ← hFray, F.injective.eq_iff, sub_eq_iff_eq_add', eq_comm]
  have hhigh : ∀ j < n, turnHigh l n j < η := fun j hj => by
    refine lt_of_le_of_lt ?_ hlη
    have h1 : √2 / 2 ≤ 1 := by
      rw [div_le_one two_pos, Real.sqrt_le_left two_pos.le]
      norm_num
    refine (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans (Real.exp_le_exp.2 ?_)
    linarith [(markAngle_mem hj).2, Real.pi_pos]
  -- near the vertex nothing moves
  have hnear : ∀ᶠ z in 𝓝 p, F z = z := by
    filter_upwards [Metric.closedBall_mem_nhds p
      (Real.exp_pos (l - 2 * Real.pi - Real.pi / (4 * (n + 1))))] with z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : Complex.exp ((σ * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
      rcases hσ with rfl | rfl
      · simp
      · simp [Complex.exp_neg]
    rw [hFnear z hz, h1, one_mul, add_sub_cancel]
  refine ⟨F '' S, ⟨F.isClosed_image.2 h.isClosed, ?_, ?_, ?_, ?_⟩, F, hF, ?_, rfl, ?_⟩
  · rintro - ⟨z, hz, rfl⟩
    rcases hmove z with h1 | h1
    · rw [h1]
      exact h.abs_re_lt z hz
    · exact (hbox (F z) (by rwa [hFn])).1
  · refine F.surjective.forall.2 fun z hz => ?_
    rcases hmove z with h1 | h1
    · rw [hmem, h1]
      exact h.below z (h1 ▸ hz)
    · exact absurd (hbox (F z) (by rwa [hFn])).2.1 hz.not_gt
  · refine F.surjective.forall.2 fun z hz => ?_
    rcases hmove z with h1 | h1
    · rw [hmem, h1]
      exact h.above z (h1 ▸ hz)
    · exact absurd (hbox (F z) (by rwa [hFn])).2.2.1 hz.not_gt
  · refine ⟨(List.range n).map (turnMin p σ l n) ++
        p :: (List.range n).reverse.map (turnMax p σ l n), ?_,
        forall₂_turn (fun j hj => ?_) ?_ (fun j hj => ?_), fun z hz => ?_⟩
    · have h1 : ∀ j < n, (turnMin p σ l n j).im < p.im := fun j hj => by
        linarith [(turnMin_eq p σ l ⟨j, hj⟩).2, turnLow_neg l n j]
      have h2 : ∀ j < n, p.im < (turnMax p σ l n j).im := fun j hj => by
        linarith [(turnMax_eq p σ l ⟨j, hj⟩).2, turnHigh_pos l n j]
      simp only [List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.pairwise_reverse,
        List.mem_map, List.mem_range, List.mem_cons, List.mem_reverse]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · refine List.pairwise_lt_range.imp_of_mem fun {j k} hj hk hjk => ?_
        rw [(turnMin_eq p σ l ⟨j, List.mem_range.1 hj⟩).2,
          (turnMin_eq p σ l ⟨k, List.mem_range.1 hk⟩).2]
        exact add_lt_add_right (turnLow_lt_iff.2 hjk) _
      · rintro - ⟨j, hj, rfl⟩
        exact h2 j hj
      · refine List.pairwise_lt_range.imp_of_mem fun {j k} hj hk hjk => ?_
        rw [(turnMax_eq p σ l ⟨j, List.mem_range.1 hj⟩).2,
          (turnMax_eq p σ l ⟨k, List.mem_range.1 hk⟩).2]
        exact add_lt_add_right (turnHigh_lt_iff.2 hjk) _
      · rintro - ⟨j, hj, rfl⟩ w (h3 | ⟨k, hk, rfl⟩)
        · rw [h3]
          exact h1 j hj
        · exact (h1 j hj).trans (h2 k hk)
    · exact ⟨(hT.isMinAt hσ hη ⟨j, hj⟩).1, hT.leftCount_min hσ hη ⟨j, hj⟩,
        (hT.isMinAt hσ hη ⟨j, hj⟩).2⟩
    · refine ⟨(hT p (by linarith)).2 (Or.inl rfl), hT.leftCount_vertex hσ hη, rfl, ?_⟩
      filter_upwards [hv, hnear] with w hw hw'
      have h3 := hmem w
      rw [hw'] at h3
      exact h3.trans hw
    · exact ⟨(hT.isMaxAt hσ ⟨j, hj⟩ (hhigh j hj)).1, hT.leftCount_max hσ ⟨j, hj⟩ (hhigh j hj),
        (hT.isMaxAt hσ ⟨j, hj⟩ (hhigh j hj)).2⟩
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_reverse]
      rcases le_or_gt ‖z - p‖ (Real.exp (l + Real.pi / (4 * (n + 1)))) with h1 | h1
      · have h2 := (le_abs_self _).trans ((Complex.abs_im_le_norm (z - p)).trans h1)
        rw [Complex.sub_im] at h2
        rcases hT.isRegularAt hσ (by linarith) hz with h3 | ⟨j, h3 | h3⟩ | h3
        · exact Or.inl (Or.inr (Or.inl h3))
        · exact Or.inl (Or.inl ⟨j, j.2, h3.symm⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨j, j.2, h3.symm⟩))
        · exact Or.inr h3
      · have h2 : ∀ᶠ w in 𝓝 z, w ∈ F '' S ↔ w ∈ S := by
          filter_upwards [(isOpen_lt continuous_const
            (continuous_id.sub continuous_const).norm).mem_nhds h1] with w hw
          have h3 := hmem w
          rwa [hFfar w (le_of_lt hw)] at h3
        refine Or.inr (((hreg z (h2.self_of_nhds.1 hz)).resolve_left ?_).congr h2)
        intro h3
        rw [h3, sub_self, norm_zero] at h1
        exact (Real.exp_pos _).not_gt h1
  · intro z hz
    have h1 := hbox z ((hmove z).resolve_left hz)
    exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  · intro j hj
    rw [mem_singleton_iff.1 hj]
    filter_upwards [hnear] with z hz
    rw [hz, sub_self, add_zero]

end Turn

/-! ### The picture of a zigzag

A vertical line is twisted by a half turn around one of its points. Seen from below, the line goes
up, comes down through that point and goes up again: it gets one maximum and one minimum. The
strands on the left of these two points are counted. -/

section ZigzagPicture

variable {l u : ℝ}

/-- The upper half of a twisted vertical line, beyond its minimum, lies to the left of the diagonal
and goes up. -/
theorem bent_outer (hu : l - 3 * Real.pi / 4 < u) :
    (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).re <
        (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im ∧
      0 < deriv (fun u => (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im) u := by
  have hpi := Real.pi_pos
  have hε : 0 < Real.pi / 8 := by positivity
  have h0 := (twistAngle_mem hε hpi.le l u).1
  have hφ : Real.pi / 2 + twistAngle Real.pi (Real.pi / 8) l u < 5 * Real.pi / 4 ∧
      (u ≤ l - Real.pi / 8 ∨ Real.pi / 2 + twistAngle Real.pi (Real.pi / 8) l u < Real.pi) := by
    rcases le_or_gt u (l - Real.pi / 8) with h | h
    · rw [twistAngle_of_mem hε (by linarith) h]
      exact ⟨by linarith, Or.inl h⟩
    · have h1 := antitone_twistAngle hε hpi.le l h.le
      rw [twistAngle_of_mem hε (by linarith) le_rfl] at h1
      exact ⟨by linarith, Or.inr (by linarith)⟩
  have hD : (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).re <
      (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im := by
    rw [spiral_re, spiral_im]
    exact mul_lt_mul_of_pos_left (cos_lt_sin (by linarith) hφ.1) (Real.exp_pos u)
  refine ⟨hD, deriv_spiral_im_pos hε hpi.le hD ?_⟩
  rcases hφ.2 with h | h
  · exact Or.inl ⟨by linarith, h⟩
  · refine Or.inr ?_
    rw [spiral_im]
    exact mul_pos (Real.exp_pos u) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h)

/-- The upper half of a twisted vertical line, before its minimum, lies below the centre and to the
right of the diagonal, and goes down. -/
theorem bent_inner (hu : u < l - 3 * Real.pi / 4) :
    (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im <
        (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).re ∧
      (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im < 0 ∧
      deriv (fun u => (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im) u < 0 := by
  have hpi := Real.pi_pos
  have hε : 0 < Real.pi / 8 := by positivity
  have h0 := (twistAngle_mem hε hpi.le l u).2
  have hφ : 5 * Real.pi / 4 < Real.pi / 2 + twistAngle Real.pi (Real.pi / 8) l u := by
    rcases le_or_gt (l - Real.pi + Real.pi / 8) u with h | h
    · rw [twistAngle_of_mem hε h (by linarith)]
      linarith
    · have h1 := antitone_twistAngle hε hpi.le l h.le
      rw [twistAngle_of_mem hε le_rfl (by linarith)] at h1
      linarith
  have hD : (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im <
      (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).re := by
    rw [spiral_re, spiral_im]
    exact mul_lt_mul_of_pos_left (sin_lt_cos hφ (by linarith)) (Real.exp_pos u)
  have him : (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im < 0 := by
    rw [spiral_im]
    refine mul_neg_of_pos_of_neg (Real.exp_pos u) ?_
    rw [← neg_pos, ← Real.sin_sub_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact ⟨hD, him, deriv_spiral_im_neg hε hpi.le hD (Or.inr him)⟩

/-- The minimum of the upper half of a twisted vertical line. -/
theorem bent_min (l : ℝ) :
    (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) (l - 3 * Real.pi / 4)).re =
        -(Real.exp (l - 3 * Real.pi / 4) * (√2 / 2)) ∧
      (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) (l - 3 * Real.pi / 4)).im =
        -(Real.exp (l - 3 * Real.pi / 4) * (√2 / 2)) := by
  have hpi := Real.pi_pos
  rw [spiral_re, spiral_im, twistAngle_of_mem (by positivity) (by linarith) (by linarith),
    show Real.pi / 2 + (l - (l - 3 * Real.pi / 4)) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨by ring, by ring⟩

/-- The lower half of a twisted vertical line is the upper half turned by a half turn. -/
theorem spiral_neg (α : ℝ → ℝ) (u : ℝ) :
    spiral α (-(Real.pi / 2)) u = -spiral α (Real.pi / 2) u := by
  apply Complex.ext
  · rw [Complex.neg_re, spiral_re, spiral_re, ← mul_neg, ← Real.cos_sub_pi]
    ring_nf
  · rw [Complex.neg_im, spiral_im, spiral_im, ← mul_neg, ← Real.sin_sub_pi]
    ring_nf

/-- The heights on the upper half of a twisted vertical line: the height of the minimum is taken
only there, and the opposite height exactly once, to the left of the diagonal. -/
theorem bent_heights (l : ℝ) :
    (∀ u, (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im =
        -(Real.exp (l - 3 * Real.pi / 4) * (√2 / 2)) → u = l - 3 * Real.pi / 4) ∧
      ∃ u₁, (∀ u, (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im =
        Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) ↔ u = u₁) ∧
        (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u₁).re <
          Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by
  have hpi := Real.pi_pos
  have hc := continuous_spiral_im Real.pi (Real.pi / 8) l (Real.pi / 2)
  have hpos : 0 < Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by positivity
  have hmono : StrictMonoOn
      (fun u => (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im)
      (Ici (l - 3 * Real.pi / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun u hu =>
      (bent_outer (by simpa using hu)).2
  have hanti : StrictAntiOn
      (fun u => (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im)
      (Iic (l - 3 * Real.pi / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn fun u hu =>
      (bent_inner (by simpa using hu)).2.2
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [← (bent_min l).2] at hu
    rcases le_total (l - 3 * Real.pi / 4) u with h | h
    · exact hmono.injOn h self_mem_Ici hu
    · exact hanti.injOn h self_mem_Iic hu
  · have hle : l - 3 * Real.pi / 4 ≤ l + Real.pi / 8 := by linarith
    have htop : Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) ≤
        (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) (l + Real.pi / 8)).im := by
      have h1 : √2 / 2 ≤ 1 := by
        rw [div_le_one two_pos, Real.sqrt_le_left two_pos.le]
        norm_num
      rw [spiral_im, twistAngle_of_ge (by positivity) hpi.le le_rfl, add_zero, Real.sin_pi_div_two,
        mul_one]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans (Real.exp_le_exp.2 hle)
    obtain ⟨u₁, hu₁, h₁⟩ := intermediate_value_Icc hle hc.continuousOn
      ⟨(bent_min l).2.trans_le (by linarith), htop⟩
    refine ⟨u₁, fun u => ⟨fun hu => ?_, fun hu => hu ▸ h₁⟩, ?_⟩
    · rcases lt_or_ge u (l - 3 * Real.pi / 4) with h | h
      · exact absurd (hu ▸ (bent_inner h).2.1) hpos.not_gt
      · exact hmono.injOn h hu₁.1 (hu.trans h₁.symm)
    · refine lt_of_lt_of_eq (bent_outer (lt_of_le_of_ne hu₁.1 ?_)).1 h₁
      rintro rfl
      have h2 := h₁.symm.trans (bent_min l).2
      linarith

/-- The upper half (`b = true`) and the lower half (`b = false`) of the vertical line through `p`
after a half twist about `p`, anticlockwise from outside to inside or, for `σ = -1`, clockwise. -/
def bentRay (p : ℂ) (σ l : ℝ) (b : Bool) : ℝ → ℂ :=
  twistedRay p σ Real.pi (Real.pi / 8) l (if b then Real.pi / 2 else -(Real.pi / 2))

/-- The set `S` is the vertical line through `p` after the half twist. -/
def IsBent (p : ℂ) (σ l : ℝ) (S : Set ℂ) : Prop :=
  ∀ w : ℂ, w ∈ S ↔ w = p ∨ ∃ (b : Bool) (u : ℝ), bentRay p σ l b u = w

variable {p : ℂ} {σ : ℝ} {S : Set ℂ} {b : Bool}

/-- The two halves of the line stay disjoint after the twist. -/
theorem eq_of_bentRay_eq (hσ : σ = 1 ∨ σ = -1) {a b : Bool}
    (h : bentRay p σ l a u = bentRay p σ l b u) : a = b := by
  have hpi := Real.pi_pos
  have h1 := eq_of_twistedRay_eq hσ (by
    rw [abs_lt]
    cases a <;> cases b <;> constructor <;> simp <;> linarith) h
  cases a <;> cases b <;> simp at h1 ⊢ <;> linarith

namespace IsBent

variable (h : IsBent p σ l S) (hσ : σ = 1 ∨ σ = -1)
include h hσ

/-- The halves of the twisted line parametrise the set near their points. -/
theorem map_nhds (b : Bool) (u : ℝ) :
    map (bentRay p σ l b) (𝓝 u) = 𝓝[S] (bentRay p σ l b u) := by
  have hnorm : ∀ b u, ‖bentRay p σ l b u - p‖ = Real.exp u := fun b u =>
    norm_twistedRay_sub hσ _ _ _ _ _ _
  have hne : bentRay p σ l b u ≠ p := fun h0 => by
    have h1 := hnorm b u
    rw [h0, sub_self, norm_zero] at h1
    exact (Real.exp_pos u).ne h1
  refine map_nhds_eq_of_family (J := Bool) (γ := bentRay p σ l) (r := fun w => Real.log ‖w - p‖)
    (fun j => (contDiff_twistedRay _ _ _ _ _ _).continuous)
    (fun j u => by rw [hnorm, Real.log_exp]) ?_ (fun i hi => eq_of_bentRay_eq hσ hi) ?_
  · exact (continuous_id.sub continuous_const).norm.continuousAt.log
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  · filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    rw [h w]
    exact or_iff_right hw

/-- The strands to the left of a point that is not at the height of `p` are counted on the two
halves of the line. -/
theorem leftCount_eq {z : ℂ} (hz : z.im ≠ p.im) {a b : ℕ}
    (ha : {u | (bentRay p σ l true u).im = z.im ∧ (bentRay p σ l true u).re < z.re}.encard = a)
    (hb : {u | (bentRay p σ l false u).im = z.im ∧ (bentRay p σ l false u).re < z.re}.encard = b) :
    leftCount S z = a + b := by
  have hnorm : ∀ b u, ‖bentRay p σ l b u - p‖ = Real.exp u := fun b u =>
    norm_twistedRay_sub hσ _ _ _ _ _ _
  rw [leftCount_eq_sum (J := Bool) (γ := bentRay p σ l) (r := fun w => Real.log ‖w - p‖)
    (fun j u => by rw [hnorm, Real.log_exp]) (fun i j u hi => eq_of_bentRay_eq hσ hi)
    (fun w hw hw' => ?_) (fun j => ?_), Fintype.sum_bool, ncard, ncard, ha, hb, ENat.toNat_natCast,
    ENat.toNat_natCast]
  · rw [h w]
    exact or_iff_right fun hwp => hz (hwp ▸ hw.symm)
  · cases j
    · exact finite_of_encard_eq_coe hb
    · exact finite_of_encard_eq_coe ha

/-- On the left of the minimum there is no strand after an anticlockwise twist and one strand after
a clockwise one. -/
theorem leftCount_min :
    leftCount S (bentRay p σ l true (l - 3 * Real.pi / 4)) = if σ = 1 then 0 else 1 := by
  obtain ⟨h1, u₁, h2, h3⟩ := bent_heights l
  have hpos : 0 < Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by positivity
  have hb := bent_min l
  have key := h.leftCount_eq hσ (z := bentRay p σ l true (l - 3 * Real.pi / 4)) (a := 0)
    (b := if σ = 1 then 0 else 1)
  rw [zero_add] at key
  refine key ?_ ?_ ?_
  · simp only [bentRay, twistedRay, Complex.add_im, stretch_im, if_true, hb.2]
    linarith
  · rw [Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro u ⟨hu, hu'⟩
    simp only [bentRay, twistedRay, Complex.add_im, stretch_im, if_true, add_right_inj, hb.2] at hu
    rw [h1 u hu] at hu'
    exact hu'.false
  · simp only [bentRay, twistedRay, Complex.add_im, Complex.add_re, stretch_im, stretch_re, if_true,
      add_right_inj, add_lt_add_iff_left, hb.1, hb.2, Bool.false_eq_true, if_false, spiral_neg,
      Complex.neg_im, Complex.neg_re, neg_inj, h2]
    rcases hσ with rfl | rfl
    · rw [if_pos rfl, Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro u ⟨rfl, hu⟩
      linarith
    · rw [if_neg (by norm_num), Nat.cast_one, encard_eq_one]
      refine ⟨u₁, Set.ext fun u => ⟨fun hu => hu.1, fun hu => ⟨hu, ?_⟩⟩⟩
      rw [mem_singleton_iff.1 hu]
      linarith

/-- On the left of the maximum there is one strand after an anticlockwise twist and no strand after
a clockwise one. -/
theorem leftCount_max :
    leftCount S (bentRay p σ l false (l - 3 * Real.pi / 4)) = if σ = 1 then 1 else 0 := by
  obtain ⟨h1, u₁, h2, h3⟩ := bent_heights l
  have hpos : 0 < Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by positivity
  have hb := bent_min l
  have key := h.leftCount_eq hσ (z := bentRay p σ l false (l - 3 * Real.pi / 4))
    (a := if σ = 1 then 1 else 0) (b := 0)
  rw [add_zero] at key
  refine key ?_ ?_ ?_
  · simp only [bentRay, twistedRay, Complex.add_im, stretch_im, Bool.false_eq_true, if_false,
      spiral_neg, Complex.neg_im, hb.2]
    linarith
  · simp only [bentRay, twistedRay, Complex.add_im, Complex.add_re, stretch_im, stretch_re, if_true,
      add_right_inj, add_lt_add_iff_left, hb.1, hb.2, Bool.false_eq_true, if_false, spiral_neg,
      Complex.neg_im, Complex.neg_re, neg_neg, h2]
    rcases hσ with rfl | rfl
    · rw [if_pos rfl, Nat.cast_one, encard_eq_one]
      refine ⟨u₁, Set.ext fun u => ⟨fun hu => hu.1, fun hu => ⟨hu, ?_⟩⟩⟩
      rw [mem_singleton_iff.1 hu]
      linarith
    · rw [if_neg (by norm_num), Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro u ⟨rfl, hu⟩
      linarith
  · rw [Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro u ⟨hu, hu'⟩
    simp only [bentRay, twistedRay, Complex.add_im, stretch_im, Bool.false_eq_true, if_false,
      spiral_neg, Complex.neg_im, add_right_inj, neg_inj, hb.2] at hu
    rw [h1 u hu] at hu'
    exact hu'.false

/-- The two events of the twisted line. -/
theorem isMinAt_isMaxAt :
    IsMinAt S (bentRay p σ l true (l - 3 * Real.pi / 4)) ∧
      IsMaxAt S (bentRay p σ l false (l - 3 * Real.pi / 4)) := by
  have hpi := Real.pi_pos
  have hpos : 0 < Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by positivity
  have hb := bent_min l
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · refine isMinAt_twistedRay (by positivity) hpi.le hσ0 (by linarith) (by linarith)
      (h.map_nhds hσ true _) ?_ ?_ <;> simp only [if_true, hb.1, hb.2]
    linarith
  · refine isMaxAt_twistedRay (by positivity) hpi.le hσ0 (by linarith) (by linarith)
      (h.map_nhds hσ false _) ?_ ?_ <;>
      simp only [Bool.false_eq_true, if_false, spiral_neg, Complex.neg_re, Complex.neg_im, hb.1,
        hb.2, neg_neg]
    exact hpos

/-- All points of the twisted line but its centre and the two events are seen to be regular. -/
theorem isRegularAt {w : ℂ} (hw : w ∈ S) :
    w = p ∨ (∃ b, w = bentRay p σ l b (l - 3 * Real.pi / 4)) ∨ IsRegularAt S w := by
  rcases (h w).1 hw with rfl | ⟨b, u, rfl⟩
  · exact Or.inl rfl
  refine Or.inr ?_
  rcases eq_or_ne u (l - 3 * Real.pi / 4) with rfl | hu
  · exact Or.inl ⟨b, rfl⟩
  have h1 : deriv
      (fun u => (spiral (twistAngle Real.pi (Real.pi / 8) l) (Real.pi / 2) u).im) u ≠ 0 := by
    rcases hu.lt_or_gt with h1 | h1
    · exact (bent_inner h1).2.2.ne
    · exact (bent_outer h1).2.ne'
  refine Or.inr (isRegularAt_twistedRay (h.map_nhds hσ b u) ?_)
  cases b
  · simp only [Bool.false_eq_true, if_false, spiral_neg, Complex.neg_im, deriv.fun_neg]
    exact neg_ne_zero.2 h1
  · exact h1

end IsBent

end ZigzagPicture

/-! ### The zigzags

A vertical line is carried, by a half twist about one of its points, onto a drawing of a zigzag. -/

section Zigzag

variable {ι : Type} (X : ι → Colour) (v : ι → ℂ)

/-- A vertical line is a drawing of the empty list of slices. -/
theorem isDrawing_line {s t r : ℝ} (hr : 0 < r) : IsDrawing X v s t r {0} [] {0} (lines {0}) where
  isClosed := isClosed_singleton.preimage Complex.continuous_re
  abs_re_lt z hz := by rwa [show z.re = 0 from hz, abs_zero]
  below _ _ := Iff.rfl
  above _ _ := Iff.rfl
  events := ⟨[], List.Pairwise.nil, List.Forall₂.nil, fun z hz =>
    Or.inr ⟨fun _ => 0, contDiff_const, Eventually.of_forall fun _ => Iff.rfl⟩⟩

/-- The points of a vertical line in logarithmic polar coordinates. -/
theorem re_eq_zero_iff (σ : ℝ) (z : ℂ) : z.re = 0 ↔ z = 0 ∨ ∃ (b : Bool) (u : ℝ),
    z = stretch σ (Complex.exp (u +
      (if b then Real.pi / 2 else -(Real.pi / 2) : ℝ) * Complex.I)) := by
  have hray : ∀ (b : Bool) (u : ℝ), stretch σ (Complex.exp (u +
      (if b then Real.pi / 2 else -(Real.pi / 2) : ℝ) * Complex.I)) =
        ⟨0, if b then Real.exp u else -Real.exp u⟩ := fun b u => by
    cases b <;> apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  simp only [hray]
  constructor
  · intro h
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · refine Or.inr ⟨false, Real.log (-z.im), Complex.ext h ?_⟩
      simp only [Bool.false_eq_true, if_false, Real.exp_log (neg_pos.2 h1), neg_neg]
    · exact Or.inl (Complex.ext h h1)
    · refine Or.inr ⟨true, Real.log z.im, Complex.ext h ?_⟩
      simp [Real.exp_log h1]
  · rintro (rfl | ⟨b, u, rfl⟩) <;> rfl

/-- **The zigzags.** A twist by a half turn carries a vertical line onto a drawing of a zigzag, with
the minimum on the left for `σ = 1` and on the right for `σ = -1`. -/
theorem exists_isDrawing_planeTwist {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : ℂ) (l : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z, Real.exp (l + Real.pi / 8) ≤ ‖z - p‖ → f (‖z - p‖ ^ 2) = 0) ∧
      ∀ (F : ℂ ≃ₜ ℂ) (r : ℝ), (∀ z, F z = planeTwist p f z) → Real.exp (l + Real.pi / 8) < r →
        IsDrawing X v (p.im - r) (p.im + r) (|p.re| + r) {p.re}
          [Slice.min (if σ = 1 then 0 else 1), Slice.max (if σ = 1 then 1 else 0)] {p.re}
          (F '' lines {p.re}) := by
  have hpi := Real.pi_pos
  obtain ⟨f, hf, hffar, hfnear, hfray⟩ := exists_planeTwist (ε := Real.pi / 8) (by positivity)
    hpi.le l p hσ
  refine ⟨f, hf, hffar, fun F r hF hr => ?_⟩
  have hmem : ∀ z, F z ∈ F '' lines {p.re} ↔ z.re = p.re := fun z => F.injective.mem_set_image
  have hbox : ∀ z : ℂ, ‖z - p‖ < r → |z.re| < |p.re| + r ∧ p.im - r < z.im ∧ z.im < p.im + r :=
    fun z hz => by
      have h1 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hz)
      have h2 := (Complex.abs_re_le_norm _).trans_lt hz
      rw [Complex.sub_im] at h1
      rw [Complex.sub_re] at h2
      exact ⟨by linarith [abs_sub_abs_le_abs_sub z.re p.re], by linarith, by linarith⟩
  have hmove : ∀ z, F z = z ∨ ‖F z - p‖ < r := fun z => by
    rcases le_or_gt (Real.exp (l + Real.pi / 8)) ‖z - p‖ with h | h
    · exact .inl ((hF z).trans (planeTwist_of_eq_zero (hffar z h)))
    · exact .inr (by rw [hF, norm_planeTwist_sub]; exact h.trans hr)
  have hB : IsBent p σ l (F '' lines {p.re}) := by
    refine F.surjective.forall.2 fun z => ?_
    have h1 := re_eq_zero_iff σ (z - p)
    rw [Complex.sub_re, sub_eq_zero, sub_eq_zero] at h1
    rw [hmem, h1]
    refine or_congr ?_ (exists_congr fun b => exists_congr fun u => ?_)
    · rw [← sub_eq_zero, ← norm_eq_zero, ← norm_planeTwist_sub p f, ← hF, norm_eq_zero, sub_eq_zero]
    · rw [bentRay, ← hfray, ← hF, F.injective.eq_iff, sub_eq_iff_eq_add', eq_comm]
  have hreg : IsRegularAt (F '' lines {p.re}) p := by
    refine ⟨fun _ => p.re, contDiff_const, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds p
      (Real.exp_pos (l - Real.pi - Real.pi / 8))] with z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : Complex.exp ((σ * Real.pi : ℝ) * Complex.I) = -1 := by
      rcases hσ with rfl | rfl
      · simp
      · simp [Complex.exp_neg]
    have h2 := hmem (p - (z - p))
    rw [hF, hfnear _ (by rwa [sub_sub_cancel_left, norm_neg]), h1, sub_sub_cancel_left, neg_mul_neg,
      one_mul, add_sub_cancel, Complex.sub_re, sub_eq_self, Complex.sub_re, sub_eq_zero] at h2
    exact h2
  refine ⟨F.isClosed_image.2 (isClosed_singleton.preimage Complex.continuous_re), ?_, ?_, ?_, ?_⟩
  · rintro - ⟨z, hz, rfl⟩
    rcases hmove z with h1 | h1
    · rw [h1, show z.re = p.re from hz]
      linarith [(Real.exp_pos (l + Real.pi / 8)).trans hr]
    · exact (hbox (F z) h1).1
  · refine F.surjective.forall.2 fun z hz => ?_
    rcases hmove z with h1 | h1
    · rw [hmem, h1]
      rfl
    · exact absurd (hbox (F z) h1).2.1 hz.not_gt
  · refine F.surjective.forall.2 fun z hz => ?_
    rcases hmove z with h1 | h1
    · rw [hmem, h1]
      rfl
    · exact absurd (hbox (F z) h1).2.2 hz.not_gt
  · refine ⟨[bentRay p σ l true (l - 3 * Real.pi / 4),
      bentRay p σ l false (l - 3 * Real.pi / 4)], ?_,
      .cons ⟨(hB _).2 (Or.inr ⟨_, _, rfl⟩), hB.leftCount_min hσ, (hB.isMinAt_isMaxAt hσ).1⟩ (.cons
        ⟨(hB _).2 (Or.inr ⟨_, _, rfl⟩), hB.leftCount_max hσ, (hB.isMinAt_isMaxAt hσ).2⟩ .nil),
      fun z hz => ?_⟩
    · refine .cons (fun w hw => ?_) (List.pairwise_singleton _ _)
      have hpos : 0 < Real.exp (l - 3 * Real.pi / 4) * (√2 / 2) := by positivity
      rw [List.mem_singleton.1 hw]
      simp only [bentRay, twistedRay, Complex.add_im, stretch_im, if_true, Bool.false_eq_true,
        if_false, spiral_neg, Complex.neg_im, (bent_min _).2]
      linarith
    · rcases hB.isRegularAt hσ hz with rfl | ⟨b, rfl⟩ | h1
      · exact Or.inr hreg
      · cases b <;> simp
      · exact Or.inr h1

/-- A vertical line is carried onto a drawing of a zigzag. -/
theorem exists_zigzag {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ S : Set ℂ, IsDrawing X v (-2) 2 2 {0}
        [Slice.min (if σ = 1 then 0 else 1), Slice.max (if σ = 1 then 1 else 0)] {0} S ∧
      IsCarried (-2) 2 2 ∅ v (lines {0}) v S := by
  obtain ⟨f, hf, hfar, h⟩ := exists_isDrawing_planeTwist X v hσ 0 (-(Real.pi / 8))
  obtain ⟨F, hF, hFz⟩ := exists_isOrientedDiffeo_planeTwist 0 hf
  rw [neg_add_cancel, Real.exp_zero] at hfar h
  refine ⟨_, by simpa using h F 2 hFz one_lt_two, F, hF, fun z hz => ?_, rfl, fun i hi => hi.elim⟩
  have h1 : ‖z‖ < 1 := by
    by_contra h1
    exact hz ((hFz z).trans (planeTwist_of_eq_zero (hfar z (by simpa using h1))))
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt h1)
  exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith), by linarith, by linarith⟩

end Zigzag

end FurtherNotions.PlanarIsotopy
