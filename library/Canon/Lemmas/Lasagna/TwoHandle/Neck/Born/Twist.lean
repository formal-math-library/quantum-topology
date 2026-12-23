/-
The straightened born annulus and the diffeomorphism which carries it to the standard one.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.ShellTwist
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Profile

/-!
# Straightening a born annulus

At each radius above `3/4` the annulus of a born pair meets the sphere in two parallels.  Sliding
them along the arc, with the schedule of the motion of the two new points, gives a diffeomorphism
of `ℝ⁴` which keeps the radii and the old cylinders and carries the annulus that is straight near
the unit sphere to the standard one.

## Main definitions and results

* `Lasagna.BornSphere.straightAnnulus`, `Lasagna.BornSphere.straightField`: the straight annulus.
* `Lasagna.BornSphere.exists_bornTwist`: **the diffeomorphism**.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The born annulus, straightened near the unit sphere. -/
def straightAnnulus : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ t : ℝ, ∃ ρ ∈ Icc (3 / 4 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
    Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ)) ∧
    x = ρ • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))}

/-- Its parallel field. -/
def straightField : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {x | ∃ t : ℝ, ∃ ρ ∈ Icc (3 / 4 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
    Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ)) ∧
    x = radialField ρ (T.parallelField (bornArc k i s) Complex.I i t)}

/-- The depth, cut off below `0` and beyond `1`. -/
def cutDepth (a : ℝ) : ℝ :=
  a * Real.smoothTransition (4 * a + 1) * Real.smoothTransition (6 - 6 * a)

/-- The time of the motion at which the arc is at a depth. -/
def schedule (a : ℝ) : ℝ :=
  Real.arcsin (cutDepth a) / Real.arcsin (3 / 4)

theorem abs_cutDepth_lt_one (a : ℝ) : |cutDepth a| < 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * a + 1)
  have h2 := Real.smoothTransition.le_one (4 * a + 1)
  have h3 := Real.smoothTransition.nonneg (6 - 6 * a)
  have h4 := Real.smoothTransition.le_one (6 - 6 * a)
  rcases le_or_gt a (-(1 / 4)) with h | h
  · simp [cutDepth, Real.smoothTransition.zero_of_nonpos (show 4 * a + 1 ≤ 0 by linarith)]
  rcases le_or_gt 1 a with h' | h'
  · simp [cutDepth, Real.smoothTransition.zero_of_nonpos (show 6 - 6 * a ≤ 0 by linarith)]
  rw [cutDepth, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
  exact lt_of_le_of_lt ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) h1) h4).trans
    (mul_le_of_le_one_right (abs_nonneg a) h2)) (abs_lt.2 ⟨by linarith, h'⟩)

theorem cutDepth_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 5 / 6) : cutDepth a = a := by
  rw [cutDepth, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

theorem contDiff_schedule : ContDiff ℝ ∞ schedule := by
  have hc : ContDiff ℝ ∞ cutDepth :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  refine ContDiff.div_const (contDiff_iff_contDiffAt.2 fun a => ?_) _
  have h := abs_lt.1 (abs_cutDepth_lt_one a)
  exact (Real.contDiffAt_arcsin h.1.ne' h.2.ne).comp a hc.contDiffAt

/-- The schedule runs in the unit interval up to the depth `3/4`, and the arc is then at it. -/
theorem schedule_spec {a : ℝ} (h : a ∈ Icc (0 : ℝ) (3 / 4)) :
    schedule a ∈ Icc (0 : ℝ) 1 ∧ Real.pi * (schedule a * bornStop) = Real.arcsin a := by
  have hp : 0 < Real.arcsin (3 / 4 : ℝ) := Real.arcsin_pos.2 (by norm_num)
  rw [schedule, cutDepth_eq h.1 (by linarith [h.2])]
  refine ⟨⟨div_nonneg (Real.arcsin_nonneg.2 h.1) hp.le,
    (div_le_one hp).2 (Real.monotone_arcsin h.2)⟩, ?_⟩
  rw [bornStop]
  field_simp

/-- A time of the arc with a given height is one of two. -/
theorem eq_or_eq_one_sub {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : Real.sin (Real.pi * s) = a) :
    s = Real.arcsin a / Real.pi ∧ s ≤ 1 / 2 ∨ s = 1 - Real.arcsin a / Real.pi ∧ 1 / 2 < s := by
  rcases le_or_gt s (1 / 2) with h' | h'
  · refine Or.inl ⟨?_, h'⟩
    rw [← h, Real.arcsin_sin (by nlinarith [Real.pi_pos, hs.1]) (by nlinarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · refine Or.inr ⟨?_, h'⟩
    rw [← h, ← Real.sin_pi_sub, show Real.pi - Real.pi * s = Real.pi * (1 - s) by ring,
      Real.arcsin_sin (by nlinarith [Real.pi_pos, hs.2]) (by nlinarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
    ring

/-- The two times at a height. -/
theorem sin_pi_arcsin {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) :
    Real.arcsin a / Real.pi ∈ Icc (0 : ℝ) (1 / 2) ∧
      Real.sin (Real.pi * (Real.arcsin a / Real.pi)) = a := by
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (by linarith [h.1]) h.2]
  refine ⟨⟨div_nonneg (Real.arcsin_nonneg.2 h.1) Real.pi_pos.le, ?_⟩, rfl⟩
  rw [div_le_iff₀ Real.pi_pos]
  linarith [Real.arcsin_le_pi_div_two a]

/-- **The straightening.** -/
theorem exists_bornTwist :
    ∃ f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧ (∀ x, ‖x‖ = 1 / 2 ∨ ‖x‖ = 1 → f x = x) ∧
      (∀ (a : Strand k) (t : ℝ), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
        f (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4))) = ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)) ∧
        tangentMap (𝓡 4) (𝓡 4) f (radialField ρ (T.parallelField a.point Complex.I a.1 t)) =
          radialField ρ (T.parallelField a.point Complex.I a.1 t)) ∧
      f '' straightAnnulus T k i =
        {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
          x = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))} ∧
      tangentMap (𝓡 4) (𝓡 4) f '' straightField T k i =
        {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
          x = radialField (bornRadius s) (T.parallelField (bornArc k i s) Complex.I i t)} := by
  obtain ⟨Φ, hΦ, hold, hnew⟩ := exists_bornMotion k i
  have hs₁ : ContDiff ℝ ∞ fun ρ : ℝ => schedule (bornBend (4 * (1 - ρ))) :=
    contDiff_schedule.comp (contDiff_bornBend.comp (contDiff_const.mul
      (contDiff_const.sub contDiff_id)))
  have hs₂ : ContDiff ℝ ∞ fun ρ : ℝ => schedule (4 * (1 - ρ)) :=
    contDiff_schedule.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  obtain ⟨f, hfo, hfn, hfs, hfp, hfv⟩ := exists_shellTwist T hΦ hs₁ hs₂
    (by norm_num [bornBend_eq_self]) (by norm_num [bornBend_eq_zero])
  -- the two parallels at a radius
  have hmove : ∀ ρ ∈ Icc (3 / 4 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ)) → Real.sin (Real.pi * s') = 4 * (1 - ρ) →
      (s ≤ 1 / 2 ↔ s' ≤ 1 / 2) → ∀ t,
        f (ρ • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))) =
          ρ • (T i (t, bornArc k i s') : EuclideanSpace ℝ (Fin 4)) ∧
        tangentMap (𝓡 4) (𝓡 4) f (radialField ρ (T.parallelField (bornArc k i s) Complex.I i t)) =
          radialField ρ (T.parallelField (bornArc k i s') Complex.I i t) := by
    intro ρ hρ s hs s' hs' hsin hsin' hside t
    have hρ' : ρ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
    have hz := norm_bornArc_lt_one k i hs
    have key : ∀ d, (∀ᶠ z' in 𝓝 (bornArc k i s), ∀ y,
        Φ i (schedule (bornBend (4 * (1 - ρ)))) y = z' →
          Φ i (schedule (4 * (1 - ρ))) y = z' + d) → bornArc k i s + d = bornArc k i s' →
        f (ρ • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))) =
          ρ • (T i (t, bornArc k i s') : EuclideanSpace ℝ (Fin 4)) ∧
        tangentMap (𝓡 4) (𝓡 4) f (radialField ρ (T.parallelField (bornArc k i s) Complex.I i t)) =
          radialField ρ (T.parallelField (bornArc k i s') Complex.I i t) := fun d hev he => by
      have e := hfv i ρ hρ' t _ d Complex.I hz hev
      rw [he] at e
      refine ⟨?_, e⟩
      exact congrArg Bundle.TotalSpace.proj e
    rcases le_or_gt (1 / 2) (4 * (1 - ρ)) with hbig | hsmall
    · rw [bornBend_eq_self hbig] at hsin
      have e : s = s' := by
        rcases eq_or_eq_one_sub hs hsin with ⟨e, h⟩ | ⟨e, h⟩ <;>
          rcases eq_or_eq_one_sub hs' hsin' with ⟨e', h'⟩ | ⟨e', h'⟩
        · rw [e, e']
        · exact absurd (hside.1 h) (not_le.2 h')
        · exact absurd (hside.2 h') (not_le.2 h)
        · rw [e, e']
      refine key 0 (Eventually.of_forall fun z' y hy => ?_) (by rw [add_zero, e])
      rwa [add_zero, ← bornBend_eq_self hbig]
    · have hA : (4 * (1 - ρ)) ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith [hρ.2], by linarith⟩
      have hB : bornBend (4 * (1 - ρ)) ∈ Icc (0 : ℝ) (3 / 4) := ⟨bornBend_nonneg _, by
        have := monotone_bornBend hsmall.le
        rw [bornBend_eq_self le_rfl] at this
        linarith⟩
      obtain ⟨m₁, e₁⟩ := schedule_spec hA
      obtain ⟨m₀, e₀⟩ := schedule_spec hB
      have hdiv : ∀ {τ a : ℝ}, Real.pi * τ = Real.arcsin a → Real.arcsin a / Real.pi = τ :=
        fun h => by rw [← h, mul_div_cancel_left₀ _ Real.pi_ne_zero]
      rcases eq_or_eq_one_sub hs hsin with ⟨e, h⟩ | ⟨e, h⟩ <;>
        rcases eq_or_eq_one_sub hs' hsin' with ⟨e', h'⟩ | ⟨e', h'⟩
      · rw [hdiv e₀] at e
        rw [hdiv e₁] at e'
        have hev := translate_near (hΦ i) (hnew _ m₀).1 (hnew _ m₁).1
        rw [add_sub_cancel, ← e] at hev
        refine key _ hev ?_
        rw [e, e']
        abel
      · exact absurd (hside.1 h) (not_le.2 h')
      · exact absurd (hside.2 h') (not_le.2 h)
      · rw [hdiv e₀] at e
        rw [hdiv e₁] at e'
        have hev := translate_near (hΦ i) (hnew _ m₀).2 (hnew _ m₁).2
        rw [add_sub_cancel, ← e] at hev
        refine key _ hev ?_
        rw [e, e']
        abel
  -- corresponding times
  have hto : ∀ (s : ℝ), ∀ a ∈ Icc (0 : ℝ) 1,
      ∃ s' ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s') = a ∧ (s ≤ 1 / 2 ↔ s' ≤ 1 / 2) ∨
        (a = 1 ∧ s' = 1 / 2) := by
    intro s a ha
    obtain ⟨h1, h2⟩ := sin_pi_arcsin ha
    set u := Real.arcsin a / Real.pi
    rcases le_or_gt s (1 / 2) with hs | hs
    · exact ⟨u, ⟨h1.1, by linarith [h1.2]⟩, Or.inl ⟨h2, iff_of_true hs h1.2⟩⟩
    rcases h1.2.lt_or_eq with hu | hu
    · refine ⟨1 - u, ⟨by linarith [h1.2], by linarith [h1.1]⟩, Or.inl ⟨?_,
        iff_of_false (not_le.2 hs) (not_le.2 (by linarith))⟩⟩
      rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub, h2]
    · refine ⟨u, ⟨h1.1, by linarith [h1.2]⟩, Or.inr ⟨?_, hu⟩⟩
      rw [← h2, hu, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hone : ∀ {ρ : ℝ}, 4 * (1 - ρ) = 1 ↔ bornBend (4 * (1 - ρ)) = 1 := fun {ρ} => by
    refine ⟨fun h => by rw [h, bornBend_eq_self (by norm_num)], fun h => ?_⟩
    rcases le_or_gt (1 / 2) (4 * (1 - ρ)) with h' | h'
    · rwa [bornBend_eq_self h'] at h
    · have := monotone_bornBend h'.le
      rw [bornBend_eq_self le_rfl, h] at this
      norm_num at this
  have hhalf : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → Real.sin (Real.pi * s) = 1 → s = 1 / 2 := by
    intro s hs h
    rcases eq_or_eq_one_sub hs h with ⟨e, -⟩ | ⟨e, -⟩
    all_goals
      rw [e, Real.arcsin_one]
      field_simp
    ring
  -- forwards and backwards
  have hfwd : ∀ ρ ∈ Icc (3 / 4 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ)) →
      ∃ s' ∈ Icc (0 : ℝ) 1, bornRadius s' = ρ ∧ ∀ t,
        f (ρ • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))) =
          ρ • (T i (t, bornArc k i s') : EuclideanSpace ℝ (Fin 4)) ∧
        tangentMap (𝓡 4) (𝓡 4) f (radialField ρ (T.parallelField (bornArc k i s) Complex.I i t)) =
          radialField ρ (T.parallelField (bornArc k i s') Complex.I i t) := by
    intro ρ hρ s hs hsin
    obtain ⟨s', hs', ⟨hsin', hside⟩ | ⟨ha, -⟩⟩ :=
      hto s (4 * (1 - ρ)) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    · exact ⟨s', hs', by rw [bornRadius, hsin']; ring, hmove ρ hρ s hs s' hs' hsin hsin' hside⟩
    · have h1 : Real.sin (Real.pi * (1 / 2)) = 4 * (1 - ρ) := by
        rw [ha, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have e := hhalf hs (hsin.trans (hone.1 ha))
      exact ⟨1 / 2, by norm_num, by rw [bornRadius, h1]; ring,
        hmove ρ hρ s hs _ (by norm_num) hsin h1 (by rw [e])⟩
  have hbwd : ∀ s' ∈ Icc (0 : ℝ) 1, bornRadius s' ∈ Icc (3 / 4 : ℝ) 1 ∧
      ∃ s ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s) = bornBend (4 * (1 - bornRadius s')) ∧ ∀ t,
        f (bornRadius s' • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))) =
          bornRadius s' • (T i (t, bornArc k i s') : EuclideanSpace ℝ (Fin 4)) ∧
        tangentMap (𝓡 4) (𝓡 4) f
            (radialField (bornRadius s') (T.parallelField (bornArc k i s) Complex.I i t)) =
          radialField (bornRadius s') (T.parallelField (bornArc k i s') Complex.I i t) := by
    intro s' hs'
    have h0 : 0 ≤ Real.sin (Real.pi * s') := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hs'.1) (mul_le_of_le_one_right Real.pi_pos.le hs'.2)
    have h1 := Real.sin_le_one (Real.pi * s')
    have hρ : bornRadius s' ∈ Icc (3 / 4 : ℝ) 1 :=
      ⟨by rw [bornRadius]; linarith, by rw [bornRadius]; linarith⟩
    have hsin' : Real.sin (Real.pi * s') = 4 * (1 - bornRadius s') := by rw [bornRadius]; ring
    have hA : bornBend (4 * (1 - bornRadius s')) ∈ Icc (0 : ℝ) 1 := ⟨bornBend_nonneg _, by
      have := monotone_bornBend (show 4 * (1 - bornRadius s') ≤ 1 by linarith)
      rwa [bornBend_eq_self (by norm_num : (1 / 2 : ℝ) ≤ 1)] at this⟩
    refine ⟨hρ, ?_⟩
    obtain ⟨s, hs, ⟨hsin, hside⟩ | ⟨ha, -⟩⟩ := hto s' _ hA
    · exact ⟨s, hs, hsin, hmove _ hρ s hs s' hs' hsin hsin' hside.symm⟩
    · have h2 : Real.sin (Real.pi * (1 / 2)) = bornBend (4 * (1 - bornRadius s')) := by
        rw [ha, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have e := hhalf hs' (hsin'.trans (hone.2 ha))
      exact ⟨1 / 2, by norm_num, h2, hmove _ hρ _ (by norm_num) s' hs' h2 hsin' (by rw [e])⟩
  refine ⟨f, hfo, hfn, hfs, fun a t ρ hρ => ?_, ?_, ?_⟩
  · have hev := translate_near (d₁ := 0) (d₂ := 0) (hΦ a.1)
      (s₁ := schedule (bornBend (4 * (1 - ρ)))) (s₂ := schedule (4 * (1 - ρ)))
      (by simpa using hold a _) (by simpa using hold a _)
    simp only [add_zero, sub_zero] at hev
    have e := hfv a.1 ρ hρ t a.point 0 Complex.I
      (mem_ball_zero_iff.1 (by
        obtain ⟨j, x | x⟩ := a <;>
          simp [Strand.point, abs_of_pos (copyRadius_mem_Ioo _).1, (copyRadius_mem_Ioo _).2]))
      (by simpa only [add_zero] using hev)
    rw [add_zero] at e
    exact ⟨congrArg Bundle.TotalSpace.proj e, e⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨t, ρ, hρ, s, hs, hsin, rfl⟩, rfl⟩
      obtain ⟨s', hs', hr', hm⟩ := hfwd ρ hρ s hs hsin
      exact ⟨t, s', hs', by rw [hr']; exact (hm t).1⟩
    · rintro ⟨t, s', hs', rfl⟩
      obtain ⟨hρ, s, hs, hsin, hm⟩ := hbwd s' hs'
      exact ⟨_, ⟨t, _, hρ, s, hs, hsin, rfl⟩, (hm t).1⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨t, ρ, hρ, s, hs, hsin, rfl⟩, rfl⟩
      obtain ⟨s', hs', hr', hm⟩ := hfwd ρ hρ s hs hsin
      exact ⟨t, s', hs', by rw [hr']; exact (hm t).2⟩
    · rintro ⟨t, s', hs', rfl⟩
      obtain ⟨hρ, s, hs, hsin, hm⟩ := hbwd s' hs'
      exact ⟨_, ⟨t, _, hρ, s, hs, hsin, rfl⟩, (hm t).2⟩

end Lasagna.BornSphere

end
