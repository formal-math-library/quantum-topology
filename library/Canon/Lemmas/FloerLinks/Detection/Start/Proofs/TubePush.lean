/-
Lemmas only: the thick surface is pushed off the tube of the knot along the Seifert surface.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet
import Mathlib.Topology.Homotopy.Basic

/-!
# Pushing the thick surface out of the tubes

In each disc of the tube the thick surface is a star about the centre, thin about the positive
axis outside the unit disc.  The chord from a point to the point of the axis at the same radius
stays in it, and so does the axis.  So, damped beyond a radius, the chords and then the axis push
the thick surface to its part above a small height, fixing the part above three times that height.

## Main definitions

* `FloerLinks.Detection.IsTubeAngle`

## Main results

* `FloerLinks.Detection.exists_thickPush_of_isTubeAngle`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FloerLinks.Detection

/-- The squared distance from one of the direction of a nonzero complex number. -/
theorem normSq_div_norm_sub_one {w : ℂ} (hw : w ≠ 0) :
    Complex.normSq (w / (‖w‖ : ℂ) - 1) = 2 - 2 * (w.re / ‖w‖) := by
  have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h2 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.one_re, Complex.one_im]
  field_simp
  linear_combination h2

/-- The point at time `t` on the chord from `w` to the point of the positive axis at its radius. -/
def chord (t : ℝ) (w : ℂ) : ℂ := w + (t : ℂ) * ((‖w‖ : ℂ) - w)

/-- The chord is no longer than the radius and turns towards the axis. -/
theorem chord_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖chord t w‖ ≤ ‖w‖ ∧ w.re ≤ (chord t w).re ∧
      w.re * ‖chord t w‖ ≤ (chord t w).re * ‖w‖ := by
  obtain ⟨ht0, ht1⟩ := ht
  have hn : ‖chord t w‖ ≤ ‖w‖ := by
    have h : chord t w = ((1 - t : ℝ) : ℂ) * w + ((t * ‖w‖ : ℝ) : ℂ) := by
      simp only [chord]; push_cast; ring
    rw [h]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (mul_nonneg ht0 (norm_nonneg w))]
    ring
  have hre : (chord t w).re = w.re + t * (‖w‖ - w.re) := by simp [chord]
  have him : (chord t w).im = (1 - t) * w.im := by simp [chord]; ring
  have hrew := Complex.abs_re_le_norm w
  have hr : w.re ≤ ‖w‖ := (le_abs_self _).trans hrew
  refine ⟨hn, by rw [hre]; nlinarith, ?_⟩
  rcases le_or_gt 0 w.re with hp | hp
  · calc w.re * ‖chord t w‖ ≤ w.re * ‖w‖ := mul_le_mul_of_nonneg_left hn hp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hre]; nlinarith) (norm_nonneg w)
  rcases le_or_gt 0 (chord t w).re with hq | hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hp.le (norm_nonneg _)).trans
      (mul_nonneg hq (norm_nonneg _))
  -- both real parts are negative: compare the squares
  have hsq : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha : -(chord t w).re ≤ (1 - t) * -w.re := by rw [hre]; nlinarith [norm_nonneg w]
  have key : (-(chord t w).re * ‖w‖) ^ 2 ≤ (-w.re * ‖chord t w‖) ^ 2 := by
    rw [mul_pow, mul_pow, hsq, hsq, him]
    have h1 : (-(chord t w).re) ^ 2 ≤ ((1 - t) * -w.re) ^ 2 :=
      pow_le_pow_left₀ (by linarith) ha 2
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg w.im)]
  have := (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
    (mul_nonneg (by linarith) (norm_nonneg _)) two_ne_zero).1 key
  linarith

/-- The damping of the chords: one up to the radius `a`, zero from `b` on. -/
def damp (a b r : ℝ) : ℝ := max 0 (min 1 ((b - r) / (b - a)))

/-- The damping lies between zero and one. -/
theorem damp_mem (a b r : ℝ) : damp a b r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {c ε : ℝ}

/-- Tubes `f`, one disc for each point of `Z`, about the circles left out by the piece `E`, in
which the height is the squared radius less one and the sheet `φ` is the angle. -/
structure IsTubeAngle (E : Piece SphereThree) (φ : SphereThree → ℂ) {Z : Type*}
    [TopologicalSpace Z] (f : Z × ℂ → SphereThree) : Prop where
  /-- The tubes are open and disjointly embedded. -/
  isOpenEmbedding : IsOpenEmbedding f
  /-- The height in a disc. -/
  height_tube : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E.height (f (z, w)) = ‖w‖ ^ 2 - 1
  /-- The sheet in a disc. -/
  angle_tube : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (f (z, w)) = w / (‖w‖ : ℂ)
  /-- Outside the tubes the height is at least one. -/
  one_le_height : ∀ x ∉ f '' (univ ×ˢ ball 0 2), 1 ≤ E.height x

/-- The tube adapted to a Seifert surface is such a tube. -/
theorem isTubeAngle_of_isSurfaceExterior (hX : IsSurfaceExterior F τ E φ) :
    IsTubeAngle E φ (toSphereThree ∘ τ) where
  isOpenEmbedding := isOpenEmbedding_toSphereThree.comp hX.isOpenEmbedding
  height_tube := hX.height_tube
  angle_tube := hX.angle_tube
  one_le_height := hX.one_le_height

variable {Z : Type*} [TopologicalSpace Z] {f : Z × ℂ → SphereThree}

/-- The thick surface in a disc of a tube. -/
theorem cutHeight_tube_nonpos_iff (hX : IsTubeAngle E φ f) (hε : 0 ≤ ε) (z : Z)
    {w : ℂ} (hw : ‖w‖ < 2) :
    E.cutHeight φ ε (f (z, w)) ≤ 0 ↔
      ‖w‖ ≤ 1 ∨ (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) ≤ ε := by
  rw [Piece.cutHeight, hX.height_tube z w hw, sub_nonpos]
  rcases le_or_gt ‖w‖ 1 with h | h
  · refine iff_of_true (le_trans ?_ hε) (Or.inl h)
    exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (by nlinarith [norm_nonneg w])
  · rw [or_iff_right h.not_ge, Piece.cutGauge, hX.angle_tube z w (by linarith) hw,
      normSq_div_norm_sub_one (norm_pos_iff.1 (by linarith))]

/-- **The thick surface is pushed off the tubes**, fixing its part at heights from `3 c` on. -/
theorem exists_thickPush_of_isTubeAngle [CompactSpace Z] (hX : IsTubeAngle E φ f) (hc : 0 < c)
    (hc1 : 3 * c < 1)
    (hε : 0 < ε)
    (hεc : ε * √(1 + 2 * c) ≤ 4 * c * (√(1 + 2 * c) - √(1 + c))) :
    ∃ Φ : C({x | E.cutHeight φ ε x ≤ 0}, {x | E.cutHeight φ ε x ≤ 0}),
      (ContinuousMap.id _).Homotopic Φ ∧ (∀ x, c ≤ E.height (Φ x).1) ∧
        ∀ x, 3 * c ≤ E.height x.1 → Φ x = x := by
  have hf : IsOpenEmbedding f := hX.isOpenEmbedding
  set r₀ := √(1 + c)
  set r₁ := √(1 + 2 * c)
  set r₂ := √(1 + 3 * c)
  have hr₀ : r₀ ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have hr₁ : r₁ ^ 2 = 1 + 2 * c := Real.sq_sqrt (by linarith)
  have hr₂ : r₂ ^ 2 = 1 + 3 * c := Real.sq_sqrt (by linarith)
  have hn₀ : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hn₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hn₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have h01 : r₀ < r₁ := by nlinarith
  have h12 : r₁ < r₂ := by nlinarith
  have h22 : r₂ < 2 := by nlinarith
  have h10 : 1 < r₀ := by nlinarith
  set D : Set (Z × ℂ) := univ ×ˢ closedBall 0 r₂
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  have hnD : ∀ p ∉ D, r₂ < ‖p.2‖ := fun p hp => by simpa [D] using hp
  set g₁ : I → Z × ℂ → Z × ℂ := fun t p => (p.1, chord (t * damp r₁ r₂ ‖p.2‖) p.2)
  set g₂ : I → Z × ℂ → Z × ℂ :=
    fun t p => (p.1, p.2 + ((t * max 0 (r₀ - ‖p.2‖) : ℝ) : ℂ))
  have hid₁ : ∀ t, ∀ p ∉ D, g₁ t p = p := fun t p hp => by
    have h : (r₂ - ‖p.2‖) / (r₂ - r₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hnD p hp]) (by linarith)
    simp [g₁, chord, damp, max_eq_left ((min_le_right 1 _).trans h)]
  have hid₂ : ∀ t, ∀ p ∉ D, g₂ t p = p := fun t p hp => by
    simp [g₂, max_eq_left (show r₀ - ‖p.2‖ ≤ 0 by linarith [hnD p hp])]
  have hg₁ : Continuous fun q : I × (Z × ℂ) => g₁ q.1 q.2 := by
    simp only [g₁, chord, damp]
    fun_prop
  have hg₂ : Continuous fun q : I × (Z × ℂ) => g₂ q.1 q.2 := by
    simp only [g₂]
    fun_prop
  let H₁ : I × SphereThree → SphereThree := fun q => extend f (f ∘ g₁ q.1) id q.2
  let H₂ : I × SphereThree → SphereThree := fun q => extend f (f ∘ g₂ q.1) id q.2
  have hH₁ : Continuous H₁ := continuous_extend_family hf hD hid₁ hg₁
  have hH₂ : Continuous H₂ := continuous_extend_family hf hD hid₂ hg₂
  have hin₁ : ∀ t p, H₁ (t, f p) = f (g₁ t p) := fun t p => hf.injective.extend_apply _ _ p
  have hin₂ : ∀ t p, H₂ (t, f p) = f (g₂ t p) := fun t p => hf.injective.extend_apply _ _ p
  -- a point is fixed, or it lies in the tube inside the radius `r₂`
  have hsplit : ∀ x, (∀ t, H₁ (t, x) = x) ∧ (∀ t, H₂ (t, x) = x) ∧ 3 * c ≤ E.height x ∨
      ∃ z w, ‖w‖ < r₂ ∧ x = f (z, w) := by
    intro x
    by_cases h : ∃ z w, ‖w‖ < r₂ ∧ x = f (z, w)
    · exact Or.inr h
    push Not at h
    refine Or.inl ?_
    by_cases hx : x ∈ range f
    · obtain ⟨⟨z, w⟩, rfl⟩ := hx
      have hw : r₂ ≤ ‖w‖ := not_lt.1 fun hlt => h z w hlt rfl
      refine ⟨fun t => ?_, fun t => ?_, ?_⟩
      · rw [hin₁]
        have h' : (r₂ - ‖w‖) / (r₂ - r₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        simp [g₁, chord, damp, max_eq_left ((min_le_right 1 _).trans h')]
      · rw [hin₂]
        simp [g₂, max_eq_left (show r₀ - ‖w‖ ≤ 0 by linarith)]
      · rcases lt_or_ge ‖w‖ 2 with h2 | h2
        · rw [show E.height (f (z, w)) = _ from hX.height_tube z w h2]
          nlinarith
        · have := hX.one_le_height (f (z, w)) fun ⟨q, ⟨_, hq⟩, e⟩ => by
            rw [hf.injective e, mem_ball_zero_iff] at hq
            exact hq.not_ge h2
          linarith
    · refine ⟨fun t => extend_apply' _ _ _ hx, fun t => extend_apply' _ _ _ hx, ?_⟩
      have := hX.one_le_height x fun ⟨q, _, e⟩ => hx ⟨q, e⟩
      linarith
  -- the chords stay in the thick surface
  have hV₁ : ∀ t x, E.cutHeight φ ε x ≤ 0 → E.cutHeight φ ε (H₁ (t, x)) ≤ 0 := by
    intro t x hx
    rcases hsplit x with ⟨h, -, -⟩ | ⟨z, w, hw, rfl⟩
    · rwa [h]
    rw [hin₁]
    set s := (t : ℝ) * damp r₁ r₂ ‖w‖
    have hd := damp_mem r₁ r₂ ‖w‖
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.2.1 hd.1, mul_le_one₀ t.2.2 hd.1 hd.2⟩
    obtain ⟨hn, -, hturn⟩ := chord_bounds hs w
    refine (cutHeight_tube_nonpos_iff hX hε.le z (hn.trans_lt (hw.trans h22))).2 ?_
    rcases le_or_gt ‖chord s w‖ 1 with h1 | h1
    · exact Or.inl h1
    have hw1 : 1 < ‖w‖ := h1.trans_le hn
    refine Or.inr (le_trans ?_
      (((cutHeight_tube_nonpos_iff hX hε.le z (hw.trans h22)).1 hx).resolve_left hw1.not_ge))
    have hdir : w.re / ‖w‖ ≤ (chord s w).re / ‖chord s w‖ := by
      rwa [div_le_div_iff₀ (by linarith) (by linarith)]
    have hone : (chord s w).re / ‖chord s w‖ ≤ 1 :=
      (div_le_one (by linarith)).2 ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    refine mul_le_mul (by linarith) ?_ (by nlinarith) (by linarith)
    nlinarith
  -- after the chords a point is on the axis, or above the height `c`
  have hkey : ∀ z w, ‖w‖ < r₂ → E.cutHeight φ ε (f (z, w)) ≤ 0 →
      r₁ ≤ ‖w‖ ∧ r₀ ≤ ‖(g₁ 1 (z, w)).2‖ ∨ (g₁ 1 (z, w)).2 = (‖w‖ : ℂ) := by
    intro z w hw hx
    rcases le_or_gt ‖w‖ r₁ with h | h
    · refine Or.inr ?_
      have h1 : (1 : ℝ) ≤ (r₂ - ‖w‖) / (r₂ - r₁) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simp [g₁, chord, damp, min_eq_left h1]
    refine Or.inl ⟨h.le, ?_⟩
    have hw1 : 1 < ‖w‖ := lt_trans (h10.trans h01) h
    have hG := ((cutHeight_tube_nonpos_iff hX hε.le z (hw.trans h22)).1 hx).resolve_left hw1.not_ge
    set u := w.re / ‖w‖
    have hu : u ≤ 1 := (div_le_one (by linarith)).2 ((le_abs_self _).trans
        (Complex.abs_re_le_norm _))
    have h2c : (2 - 2 * u) * (2 * c) ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) hG
    have hure : w.re = u * ‖w‖ := by rw [div_mul_cancel₀ _ (by linarith)]
    have hu0 : r₀ ≤ u * r₁ := by
      by_contra hcon
      nlinarith
    have hu' : 0 ≤ u := nonneg_of_mul_nonneg_left (hn₀.trans hu0) (by linarith)
    have hre := (chord_bounds ⟨(damp_mem r₁ r₂ ‖w‖).1, (damp_mem r₁ r₂ ‖w‖).2⟩ w).2.1
    calc r₀ ≤ u * r₁ := hu0
      _ ≤ u * ‖w‖ := mul_le_mul_of_nonneg_left h.le hu'
      _ = w.re := hure.symm
      _ ≤ (chord (damp r₁ r₂ ‖w‖) w).re := hre
      _ ≤ ‖chord (damp r₁ r₂ ‖w‖) w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖(g₁ 1 (z, w)).2‖ := by simp [g₁]
  have hV₂ : ∀ t x, E.cutHeight φ ε x ≤ 0 →
      E.cutHeight φ ε (H₂ (t, H₁ (1, x))) ≤ 0 ∧
        (c ≤ E.height (H₂ (1, H₁ (1, x)))) := by
    intro t x hx
    rcases hsplit x with ⟨h, h', hh⟩ | ⟨z, w, hw, rfl⟩
    · rw [h, h', h']
      exact ⟨hx, by linarith⟩
    have hx₁ := hV₁ 1 _ hx
    have hn₁' : ‖(g₁ 1 (z, w)).2‖ ≤ ‖w‖ := (chord_bounds
      ⟨mul_nonneg zero_le_one (damp_mem r₁ r₂ ‖w‖).1,
        by simpa using (damp_mem r₁ r₂ ‖w‖).2⟩ w).1
    rw [hin₁] at hx₁ ⊢
    rw [hin₂, hin₂]
    set v := (g₁ 1 (z, w)).2
    have hv : g₁ 1 (z, w) = (z, v) := rfl
    rw [hv] at hx₁ ⊢
    have hv2 : ‖v‖ < 2 := by linarith
    rcases hkey z w hw hx with ⟨-, hge⟩ | hax
    · have e : ∀ s, g₂ s (z, v) = (z, v) := fun s => by
        simp [g₂, max_eq_left (show r₀ - ‖v‖ ≤ 0 by linarith)]
      rw [e, e]
      refine ⟨hx₁, ?_⟩
      rw [show E.height (f (z, v)) = _ from hX.height_tube z v hv2]
      nlinarith
    · have hreal : ∀ s : I, g₂ s (z, v) =
          (z, ((‖w‖ + s * max 0 (r₀ - ‖w‖) : ℝ) : ℂ)) := fun s => by
        simp [g₂, show v = (‖w‖ : ℂ) from hax]
      have hbound : ∀ s : I, 0 ≤ ‖w‖ + s * max 0 (r₀ - ‖w‖) ∧
          ‖w‖ + s * max 0 (r₀ - ‖w‖) < 2 := fun s => by
        refine ⟨add_nonneg (norm_nonneg w) (mul_nonneg s.2.1 (le_max_left _ _)), ?_⟩
        have := mul_le_of_le_one_left (le_max_left 0 (r₀ - ‖w‖)) s.2.2
        rcases max_choice 0 (r₀ - ‖w‖) with h | h <;> rw [h] at this ⊢ <;> linarith
      have hnorm : ∀ s : I, ‖((‖w‖ + s * max 0 (r₀ - ‖w‖) : ℝ) : ℂ)‖ =
          ‖w‖ + s * max 0 (r₀ - ‖w‖) := fun s => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hbound s).1]
      rw [hreal, hreal]
      refine ⟨(cutHeight_tube_nonpos_iff hX hε.le z (by rw [hnorm]; exact (hbound t).2)).2 ?_, ?_⟩
      · rcases le_or_gt (‖w‖ + t * max 0 (r₀ - ‖w‖)) 1 with h | h
        · exact Or.inl (by rwa [hnorm])
        · refine Or.inr ?_
          rw [hnorm, Complex.ofReal_re, div_self (by linarith)]
          simpa using hε.le
      · rw [show E.height (f _) = _ from hX.height_tube z _ (by rw [hnorm]; exact (hbound 1).2),
          hnorm]
        have h1 : r₀ ≤ ‖w‖ + (1 : I) * max 0 (r₀ - ‖w‖) := by
          have := le_max_right 0 (r₀ - ‖w‖)
          simp only [Icc.coe_one, one_mul]
          linarith
        nlinarith
  let Φ : C({x | E.cutHeight φ ε x ≤ 0}, {x | E.cutHeight φ ε x ≤ 0}) :=
    ⟨fun x => ⟨H₂ (1, H₁ (1, x.1)), (hV₂ 1 x.1 x.2).1⟩, by fun_prop⟩
  let Φ₁ : C({x | E.cutHeight φ ε x ≤ 0}, {x | E.cutHeight φ ε x ≤ 0}) :=
    ⟨fun x => ⟨H₁ (1, x.1), hV₁ 1 x.1 x.2⟩, by fun_prop⟩
  have hzero₁ : ∀ x, H₁ (0, x) = x := fun x => by
    rcases hsplit x with ⟨h, -, -⟩ | ⟨z, w, -, rfl⟩
    · exact h 0
    · rw [hin₁]; simp [g₁, chord]
  have hzero₂ : ∀ x, H₂ (0, x) = x := fun x => by
    rcases hsplit x with ⟨-, h, -⟩ | ⟨z, w, -, rfl⟩
    · exact h 0
    · rw [hin₂]; simp [g₂]
  refine ⟨Φ, ContinuousMap.Homotopic.trans (g := Φ₁) ⟨?_⟩ ⟨?_⟩, fun x => (hV₂ 1 x.1 x.2).2,
    fun x hx => ?_⟩
  · exact
      { toFun := fun q => ⟨H₁ (q.1, q.2.1), hV₁ q.1 q.2.1 q.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (hzero₁ x.1)
        map_one_left := fun x => rfl }
  · exact
      { toFun := fun q => ⟨H₂ (q.1, H₁ (1, q.2.1)), (hV₂ q.1 q.2.1 q.2.2).1⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (hzero₂ _)
        map_one_left := fun x => rfl }
  · rcases hsplit x.1 with ⟨h, h', -⟩ | ⟨z, w, hw, hxe⟩
    · refine Subtype.ext ?_
      show H₂ (1, H₁ (1, x.1)) = x.1
      rw [h, h']
    · exfalso
      rw [hxe, show E.height (f (z, w)) = _ from hX.height_tube z w (hw.trans h22)] at hx
      nlinarith [norm_nonneg w]

end FloerLinks.Detection

end
