/-
A complex linear field on a rectangle with given edges and rotations at the four ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord

/-!
# Filling a rectangle

Four paths along the edges that are constant near the four ends and differ there by rotations
bound a field on the strip of the rectangle.  Near the two punctures turns by the abscissa in
their coordinates join the three paths of the left edge into one path, which bounds with the right
one a field on the strip, held constant near the punctures.

## Main results

* `FloerTheory.RectangleSigns.exists_rectangle_fill`: the field, exact near the four ends.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The turn by the speeds `θ` at the basis `α`. -/
def puncturedTurn (α : RealLinearMaps d) (θ : Fin d → ℝ) (x : ℝ) : RealLinearMaps d :=
  α * TR.endRotation θ x * Ring.inverse α

/-- Turns are smooth, invertible and complex linear, the turn by zero is the identity, and they
carry the basis to the rotated one, the negative whole turn back to it. -/
theorem puncturedTurn_spec {α : RealLinearMaps d} (hα : IsUnit α ∧ Commute α (Gauge.mulI d))
    (θ : Fin d → ℝ) :
    ContDiff ℝ ∞ (puncturedTurn α θ) ∧
      (∀ x, IsUnit (puncturedTurn α θ x) ∧ Commute (puncturedTurn α θ x) (Gauge.mulI d)) ∧
      puncturedTurn α θ 0 = 1 ∧ (∀ x, puncturedTurn α θ x * α = α * TR.endRotation θ x) ∧
      puncturedTurn α θ (-1) * (α * TR.endRotation θ 1) = α := by
  have hT : ∀ x, puncturedTurn α θ x * α = α * TR.endRotation θ x := fun x => by
    rw [puncturedTurn, mul_assoc, Ring.inverse_mul_cancel _ hα.1, mul_one]
  refine ⟨(contDiff_const.clm_comp (TR.contDiff_endRotation θ)).clm_comp contDiff_const, fun x =>
    ⟨(hα.1.mul (isUnit_endRotation θ x)).mul hα.1.ringInverse,
      (hα.2.mul_left (commute_endRotation θ x)).mul_left (commute_inverse hα.2 hα.1)⟩, ?_, hT, ?_⟩
  · rw [puncturedTurn, TR.endRotation_zero, mul_one, Ring.mul_inverse_cancel _ hα.1]
  · rw [← mul_assoc, hT, mul_assoc]
    suffices h : TR.endRotation θ (-1) * TR.endRotation θ 1 = 1 by rw [h, mul_one]
    ext v : 1
    simpa using TR.endRotation_neg_apply θ 1 v

/-- Opposite turns are inverse to each other. -/
theorem puncturedTurn_mul_neg {α : RealLinearMaps d} (hα : IsUnit α ∧ Commute α (Gauge.mulI d))
    (θ : Fin d → ℝ) (x : ℝ) : puncturedTurn α θ x * puncturedTurn α θ (-x) = 1 := by
  conv_lhs => arg 2; rw [puncturedTurn, mul_assoc]
  rw [← mul_assoc, (puncturedTurn_spec hα θ).2.2.2.1, mul_assoc α, ← mul_assoc (TR.endRotation θ x)]
  suffices h : TR.endRotation θ x * TR.endRotation θ (-x) = 1 by
    rw [h, one_mul, Ring.mul_inverse_cancel _ hα.1]
  ext v : 1
  simpa using TR.endRotation_neg_apply θ (-x) v

/-- **Filling the rectangle.** Paths `a`, `b`, `e` along the three parts of the left edge and `c`
along the right one, constant near the four ends where they differ by rotations of speeds `θ`, are
the edges of a field that is the rotated constants near the ends, the speed at the last end
shifted. -/
theorem exists_rectangle_fill {h R ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {a b c e : ℝ → RealLinearMaps d} {α : Fin 4 → RealLinearMaps d} {θ : Fin 4 → Fin d → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Iio 0)) (hb : ContDiffOn ℝ ∞ b (Ioo 0 h))
    (he : ContDiffOn ℝ ∞ e (Ioi h)) (hc : ContDiff ℝ ∞ c)
    (hau : ∀ t < 0, IsUnit (a t) ∧ Commute (a t) (Gauge.mulI d))
    (hbu : ∀ t ∈ Ioo 0 h, IsUnit (b t) ∧ Commute (b t) (Gauge.mulI d))
    (heu : ∀ t, h < t → IsUnit (e t) ∧ Commute (e t) (Gauge.mulI d))
    (hcu : ∀ t, IsUnit (c t) ∧ Commute (c t) (Gauge.mulI d))
    (hα : ∀ k, IsUnit (α k) ∧ Commute (α k) (Gauge.mulI d))
    (h0 : ∀ t ≤ -R, a t = α 0 ∧ c t = α 0 * TR.endRotation (θ 0) 1)
    (h1b : ∀ t ∈ Ioo 0 ε, b t = α 1)
    (h1a : ∀ t ∈ Ioo (-ε) 0, a t = α 1 * TR.endRotation (θ 1) 1)
    (h2e : ∀ t ∈ Ioo h (h + ε), e t = α 2)
    (h2b : ∀ t ∈ Ioo (h - ε) h, b t = α 2 * TR.endRotation (θ 2) 1)
    (h3 : ∀ t, R ≤ t → e t = α 3 ∧ c t = α 3 * TR.endRotation (θ 3) 1) :
    ∃ (k : ℤ) (W : ℝ × ℝ → RealLinearMaps d) (T : ℝ),
      ContDiffOn ℝ ∞ W (rectangleStrip h) ∧
      (∀ p ∈ rectangleStrip h, IsUnit (W p) ∧ Commute (W p) (Gauge.mulI d)) ∧
      (∀ t, W (1, t) = c t ∧ (t < 0 → W (0, t) = a t) ∧ (t ∈ Ioo 0 h → W (0, t) = b t) ∧
        (h < t → W (0, t) = e t)) ∧
      ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T →
        W p = α j * TR.endRotation (![θ 0, θ 1, θ 2, shiftEnd k (θ 3)] j)
          (rectangleEndCoord h j p).1 := by
  classical
  set δ := min (ε / 2) (min (h / 8) (1 / 8)) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδh : δ ≤ h / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₀, hη₀s, hη₀0, hη₀1, -⟩ := exists_puncture_cut 0 hδ
  obtain ⟨η₁, hη₁s, hη₁0, hη₁1, -⟩ := exists_puncture_cut h hδ
  obtain ⟨l₀, hl₀s, hl₀0, hl₀1, hl₀I⟩ := exists_puncture_cut 0 (half_pos hδ)
  obtain ⟨l₁, hl₁s, hl₁0, hl₁1, hl₁I⟩ := exists_puncture_cut h (half_pos hδ)
  obtain ⟨hT₀s, hT₀u, hT₀0, hT₀α, hT₀m⟩ := puncturedTurn_spec (hα 1) (θ 1)
  obtain ⟨hT₁s, hT₁u, hT₁0, hT₁α, hT₁m⟩ := puncturedTurn_spec (hα 2) (θ 2)
  set T₀ := puncturedTurn (α 1) (θ 1)
  set T₁ := puncturedTurn (α 2) (θ 2)
  have hdist : ∀ c' t : ℝ, dist ((0, t) : ℝ × ℝ) (0, c') = |t - c'| := fun c' t => by
    simp [Prod.dist_eq, Real.dist_eq]
  have hfar : ∀ {η : ℝ × ℝ → ℝ} {c' r : ℝ}, (∀ p, η p ≠ 0 → dist p (0, c') ≤ r) →
      ∀ p : ℝ × ℝ, r < |p.2 - c'| → η p = 0 := fun {η c' r} hη p hp => by
    by_contra hne
    linarith [(abs_le_dist_puncture c' p).2, hη p hne]
  have hright : ∀ {η : ℝ × ℝ → ℝ} {c' r : ℝ}, r < 1 → (∀ p, η p ≠ 0 → dist p (0, c') ≤ r) →
      ∀ t : ℝ, η (1, t) = 0 := fun {η c' r} hr hη t => by
    by_contra hne
    have := (abs_le_dist_puncture c' ((1, t) : ℝ × ℝ)).1.trans (hη _ hne)
    rw [abs_one] at this
    linarith
  have hfarE : ∀ {η : ℝ × ℝ → ℝ} {c' r : ℝ}, (∀ p, η p ≠ 0 → dist p (0, c') ≤ r) →
      ∀ t : ℝ, r < |t - c'| → η (0, t) = 0 := fun hη t ht => hfar hη (0, t) ht
  -- the joined left edge
  set g : ℝ → RealLinearMaps d := fun t =>
    if t < 0 then T₀ (-η₀ (0, t)) * a t else if t = 0 then α 1
    else if t < h then T₁ (-η₁ (0, t)) * b t else if t = h then α 2 else e t with hg
  have hgz : ∀ t, |t - 0| ≤ δ / 2 → g t = α 1 := fun t ht => by
    rw [sub_zero, abs_le] at ht
    simp only [hg]
    split_ifs with a1 a2 a3 a4
    · rw [hη₀1 _ (by rw [hdist, sub_zero, abs_le]; exact ht),
        h1a t ⟨by linarith [ht.1], a1⟩, hT₀m]
    · rfl
    · rw [hfarE hη₁0 t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]), neg_zero, hT₁0,
        one_mul]
      exact h1b t ⟨lt_of_le_of_ne (not_lt.1 a1) (Ne.symm a2), by linarith [ht.2]⟩
    · linarith [ht.2]
    · linarith [ht.2, not_lt.1 a3]
  have hgh : ∀ t, |t - h| ≤ δ / 2 → g t = α 2 := fun t ht => by
    have ht' := abs_le.1 ht
    simp only [hg]
    rw [if_neg (by linarith [ht'.1] : ¬ t < 0), if_neg (by intro e; linarith [ht'.1] : t ≠ 0)]
    split_ifs with a3 a4
    · rw [hη₁1 _ (by rwa [hdist]), h2b t ⟨by linarith [ht'.1], a3⟩, hT₁m]
    · rfl
    · exact h2e t ⟨lt_of_le_of_ne (not_lt.1 a3) (Ne.symm a4), by linarith [ht'.2]⟩
  have hga : ∀ t < 0, g t = T₀ (-η₀ (0, t)) * a t := fun t ht => if_pos ht
  have hgb : ∀ t ∈ Ioo 0 h, g t = T₁ (-η₁ (0, t)) * b t := fun t ht => by
    simp only [hg]
    rw [if_neg ht.1.not_gt, if_neg ht.1.ne', if_pos ht.2]
  have hge : ∀ t, h < t → g t = e t := fun t ht => by
    simp only [hg]
    rw [if_neg (hh.trans ht).not_gt, if_neg (hh.trans ht).ne', if_neg ht.not_gt, if_neg ht.ne']
  have hTs : ∀ {T : ℝ → RealLinearMaps d} {η : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ T → ContDiff ℝ ∞ η →
      ContDiff ℝ ∞ fun t : ℝ => T (-η (0, t)) := fun hT hη =>
    hT.comp (hη.comp (contDiff_const.prodMk contDiff_id)).neg
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun t => by
    have hnear : ∀ {c' : ℝ} {A : RealLinearMaps d},
        (∀ u, |u - c'| ≤ δ / 2 → g u = A) → ContDiffAt ℝ ∞ g c' := fun {c' A} hA => by
      refine (contDiffAt_const (c := A)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds c' (half_pos hδ)] with u hu
      exact hA u (by rwa [Metric.mem_closedBall, Real.dist_eq] at hu)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ((hTs hT₀s hη₀s).contDiffAt.clm_comp
        (ha.contDiffAt (Iio_mem_nhds ht))).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds ht) hga)
    · exact hnear hgz
    rcases lt_trichotomy t h with ht' | rfl | ht'
    · exact ((hTs hT₁s hη₁s).contDiffAt.clm_comp
        (hb.contDiffAt (Ioo_mem_nhds ht ht'))).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht ht') hgb)
    · exact hnear hgh
    · exact (he.contDiffAt (Ioi_mem_nhds ht')).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht') hge)
  have hgu : ∀ t, IsUnit (g t) ∧ Commute (g t) (Gauge.mulI d) := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hga t ht]
      exact ⟨(hT₀u _).1.mul (hau t ht).1, (hT₀u _).2.mul_left (hau t ht).2⟩
    · rw [hgz 0 (by simpa using (half_pos hδ).le)]
      exact hα 1
    rcases lt_trichotomy t h with ht' | rfl | ht'
    · rw [hgb t ⟨ht, ht'⟩]
      exact ⟨(hT₁u _).1.mul (hbu t ⟨ht, ht'⟩).1, (hT₁u _).2.mul_left (hbu t ⟨ht, ht'⟩).2⟩
    · rw [hgh t (by simpa using (half_pos hδ).le)]
      exact hα 2
    · rw [hge t ht']
      exact heu t ht'
  set R' := max R (h + 1) with hR'
  have hR'R : R ≤ R' := le_max_left _ _
  have hR'h : h + 1 ≤ R' := le_max_right _ _
  have hends : ∀ t, (t ≤ -R' → g t = α 0 ∧ c t = α 0 * TR.endRotation (θ 0) 1) ∧
      (R' ≤ t → g t = α 3 ∧ c t = α 3 * TR.endRotation (θ 3) 1) := fun t => by
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨e0, e0'⟩ := h0 t (by linarith)
      have hfar' : δ < |t - 0| := by rw [abs_of_neg (by linarith)]; linarith
      rw [hga t (by linarith), hfarE hη₀0 t hfar', neg_zero, hT₀0, one_mul]
      exact ⟨e0, e0'⟩
    · rw [hge t (by linarith)]
      exact h3 t (by linarith)
  obtain ⟨k, W₀, hW₀s, hW₀u, hW₀e, -, -, hW₀st⟩ := exists_fill (a := fun p => g p.2)
    (b := fun p => c p.2) (am := α 0) (ap := α 3) (θm := θ 0) (θp := θ 3)
    (hgs.comp contDiff_snd) (hc.comp contDiff_snd) (fun _ => rfl) (fun _ => rfl)
    (fun p => hgu p.2) (fun p => hcu p.2)
    ((EndLimit.const (α 0) (-1)).congr (T₀ := R') fun p _ hT =>
      ((hends p.2).1 (le_neg.1 (by simpa using hT))).1)
    ((EndLimit.const _ (-1)).congr (T₀ := R') fun p _ hT =>
      ((hends p.2).1 (le_neg.1 (by simpa using hT))).2)
    ((EndLimit.const (α 3) 1).congr (T₀ := R') fun p _ hT =>
      ((hends p.2).2 (by simpa using hT)).1)
    ((EndLimit.const _ 1).congr (T₀ := R') fun p _ hT =>
      ((hends p.2).2 (by simpa using hT)).2)
    (hα 0).1 (hα 3).1 rfl rfl
  obtain ⟨R'', hR''⟩ := hW₀st R' hends
  -- the collapse at the punctures and the turns
  set κ : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((1 - l₀ p - l₁ p) * p.1, p.2 - l₀ p * p.2 - l₁ p * (p.2 - h)) with hκ
  have hκs : ContDiff ℝ ∞ κ :=
    (((contDiff_const.sub hl₀s).sub hl₁s).mul contDiff_fst).prodMk
      ((contDiff_snd.sub (hl₀s.mul contDiff_snd)).sub
        (hl₁s.mul (contDiff_snd.sub contDiff_const)))
  have hdisj : ∀ p : ℝ × ℝ, dist p (0, (0 : ℝ)) ≤ δ → dist p (0, h) ≤ δ → False := fun p a b => by
    linarith [abs_le.1 ((abs_le_dist_puncture 0 p).2.trans a),
      abs_le.1 ((abs_le_dist_puncture h p).2.trans b)]
  have hκm : ∀ p ∈ rectangleStrip h, κ p ∈ strip := fun p hp => by
    obtain ⟨⟨hs0, hs1⟩, -⟩ := hp.1
    obtain ⟨a0, a1⟩ := hl₀I p
    obtain ⟨b0, b1⟩ := hl₁I p
    have hle : l₀ p + l₁ p ≤ 1 := by
      by_cases ha' : l₀ p = 0
      · linarith
      by_cases hb' : l₁ p = 0
      · linarith
      exact (hdisj p ((hl₀0 p ha').trans (by linarith)) ((hl₁0 p hb').trans (by linarith))).elim
    exact ⟨⟨by simp only [hκ]; nlinarith, by simp only [hκ]; nlinarith⟩, trivial⟩
  have hx : ∀ {η : ℝ × ℝ → ℝ} {c' : ℝ}, c' = 0 ∨ c' = h → ContDiff ℝ ∞ η →
      ContDiffOn ℝ ∞ (fun p => η p * (cornerCoordAt c' p).1) (rectangleStrip h) :=
    fun {η c'} hc' hη => by
    refine hη.contDiffOn.mul ?_
    rcases hc' with rfl | rfl
    · exact contDiffOn_cornerCoord_rectangle.1.fst.congr fun p _ => by rw [cornerCoordAt_zero]
    · exact contDiffOn_cornerCoord_rectangle.2.fst
  set x₀ : ℝ × ℝ → ℝ := fun p => η₀ p * (cornerCoordAt 0 p).1 with hx₀
  set x₁ : ℝ × ℝ → ℝ := fun p => η₁ p * (cornerCoordAt h p).1 with hx₁
  obtain ⟨R₀, hR₀, -, -, hclose⟩ :=
    exists_rectangleEndPoint hh (ε := δ / 4) (by linarith)
  refine ⟨k, fun p => T₀ (x₀ p) * T₁ (x₁ p) * W₀ (κ p), max R'' R₀,
    ((hT₀s.comp_contDiffOn (hx (Or.inl rfl) hη₀s)).clm_comp
      (hT₁s.comp_contDiffOn (hx (Or.inr rfl) hη₁s))).clm_comp (hW₀s.comp hκs.contDiffOn hκm),
    fun p hp => ⟨((hT₀u _).1.mul (hT₁u _).1).mul (hW₀u _ (hκm p hp)).1,
      ((hT₀u _).2.mul_left (hT₁u _).2).mul_left (hW₀u _ (hκm p hp)).2⟩, fun t => ?_,
    fun j p hp hj => ?_⟩
  · have hl : ∀ t : ℝ, W₀ (κ (0, t)) = g t := fun t => by
      have e : κ (0, t) = (0, t - l₀ (0, t) * t - l₁ (0, t) * (t - h)) := by simp [hκ]
      rw [e, (hW₀e _).1]
      show g _ = g t
      by_cases ha' : l₀ (0, t) = 0
      · by_cases hb' : l₁ (0, t) = 0
        · simp [ha', hb']
        have hd := hl₁0 _ hb'
        rw [hdist] at hd
        rw [ha', hgh t hd, hgh]
        refine le_trans ?_ hd
        rw [show t - 0 * t - l₁ (0, t) * (t - h) - h = (1 - l₁ (0, t)) * (t - h) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hl₁I _).2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hl₁I (0, t)).1])
      · have hd := hl₀0 _ ha'
        have hb' : l₁ (0, t) = 0 := by
          by_contra hb'
          exact hdisj _ (hd.trans (by linarith)) ((hl₁0 _ hb').trans (by linarith))
        rw [hdist] at hd
        rw [hb', hgz t hd, hgz]
        refine le_trans ?_ hd
        rw [show t - l₀ (0, t) * t - 0 * (t - h) - 0 = (1 - l₀ (0, t)) * (t - 0) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hl₀I _).2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hl₀I (0, t)).1])
    have hu : ∀ {c' u : ℝ}, c' < u → (cornerCoordAt c' ((0, u) : ℝ × ℝ)).1 = 0 :=
      fun {c' u} hu => by
      simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
      exact cornerCoord_fst_upper (by linarith)
    have hd : ∀ {c' u : ℝ}, u < c' → (cornerCoordAt c' ((0, u) : ℝ × ℝ)).1 = 1 :=
      fun {c' u} hu => by
      simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
      exact cornerCoord_fst_lower (by linarith)
    refine ⟨?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
    · have e : κ (1, t) = (1, t) := by
        simp [hκ, hright (by linarith) hl₀0 t, hright (by linarith) hl₁0 t]
      simp only [hx₀, hx₁, hright (by linarith) hη₀0 t, hright (by linarith) hη₁0 t, zero_mul,
        hT₀0, hT₁0, e, one_mul]
      exact (hW₀e t).2
    · have hfar' : δ < |t - h| := by rw [abs_of_neg (by linarith)]; linarith
      simp only [hx₀, hx₁, hd ht, hd (ht.trans hh), mul_one, hl, hga t ht,
        hfarE hη₁0 t hfar', hT₁0]
      rw [← mul_assoc]
      suffices h' : T₀ (η₀ (0, t)) * T₀ (-η₀ (0, t)) = 1 by rw [h', one_mul]
      exact puncturedTurn_mul_neg (hα 1) _ _
    · simp only [hx₀, hx₁, hu ht.1, hd ht.2, mul_zero, mul_one, hT₀0, one_mul, hl, hgb t ht]
      rw [← mul_assoc, puncturedTurn_mul_neg (hα 2), one_mul]
    · simp only [hx₀, hx₁, hu ht, hu (hh.trans ht), mul_zero, hT₀0, hT₁0, one_mul, hl, hge t ht]
  · have hjR : (rectangleEndCoord h j p).2 ≤ -R'' :=
      hj.trans (neg_le_neg (le_max_left _ _))
    have hjR₀ : (rectangleEndCoord h j p).2 ≤ -R₀ :=
      hj.trans (neg_le_neg (le_max_right _ _))
    have hfarW : δ < |p.2 - 0| → δ < |p.2 - h| →
        T₀ (x₀ p) * T₁ (x₁ p) * W₀ (κ p) = W₀ p := fun f0 f1 => by
      simp [hx₀, hx₁, hκ, hfar hη₀0 p f0, hfar hη₁0 p f1, hfar hl₀0 p (by linarith),
        hfar hl₁0 p (by linarith), hT₀0, hT₁0]
    fin_cases j <;> simp [rectangleEndCoord] at hjR hjR₀ ⊢
    · rw [hfarW (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)]
      exact (hR'' p.1 p.2).1 hjR
    · have hn := (hclose p hp).1 (by simpa [rectangleEndCoord] using hjR₀)
      have hd : dist p (0, (0 : ℝ)) ≤ δ / 4 := by
        rw [Prod.mk_zero_zero, dist_zero_right]
        exact hn.le
      have f1 : δ < |p.2 - h| := by
        have := abs_le.1 ((abs_le_dist_puncture 0 p).2.trans hd)
        rw [abs_of_neg (by linarith)]
        linarith
      have eκ : κ p = (0, 0) := by
        simp [hκ, hl₀1 p (by linarith), hfar hl₁0 p (by linarith)]
      simp only [hx₁, hx₀, hfar hη₁0 p f1, hη₀1 p (by linarith), zero_mul, hT₁0, one_mul, mul_one,
        cornerCoordAt_zero, eκ, (hW₀e 0).1]
      rw [hgz 0 (by simpa using (half_pos hδ).le), hT₀α]
    · have hn := (hclose p hp).2 (by simpa [rectangleEndCoord] using hjR₀)
      have hd : dist p (0, h) ≤ δ / 4 := by
        rw [dist_eq_norm, show p - (0, h) = p + (0, -h) by ext <;> simp [sub_eq_add_neg]]
        exact hn.le
      have f0 : δ < |p.2 - 0| := by
        have := abs_le.1 ((abs_le_dist_puncture h p).2.trans hd)
        rw [abs_of_pos (by linarith)]
        linarith
      have eκ : κ p = (0, h) := by
        simp [hκ, hl₁1 p (by linarith), hfar hl₀0 p (by linarith)]
      simp only [hx₀, hx₁, hfar hη₀0 p f0, hη₁1 p (by linarith), zero_mul, hT₀0, one_mul, eκ,
        (hW₀e h).1]
      rw [hgh h (by simpa using (half_pos hδ).le), hT₁α]
    · rw [hfarW (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)]
      exact (hR'' p.1 p.2).2 (by linarith)

end FloerTheory.RectangleSigns

end
