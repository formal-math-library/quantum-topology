/-
The points and co-orientations of a glued surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Glued
import Canon.Lemmas.Lasagna.GlTwo.Coned.GlueInverse
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Rescale
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Union

/-!
# Points of a glued surface

In the ball of the cone point a glued surface is the image of the inner one, and from height `3/4`
of the inner one on it is the outer surface.  Below the caps its cones are those of the two parts,
whatever the radii of their balls, and its co-orientation is that of the parts.

## Main definitions and results

* `Lasagna.GlTwo.ConedSurface.mem_of_scaled`: cones with the same small pieces are the same.
* `IsGlued.scaling`: the scalings that put the inner surface in place.
* `IsGlued.mem_iff_high`, `IsGlued.mem_sect_inl`, `IsGlued.mem_sect_inr`: the points.
* `IsGlued.pairDet_inner`: the co-orientation.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- Values of a second pair of equations of the zero set of a submersion are combinations. -/
theorem pairDet_eq_mul_of_zeroSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G G' : E → ℝ × ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hG' : ContDiffOn ℝ ∞ G' U) {x : E} (hx : x ∈ U) (h0 : G x = 0)
    (hs : Function.Surjective (fderiv ℝ G x)) (hz : ∀ y ∈ U, G y = 0 → G' y = 0) (a b u v : E)
    (hu : fderiv ℝ G x u = (1, 0)) (hv : fderiv ℝ G x v = (0, 1)) :
    pairDet (fderiv ℝ G' x a) (fderiv ℝ G' x b) =
      pairDet (fderiv ℝ G x a) (fderiv ℝ G x b) * pairDet (fderiv ℝ G' x u) (fderiv ℝ G' x v) := by
  have key : ∀ w, fderiv ℝ G' x w =
      (fderiv ℝ G x w).1 • fderiv ℝ G' x u + (fderiv ℝ G x w).2 • fderiv ℝ G' x v := fun w => by
    rw [← sub_eq_zero, ← map_smul, ← map_smul, ← map_add, ← map_sub]
    refine fderiv_eq_zero_of_zeroSet hU hG hG' hx h0 hs hz ?_
    simp only [map_sub, map_add, map_smul, hu, hv]
    ext <;> simp
  rw [key a, key b, pairDet_combination]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Cones with the same small pieces are the same below the caps.** -/
theorem ConedSurface.mem_of_scaled {ι ι' : Type} (X₁ : ConedSurface P ι) (X₂ : ConedSurface P ι')
    {p : P} {i : ι} {j : ι'} {z₁ z₂ : R3 × ℝ} (hz : timePoint p z₁ ∈ X₁.carrier)
    (hd : dist z₁ (X₁.centre i p) < X₁.eta p)
    (htr : ∀ᶠ s in 𝓝[>] (0 : ℝ), timePoint p (X₁.centre i p + s • (z₁ - X₁.centre i p)) ∈ X₁.carrier →
      timePoint p (X₂.centre j p + s • (z₂ - X₂.centre j p)) ∈ X₂.carrier)
    (hcap : z₂.2 < (X₂.centre j p).2 + X₂.capOf p) :
    timePoint p z₂ ∈ X₂.carrier ∧ dist z₂ (X₂.centre j p) < X₂.eta p := by
  set c₁ := X₁.centre i p
  set c₂ := X₂.centre j p
  have hev : ∀ (d : ℝ) (e : ℝ), 0 < e → ∀ᶠ s in 𝓝[>] (0 : ℝ), s * d < e := fun d e he =>
    (continuousAt_id.mul continuousAt_const).mono_left nhdsWithin_le_nhds |>.eventually
      (Iio_mem_nhds (by simpa using he))
  obtain ⟨s, ⟨⟨h₁, h₂⟩, htr⟩, hs⟩ := (((hev (dist z₁ c₁) _ (X₁.eta_pos' p)).and
    (hev (dist z₂ c₂) _ (X₂.eta_pos' p))).and htr |>.and self_mem_nhdsWithin).exists
  have hs0 : (0 : ℝ) < s := hs
  have hy := htr (X₁.scale' p i z₁ hz hd s hs0 h₁)
  have hdy : dist (c₂ + s • (z₂ - c₂)) c₂ = s * dist z₂ c₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, dist_eq_norm]
  have hab : X₂.tilt p * dist (c₂ + s • (z₂ - c₂)) c₂ ≤ (c₂ + s • (z₂ - c₂)).2 - c₂.2 :=
    X₂.above' p j _ hy (hdy.trans_lt h₂)
  rw [hdy, show (c₂ + s • (z₂ - c₂)).2 - c₂.2 = s * (z₂.2 - c₂.2) by simp] at hab
  have hle : X₂.tilt p * dist z₂ c₂ ≤ z₂.2 - c₂.2 :=
    le_of_mul_le_mul_left (by linarith) hs0
  have hd₂ : dist z₂ c₂ < X₂.eta p := lt_of_mul_lt_mul_left
    (show X₂.tilt p * dist z₂ c₂ < X₂.tilt p * X₂.eta p by
      nlinarith [(X₂.capOf_le p).2, X₂.capOf_pos p]) (X₂.tilt_pos' p).le
  refine ⟨?_, hd₂⟩
  have := X₂.scale' p j _ hy (hdy.trans_lt h₂) s⁻¹ (inv_pos.2 hs0)
    (by rwa [hdy, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul])
  rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, add_sub_cancel] at this

namespace IsGlued

variable {ι₁ ι₂ : Type} {X : ConedSurface P (ι₁ ⊕ ι₂)} {Y : ConedSurface P (Option ι₂)}
  {Z : ConedSurface P ι₁} {b δ : P → ℝ} (h : IsGlued X Y Z b δ)

/-- The scalings that put the inner surface in place. -/
def scaling : LevelScaling P where
  origin p := ((Y.centre none p).1, (Y.centre none p).2 + b p)
  origin_contDiff' := (contDiff_fst.comp (Y.centre_contDiff' none)).prodMk
    ((contDiff_snd.comp (Y.centre_contDiff' none)).add h.size_contDiff)
  factor p := b p * δ p
  factor_contDiff' := h.size_contDiff.mul h.ratio_contDiff
  factor_pos' p := mul_pos (h.size_pos p) (h.ratio_pos p).1
  spread q := b q.1 * δ q.1 * glueSpread (δ q.1) q.2
  spread_contDiff' := ((h.size_contDiff.comp contDiff_fst).mul
    (h.ratio_contDiff.comp contDiff_fst)).mul (contDiff_glueSpread
      (h.ratio_contDiff.comp contDiff_fst) (fun q => (h.ratio_pos q.1).1.ne') contDiff_snd)
  spread_pos' q := mul_pos (mul_pos (h.size_pos q.1) (h.ratio_pos q.1).1)
    (glueSpread_pos (h.ratio_pos q.1).1 (h.ratio_pos q.1).2 q.2)

include h

theorem glue_glueInv (p : P) (z : R3 × ℝ) :
    glueMap (Y.centre none p) (b p) (δ p) (glueInv (Y.centre none p) (b p) (δ p) z) = z :=
  glueMap_glueInv (h.size_pos p) (h.ratio_pos p).1 (h.ratio_pos p).2 z

theorem glueInv_glue (p : P) (w : R3 × ℝ) :
    glueInv (Y.centre none p) (b p) (δ p) (glueMap (Y.centre none p) (b p) (δ p) w) = w :=
  glueInv_glueMap (h.size_pos p) (h.ratio_pos p).1 (h.ratio_pos p).2 w

theorem back_scaling (p : P) :
    h.scaling.back p = glueInv (Y.centre none p) (b p) (δ p) := funext fun z => by
  have e : h.scaling.toPoint p (glueInv (Y.centre none p) (b p) (δ p) z) = z := by
    conv_rhs => rw [← h.glue_glueInv p z]
    refine Prod.ext rfl ?_
    simp only [LevelScaling.toPoint, scaling, glueMap]
    ring
  rw [← congrArg (h.scaling.back p) e, LevelScaling.back_toPoint]

theorem pull_scaling (x : (P × ℝ) × R3) :
    h.scaling.pull id x =
      timePoint x.1.1 (glueInv (Y.centre none x.1.1) (b x.1.1) (δ x.1.1) (x.2, x.1.2)) := by
  rw [← h.back_scaling]
  rfl

theorem snd_glueInv_lt_iff (p : P) (z : R3 × ℝ) (a : ℝ) :
    (glueInv (Y.centre none p) (b p) (δ p) z).2 < a ↔
      z.2 < (Y.centre none p).2 + b p * (1 + δ p * a) := by
  rw [← h.back_scaling]
  refine h.scaling.time_lt_iff.trans ?_
  simp only [scaling]
  rw [show (Y.centre none p).2 + b p + b p * δ p * a =
    (Y.centre none p).2 + b p * (1 + δ p * a) by ring]

/-- An inner point at a positive height of the cap. -/
theorem lt_of_mem {p : P} {w : R3 × ℝ} (hw : timePoint p w ∈ Z.carrier) :
    (Y.centre none p).2 < (glueMap (Y.centre none p) (b p) (δ p) w).2 :=
  lt_add_of_pos_right _ (mul_pos (h.size_pos p) (h.above _ hw))

/-- In the ball the surface is over the inner one. -/
theorem mem_iff_inner {p : P} {z : R3 × ℝ} (hz : dist z (Y.centre none p) < Y.eta p) :
    timePoint p z ∈ X.carrier ↔
      timePoint p (glueInv (Y.centre none p) (b p) (δ p) z) ∈ Z.carrier := by
  refine (h.mem_inner p z hz).trans ⟨?_, fun hw => ⟨_, hw, h.glue_glueInv p z⟩⟩
  rintro ⟨w, hw, rfl⟩
  rwa [h.glueInv_glue]

/-- An inner point up to height `1` is deep in the ball. -/
theorem dist_lt_of_mem {p : P} {z : R3 × ℝ}
    (hw : timePoint p (glueInv (Y.centre none p) (b p) (δ p) z) ∈ Z.carrier)
    (ht : (glueInv (Y.centre none p) (b p) (δ p) z).2 ≤ 1) :
    dist z (Y.centre none p) < Y.eta p / 2 := by
  have := h.inner _ hw ht
  simp only [timePoint, Prod.mk.eta] at this
  rwa [h.glue_glueInv] at this

/-- A point of the surface in the ball is above its centre. -/
theorem lt_snd_of_near {p : P} {z : R3 × ℝ} (hz : timePoint p z ∈ X.carrier)
    (hd : dist z (Y.centre none p) < Y.eta p) : (Y.centre none p).2 < z.2 :=
  h.glue_glueInv p z ▸ h.lt_of_mem ((h.mem_iff_inner hd).1 hz)

omit h in
/-- So is one of the outer surface. -/
theorem _root_.Lasagna.GlTwo.ConedSurface.lt_snd_of_near {ι : Type} (W : ConedSurface P ι) {p : P}
    {i : ι} {z : R3 × ℝ} (hz : timePoint p z ∈ W.carrier)
    (hd : dist z (W.centre i p) < W.eta p) : (W.centre i p).2 < z.2 := by
  have h0 : 0 < dist z (W.centre i p) := dist_pos.2 (W.ne_centre' _ hz i)
  nlinarith [W.above' p i z hz hd, mul_pos (W.tilt_pos' p) h0]

/-- Below the cone point of the block the surface is the outer one. -/
theorem mem_iff_below {p : P} {z : R3 × ℝ} (hz : z.2 ≤ (Y.centre none p).2) :
    (timePoint p z ∈ X.carrier ↔ timePoint p z ∈ Y.carrier) ∧
      (timePoint p z ∈ Y.carrier → Y.eta p ≤ dist z (Y.centre none p)) := by
  refine ⟨?_, fun hY => not_lt.1 fun hd => not_lt.2 hz (Y.lt_snd_of_near hY hd)⟩
  by_cases hd : dist z (Y.centre none p) < Y.eta p
  · exact ⟨fun hX => absurd (h.lt_snd_of_near hX hd) (not_lt.2 hz),
      fun hY => absurd (Y.lt_snd_of_near hY hd) (not_lt.2 hz)⟩
  · exact h.mem_outer p z (by linarith [not_lt.1 hd, Y.eta_pos' p])

/-- A point of the surface in the ball of an inner cone point is above the cone point of the
block. -/
theorem lt_snd_of_near_inl {p : P} {j : ι₁} {z : R3 × ℝ} (hz : timePoint p z ∈ X.carrier)
    (hd : dist z (X.centre (.inl j) p) < X.eta p) : (Y.centre none p).2 < z.2 := by
  set c' := X.centre (.inl j) p
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (c' + s • (z - c')) (Y.centre none p) < Y.eta p :=
    ((continuous_const.add (continuous_id.smul continuous_const)).dist
      continuous_const).continuousAt.mono_left nhdsWithin_le_nhds |>.eventually
      (Iio_mem_nhds (by
        simpa [c', h.centre_inl] using (h.centre_near p j).trans (half_lt_self (Y.eta_pos' p))))
  obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ := ((hnear.and (eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
  have hs0' : (0 : ℝ) < s := hs0
  have hlt := h.lt_snd_of_near (X.scale' p _ z hz hd s hs0'
    ((mul_le_of_le_one_left dist_nonneg hs1).trans_lt hd)) hs
  have hab : 0 ≤ z.2 - c'.2 :=
    (mul_nonneg (X.tilt_pos' p).le dist_nonneg).trans (X.above' p _ z hz hd)
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hlt
  nlinarith [mul_le_of_le_one_left hab hs1]

/-- **From height `3/4` on the surface is the outer one.** -/
theorem mem_iff_high {p : P} {z : R3 × ℝ}
    (hz : (Y.centre none p).2 + b p * (1 + δ p * (3 / 4)) < z.2) :
    timePoint p z ∈ X.carrier ↔ timePoint p z ∈ Y.carrier := by
  set c := Y.centre none p with hc
  rcases le_or_gt (Y.eta p / 2) (dist z c) with hge | hlt
  · exact h.mem_outer p z hge
  have hη := Y.eta_pos' p
  have hb := h.size_pos p
  have hup : 0 < z.2 - c.2 := by nlinarith [mul_pos hb (h.ratio_pos p).1]
  have h0 : 0 < dist z c := lt_of_lt_of_le hup ((le_abs_self _).trans (le_max_right _ _))
  set s := 3 * Y.eta p / (4 * dist z c) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 1 ≤ s := by rw [le_div_iff₀ (by positivity)]; linarith
  have hd' : dist (c + s • (z - c)) c = 3 * Y.eta p / 4 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm,
      hsdef]
    field_simp
  have hscale : timePoint p z ∈ Y.carrier ↔ timePoint p (c + s • (z - c)) ∈ Y.carrier := by
    refine ⟨fun hY => Y.scale' p none z hY (hlt.trans (half_lt_self hη)) s hs0 ?_, fun hY => ?_⟩
    · rw [← hc, hsdef]
      field_simp
      linarith
    · have := Y.scale' p none _ hY (by rw [← hc, hd']; linarith) s⁻¹ (inv_pos.2 hs0)
        (by rw [← hc, hd', inv_mul_lt_iff₀ hs0]; nlinarith)
      rwa [← hc, add_sub_cancel_left, inv_smul_smul₀ hs0.ne', add_sub_cancel] at this
  have hlow : ∀ y : R3 × ℝ, c.2 + b p * (1 + δ p * (3 / 4)) < y.2 →
      3 / 4 ≤ (glueInv c (b p) (δ p) y).2 ∧ (glueInv c (b p) (δ p) y).1 = slopeFrom c y := fun y hy => by
    have ht : 3 / 4 ≤ (glueInv c (b p) (δ p) y).2 :=
      not_lt.1 fun h' => lt_irrefl _ (hy.trans ((h.snd_glueInv_lt_iff p y _).1 h'))
    refine ⟨ht, ?_⟩
    have := slopeFrom_glueMap (c := c) hb (h.ratio_pos p).1 ht
    rw [h.glue_glueInv] at this
    exact this.symm
  obtain ⟨t₁, e₁⟩ := hlow z hz
  obtain ⟨t₂, e₂⟩ := hlow (c + s • (z - c)) (by
    have : (c + s • (z - c)).2 = c.2 + s * (z.2 - c.2) := by simp
    rw [this]; nlinarith)
  have hslope : slopeFrom c (c + s • (z - c)) = slopeFrom c z := by
    simp only [slopeFrom, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  rw [h.mem_iff_inner (hlt.trans (half_lt_self hη)), hscale,
    ← h.mem_outer p _ (show Y.eta p / 2 ≤ dist (c + s • (z - c)) c by rw [hd']; linarith),
    h.mem_iff_inner (show dist (c + s • (z - c)) c < Y.eta p by rw [hd']; linarith)]
  show ((p, _), _) ∈ Z.carrier ↔ ((p, _), _) ∈ Z.carrier
  rw [e₁, e₂, hslope]
  exact h.product p _ _ _ (by linarith) (by linarith)

/-- Points in the ball of an outer cone point below its caps. -/
theorem mem_sect_inr {p : P} {i : ι₂} {z : R3 × ℝ}
    (hX : z.2 < (X.centre (.inr i) p).2 + X.capOf p)
    (hY : z.2 < (Y.centre (some i) p).2 + Y.capOf p) :
    (timePoint p z ∈ X.carrier ∧ dist z (X.centre (.inr i) p) < X.eta p) ↔
      (timePoint p z ∈ Y.carrier ∧ dist z (Y.centre (some i) p) < Y.eta p) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), Y.eta p / 2 <
      dist (Y.centre (some i) p + s • (z - Y.centre (some i) p)) (Y.centre none p) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).dist
      continuous_const).continuousAt.mono_left nhdsWithin_le_nhds |>.eventually
      (Ioi_mem_nhds (by
        have := Y.separated' p (some i) none (Option.some_ne_none i)
        simpa using lt_of_lt_of_le (half_lt_self (Y.eta_pos' p)) this))
  constructor <;> rintro ⟨hz, hd⟩
  · refine X.mem_of_scaled Y hz hd (hev.mono fun s hs hm => ?_) hY
    rw [h.centre_inr] at hm
    exact (h.mem_outer p _ hs.le).1 hm
  · refine Y.mem_of_scaled X hz hd (hev.mono fun s hs hm => ?_) hX
    rw [h.centre_inr]
    exact (h.mem_outer p _ hs.le).2 hm

/-- Points in the ball of an inner cone point below its caps. -/
theorem mem_sect_inl {p : P} {j : ι₁} {z : R3 × ℝ}
    (hX : z.2 < (X.centre (.inl j) p).2 + X.capOf p)
    (hZ : (glueInv (Y.centre none p) (b p) (δ p) z).2 < (Z.centre j p).2 + Z.capOf p) :
    (timePoint p z ∈ X.carrier ∧ dist z (X.centre (.inl j) p) < X.eta p) ↔
      (timePoint p (glueInv (Y.centre none p) (b p) (δ p) z) ∈ Z.carrier ∧
        dist (glueInv (Y.centre none p) (b p) (δ p) z) (Z.centre j p) < Z.eta p) := by
  set c := Y.centre none p
  set w := glueInv c (b p) (δ p) z with hwdef
  set cj := Z.centre j p with hcj
  have hcj0 : cj.2 < 0 := by linarith [h.centre_neg p j, Z.eta_pos' p]
  have hw0 : w.2 < 0 := by linarith [h.centre_neg p j, (Z.capOf_le p).1, Z.eta_pos' p]
  have hz : z - X.centre (.inl j) p = (b p * δ p) • (w - cj) := by
    rw [h.centre_inl, ← glueMap_sub c (b p) (δ p) (by linarith : w.2 ≤ 1 / 4)
      (by linarith : cj.2 ≤ 1 / 4), hwdef, h.glue_glueInv]
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ 1 →
      glueMap c (b p) (δ p) (cj + s • (w - cj)) =
        X.centre (.inl j) p + s • (z - X.centre (.inl j) p) := fun s h0 h1 => by
    have hle : (cj + s • (w - cj)).2 ≤ 1 / 4 := by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      nlinarith
    rw [hz, smul_comm, ← sub_eq_iff_eq_add', h.centre_inl]
    rw [glueMap_sub c (b p) (δ p) hle (by linarith : cj.2 ≤ 1 / 4), add_sub_cancel_left]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 ∧ 0 < s ∧
      dist (X.centre (.inl j) p + s • (z - X.centre (.inl j) p)) c < Y.eta p :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)).and
      ((eventually_mem_nhdsWithin).and <|
        ((continuous_const.add (continuous_id.smul continuous_const)).dist
          continuous_const).continuousAt.mono_left nhdsWithin_le_nhds |>.eventually
          (Iio_mem_nhds (by
            simpa [h.centre_inl] using (h.centre_near p j).trans (half_lt_self (Y.eta_pos' p)))))
  constructor <;> rintro ⟨hm, hd⟩
  · refine X.mem_of_scaled Z hm hd (hev.mono fun s hs hm' => ?_) hZ
    rw [← hsmall s hs.2.1 hs.1] at hm'
    have := (h.mem_iff_inner (hsmall s hs.2.1 hs.1 ▸ hs.2.2)).1 hm'
    rwa [h.glueInv_glue] at this
  · refine Z.mem_of_scaled X hm hd (hev.mono fun s hs hm' => ?_) hX
    rw [← hsmall s hs.2.1 hs.1]
    refine (h.mem_iff_inner (hsmall s hs.2.1 hs.1 ▸ hs.2.2)).2 ?_
    rwa [h.glueInv_glue]

/-- **In the ball the co-orientation is that of the inner surface.** -/
theorem pairDet_inner [FiniteDimensional ℝ P] {U : Set ((P × ℝ) × R3)}
    {g : (P × ℝ) × R3 → ℝ × ℝ} (hg : X.IsEquation U g) {V : Set ((P × ℝ) × R3)}
    {f : (P × ℝ) × R3 → ℝ × ℝ} (hf : Z.IsEquation V f) {x : (P × ℝ) × R3} (hxU : x ∈ U)
    (hxV : h.scaling.pull id x ∈ V) (hxZ : h.scaling.pull id x ∈ Z.carrier)
    (hd : dist (x.2, x.1.2) (Y.centre none x.1.1) < Y.eta x.1.1) {a a' : (P × ℝ) × R3}
    (ha : fderiv ℝ (f ∘ h.scaling.pull id) x a = (1, 0))
    (ha' : fderiv ℝ (f ∘ h.scaling.pull id) x a' = (0, 1)) :
    0 < pairDet (fderiv ℝ g x a) (fderiv ℝ g x a') := by
  obtain ⟨p, z, rfl⟩ : ∃ p z, x = timePoint p z := ⟨x.1.1, (x.2, x.1.2), rfl⟩
  set c := Y.centre none p
  set w := glueInv c (b p) (δ p) z
  obtain ⟨hVo, hfs, hf0, hfsurj⟩ := Z.isEquation' V f hf
  obtain ⟨hUo, hgs, hg0, -⟩ := X.isEquation' U g hg
  rw [h.pull_scaling] at hxV hxZ
  change timePoint p w ∈ V at hxV
  change timePoint p w ∈ Z.carrier at hxZ
  -- frames in space-time
  have hfd := ((hfs.contDiffAt (hVo.mem_nhds hxV)).differentiableAt (n := ∞) (by simp))
  have hpd := (h.scaling.contDiff_pull contDiff_id (φ := id)).differentiable (by simp) (timePoint p z)
  have hd' : ∀ v, fderiv ℝ (f ∘ h.scaling.pull id) (timePoint p z) v =
      fderiv ℝ f (timePoint p w) (fderiv ℝ (h.scaling.pull id) (timePoint p z) v) := fun v => by
    rw [fderiv_comp _ (by rwa [h.pull_scaling]) hpd, h.pull_scaling]
    rfl
  have hlift : ∀ y, ∃ u v : R3 × ℝ, fderiv ℝ (glueInv c (b p) (δ p)) z u = v ∧
      fderiv ℝ f (timePoint p w) ((0, v.2), v.1) = y ∧
      fderiv ℝ (f ∘ h.scaling.pull id) (timePoint p z) ((0, u.2), u.1) = y := fun y => by
    obtain ⟨v, hv⟩ := hfsurj _ ⟨hxV, hxZ⟩ y
    obtain ⟨u, hu⟩ := h.scaling.surjective_fderiv_back p z v
    refine ⟨u, v, h.back_scaling p ▸ hu, hv, ?_⟩
    rw [hd', h.scaling.fderiv_pull_spaceTime contDiff_id]
    exact (congrArg _ (by rw [show fderiv ℝ (h.scaling.back (timePoint p z).1.1)
      ((timePoint p z).2, (timePoint p z).1.2) u = v from hu])).trans hv
  obtain ⟨u, v, hu, hfv, hFu⟩ := hlift (1, 0)
  obtain ⟨u', v', hu', hfv', hFu'⟩ := hlift (0, 1)
  have hG : ∀ {u v : R3 × ℝ}, fderiv ℝ (glueInv c (b p) (δ p)) z u = v →
      fderiv ℝ g (timePoint p z) ((0, u.2), u.1) =
        fderiv ℝ (fun y => g (timePoint p (glueMap c (b p) (δ p) y))) w v := fun {u v} hu => by
    set K := fun y => g (timePoint p (glueMap c (b p) (δ p) y))
    have htp : HasFDerivAt (timePoint p)
        (((0 : R3 × ℝ →L[ℝ] P).prod (ContinuousLinearMap.snd ℝ R3 ℝ)).prod
          (ContinuousLinearMap.fst ℝ R3 ℝ)) z :=
      ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd).prodMk hasFDerivAt_fst
    have hgd := (hgs.contDiffAt (hUo.mem_nhds hxU)).differentiableAt (n := ∞) (by simp)
    have h1 : HasFDerivAt (g ∘ timePoint p) _ z := hgd.hasFDerivAt.comp z htp
    have hK : DifferentiableAt ℝ K w := by
      have hgl : DifferentiableAt ℝ (glueMap c (b p) (δ p)) w :=
        (contDiff_glueMap (contDiff_const (c := c)) contDiff_const contDiff_const
          (fun _ => (h.ratio_pos p).1.ne') contDiff_id).differentiable (by simp) w
      have hz : glueMap c (b p) (δ p) w = z := h.glue_glueInv p z
      exact (h1.differentiableAt.congr_of_eventuallyEq (f₁ := g ∘ timePoint p)
        (by simp) |> fun h => (hz.symm ▸ h).comp w hgl)
    have hinv : DifferentiableAt ℝ (glueInv c (b p) (δ p)) z :=
      (contDiff_glueInv (contDiff_const (c := c)) contDiff_const contDiff_const
        (fun _ => h.size_pos p) (fun _ => h.ratio_pos p) contDiff_id).differentiable (by simp) z
    have h2 : HasFDerivAt (g ∘ timePoint p) _ z :=
      (hK.hasFDerivAt.comp z hinv.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [K, c, h.glue_glueInv])
    rw [← hu]
    exact DFunLike.congr_fun (h1.unique h2) u
  have key : 0 < pairDet (fderiv ℝ g (timePoint p z) ((0, u.2), u.1))
      (fderiv ℝ g (timePoint p z) ((0, u'.2), u'.1)) := by
    rw [hG hu, hG hu']
    refine h.compatible_inner U g V f hg hf (timePoint p w) hxZ hxV ?_ ?_ v v' hfv hfv'
    · show timePoint p (glueMap c (b p) (δ p) w) ∈ U
      rwa [h.glue_glueInv]
    · show dist (glueMap c (b p) (δ p) w) c < Y.eta p
      rwa [h.glue_glueInv]
  -- zero sets near the point
  set N := U ∩ h.scaling.pull id ⁻¹' V ∩
    {y | dist (y.2, y.1.2) (Y.centre none y.1.1) < Y.eta y.1.1}
  have hN : IsOpen N := (hUo.inter (hVo.preimage
    (h.scaling.contDiff_pull contDiff_id).continuous)).inter
    (isOpen_lt (Y.continuous_away none) Y.continuous_etaOf)
  have hxN : timePoint p z ∈ N := ⟨⟨hxU, by rwa [mem_preimage, h.pull_scaling]⟩, hd⟩
  have hsurj : Function.Surjective (fderiv ℝ (f ∘ h.scaling.pull id) (timePoint p z)) := fun y =>
    let ⟨_, _, _, _, hy⟩ := hlift y
    ⟨_, hy⟩
  have := pairDet_eq_mul_of_zeroSet hN
    (hfs.comp (h.scaling.contDiff_pull contDiff_id).contDiffOn fun y hy => hy.1.2)
    (hgs.mono fun y hy => hy.1.1) hxN ((hf0 _ hxN.1.2).1 (by rwa [h.pull_scaling])) hsurj
    (fun y hy h0 => (hg0 y hy.1.1).1 ((h.mem_iff_inner hy.2).2 (by
      have := (hf0 _ hy.1.2).2 h0
      rwa [h.pull_scaling] at this))) a a' _ _ hFu hFu'
  rw [this, ha, ha']
  simpa [pairDet] using key

end IsGlued

end Lasagna.GlTwo

end
