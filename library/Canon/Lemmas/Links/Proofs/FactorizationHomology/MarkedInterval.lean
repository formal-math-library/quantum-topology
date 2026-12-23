import Canon.Bridge.Proofs.FactorizationHomology.Pattern.JointPath
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SmoothEquivalence

/-!
# The marked interval of the surface of a gluing pattern

The surface of a gluing pattern comes in two forms. `GluingPattern.markedInterval` is a smooth
oriented surface spread over the plane, with the collar of a marked boundary interval.
`Canon.GluingPattern.markedInterval` is a marked disc on a surface glued of pieces of the plane,
with an isotopy which pushes the surface off the disc.

The surfaces are homeomorphic with their orientations. Attaching discs along the collar uses a disc
high in the collar and the isotopy which pushes the surface below it; these form a marked interval
of the second kind. A path of marked intervals leads from it to the marked disc: the columns of the
surface are squeezed to the left, the disc is carried down on the right and turned, and the surface
is pushed up instead of down.

## Main definitions

* `Published.Links.MarkedInterval.patternEquiv`: the two forms of a gluing pattern.
* `Published.Links.MarkedInterval.ofCollar`: the marked interval given by the collar.

## Main results

* `Published.Links.MarkedInterval.markedInterval`: the two marked intervals agree.
-/

open Set Topology CategoryTheory Canon FactorizationHomology FactorizationHomology.Bridge
open scoped unitInterval

noncomputable section

namespace Published.Links.MarkedInterval

universe u

variable {n : ℕ}

/-- The two descriptions of a gluing pattern, with the `2 n` ends named by `i` and `i'` or by a
handle and a truth value, are equivalent. -/
def patternEquiv (n : ℕ) : _root_.Surface.GluingPattern n ≃ Canon.GluingPattern n where
  toFun := ofPattern
  invFun Q :=
    { toEquiv := ((Equiv.boolProdEquivSum _).symm.trans (Equiv.prodComm _ _)).trans Q.place
      lt' := Q.lt }
  left_inv P := _root_.Surface.GluingPattern.ext (Equiv.ext fun e => by cases e <;> rfl)
  right_inv Q := by
    have key : ∀ P P' : Canon.GluingPattern n, P.place = P'.place → P = P' := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl
      rfl
    exact key _ _ (Equiv.ext fun e => by rcases e with ⟨i, _ | _⟩ <;> rfl)

/-- The intervals marked on an oriented surface form a space: the disc and the isotopy of a
marked interval vary continuously. -/
abbrev topology {M : Type u} [TopologicalSpace M] (o : SurfaceOrientation M) :
    TopologicalSpace (Canon.MarkedInterval o) :=
  .induced (fun J => (J.disc, J.pushBy)) inferInstance

attribute [local instance] topology

/-- A marked interval drawn in the disc with legs: a box above the legs and an isotopy of slides
which begins with the identity and carries everything off the box, and one half of the box off the
other. -/
structure Stage (n : ℕ) where
  /-- The box of the marked disc. -/
  box : Box
  /-- The slides of the push. -/
  slide : I → Slide n
  continuous_slide : Continuous fun q : I × ℂ => (slide q.1).plane q.2
  slide_zero : ∀ z, (slide 0).plane z = z
  pos : ∀ v, 0 < (box.plane v).im
  miss : ∀ t z v, 0 < z.im → (slide t).plane ((slide 1).plane z) ≠ box.plane v
  half : ∀ t v w, v.re < 0 → 0 < w.re → (slide t).plane (box.plane v) ≠ box.plane w

namespace Stage

variable (Q : Canon.GluingPattern n) (F : Stage n)

/-- The identification of the open disc with the plane keeps the sign of the real part. -/
theorem spreadDisc_re_neg {z : PlaneDisc} (hz : (z : ℂ).re < 0) : (spreadDisc z).re < 0 := by
  have h := congrArg Complex.re (squeeze_spreadDisc z)
  rw [squeeze, Complex.smul_re, smul_eq_mul] at h
  by_contra hc
  exact absurd (h ▸ mul_nonneg (by positivity) (not_lt.1 hc) : 0 ≤ (z : ℂ).re) (not_le.2 hz)

/-- The identification of the open disc with the plane keeps the sign of the real part. -/
theorem spreadDisc_re_pos {z : PlaneDisc} (hz : 0 < (z : ℂ).re) : 0 < (spreadDisc z).re := by
  have h := congrArg Complex.re (squeeze_spreadDisc z)
  rw [squeeze, Complex.smul_re, smul_eq_mul] at h
  by_contra hc
  exact absurd (h ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hc) :
    (z : ℂ).re ≤ 0) (not_le.2 hz)

/-- The isotopy of the surface of a stage. -/
def pushBy : C(I × Q.Surface, Q.Surface) :=
  ⟨fun q => (F.slide q.1).mapFun Q q.2, Slide.continuous_mapFun Q F.slide F.continuous_slide⟩

/-- The disc with its push of a stage. -/
def pushOffDisc : PushOffDisc Q.orientation :=
  .of (disc := F.box.disc Q F.pos) (pushBy := F.pushBy Q)
    (pushBy_zero := fun x => by
      rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
      · exact congrArg Q.discMap (Subtype.ext (F.slide_zero z))
      · rfl)
    (isOpenEmbedding_pushBy := fun t => (F.slide t).isOpenEmbedding_map Q)
    (isPositiveAt_pushBy_comp := fun t _ _ hh => (F.slide t).isPositiveAt_map_comp Q hh)
    (pushBy_one_ne := fun x z h => by
      obtain ⟨w, hw, e⟩ := (F.slide 1).exists_of_map_eq_discMap Q (F.pos _) h
      exact F.miss 0 w _ hw ((F.slide_zero _).trans e))

/-- The marked interval of a stage. -/
def interval : Canon.MarkedInterval Q.orientation :=
  ⟨F.pushOffDisc Q, fun t z w h => by
    have hz := (abs_lt.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_lt (mem_ball_zero_iff.1 z.2))).2
    have hw := (abs_lt.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_lt (mem_ball_zero_iff.1 w.2))).1
    refine F.half t _ _ (spreadDisc_re_neg ?_) (spreadDisc_re_pos ?_)
      (congrArg Subtype.val (Q.discMap_injective h))
    · simp [DiscConfiguration.toFun, DiscConfiguration.pair]
      linarith
    · simp [DiscConfiguration.toFun, DiscConfiguration.pair]
      linarith, fun t x z h => by
    have hp := F.pos (spreadDisc z)
    rcases Q.exists_discMap_or_bandMap x with ⟨y, rfl⟩ | ⟨i, w, rfl⟩
    · have e : (F.slide t).plane ((F.slide 1).plane y) = F.box.plane (spreadDisc z) :=
        congrArg Subtype.val (Q.discMap_injective h)
      rcases lt_or_ge 0 (y : ℂ).im with hy | hy
      · exact F.miss t y _ hy e
      · rw [(F.slide 1).plane_of_im_nonpos y.2 hy, (F.slide t).plane_of_im_nonpos y.2 hy] at e
        exact absurd (e ▸ hp) (not_lt.2 hy)
    · rcases Q.bandMap_eq_discMap_iff.1 h with ⟨hw, e⟩ | ⟨hw, e⟩
      all_goals
        replace e : F.box.plane (spreadDisc z) = _ := e
        simp [e, Canon.GluingPattern.lowerEnd, Canon.GluingPattern.upperEnd] at hp
        linarith [w.2.2.1, w.2.2.2]⟩

variable {F} in
/-- The marked interval of a stage depends on the maps of the plane alone. -/
theorem interval_congr {G : Stage n} (hB : F.box.plane = G.box.plane)
    (hS : ∀ t, (F.slide t).plane = (G.slide t).plane) : F.interval Q = G.interval Q := by
  refine Subtype.ext (Subtype.ext (Prod.ext (DiscEmbeddings.ext fun i z => ?_)
    (ContinuousMap.ext fun ⟨t, x⟩ => ?_)))
  · exact congrArg Q.discMap (Subtype.ext (congrFun hB _))
  · rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · exact congrArg Q.discMap (Subtype.ext (congrFun (hS t) _))
    · rfl

/-- A continuous family of stages joins its ends. -/
theorem joined (F : I → Stage n) (hB : Continuous fun q : I × ℂ => (F q.1).box.plane q.2)
    (hS : Continuous fun q : (I × I) × ℂ => ((F q.1.1).slide q.1.2).plane q.2) :
    Joined ((F 0).interval Q) ((F 1).interval Q) := by
  refine ⟨⟨⟨fun r => (F r).interval Q, continuous_induced_rng.2 ?_⟩, rfl, rfl⟩⟩
  refine (Box.continuous_disc Q (fun r => (F r).box) hB fun r => (F r).pos).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact (Slide.continuous_mapFun Q (fun p : I × I => (F p.1).slide p.2) hS).comp
    (Homeomorph.prodAssoc I I Q.Surface).symm.continuous

end Stage

/-- The slide which squeezes the columns to the left by `a`, lowers the heights by `b` and raises
the columns on the right by `c`. -/
def slideBy (n : ℕ) (a b c : I) : Slide n where
  column := squeezeRight (4 * n + 1) a
  height x y := squeezeRight 2 b y + c * max 0 (x - 4 * n)
  continuous_column := by
    unfold squeezeRight
    fun_prop (disch := intro q; positivity)
  continuous_height := by
    unfold squeezeRight
    fun_prop (disch := intro q; positivity)
  strictMono_column := strictMono_squeezeRight _ a.2.1 a.2.2
  strictMono_height _ _ _ h := by
    have := strictMono_squeezeRight 2 b.2.1 b.2.2 h
    simpa using this
  column_le x := squeezeRight_le _ x a.2.1
  column_eq h := squeezeRight_of_le _ (by linarith)
  height_eq hx hy := by
    rw [squeezeRight_of_le _ (by linarith), max_eq_left (by linarith)]
    ring
  height_pos {x y} hy := by
    have h := strictMono_squeezeRight 2 b.2.1 b.2.2 hy
    rw [squeezeRight_of_le _ zero_le_two] at h
    have := mul_nonneg c.2.1 (le_max_left 0 (x - 4 * (n : ℝ)))
    linarith

theorem continuous_slideBy {X : Type*} [TopologicalSpace X] {a b c : X → I} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun q : X × ℂ => (slideBy n (a q.1) (b q.1) (c q.1)).plane q.2 := by
  simp only [Slide.plane_eq, slideBy, squeezeRight]
  fun_prop (disch := intro q; positivity)

/-- The coordinate of a point along the axis of a box. -/
theorem side_plane (B : Box) (v : ℂ) :
    Real.cos B.angle * ((B.plane v).re - B.centre.re) +
      Real.sin B.angle * ((B.plane v).im - B.centre.im) = B.along (squeeze B.strength v).re := by
  have h := Real.sin_sq_add_cos_sq B.angle
  simp only [Box.plane, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  linear_combination B.along (squeeze B.strength v).re * h

/-- A slide to the left, which lowers the heights unless the box is not turned, keeps the left half
of a box off the right half. -/
theorem half_ne (B : Box) (S : Slide n) (hcos : 0 ≤ Real.cos B.angle) (hsin : 0 ≤ Real.sin B.angle)
    (hS : Real.sin B.angle = 0 ∨ ∀ x y, S.height x y ≤ y) {v w : ℂ} (hv : v.re < 0)
    (hw : 0 < w.re) : S.plane (B.plane v) ≠ B.plane w := fun h => by
  have hsq : ∀ u : ℂ, ∃ c : ℝ, 0 < c ∧ (squeeze B.strength u).re = c * u.re := fun u =>
    ⟨(√(1 + ‖B.strength • u‖ ^ 2))⁻¹, by positivity, by
      rw [squeeze, Complex.smul_re, smul_eq_mul]⟩
  obtain ⟨c, hc, ev⟩ := hsq v
  obtain ⟨d, hd, ew⟩ := hsq w
  have h1 := B.strictMono_along (show (squeeze B.strength v).re < (squeeze B.strength w).re by
    rw [ev, ew]
    exact (mul_neg_of_pos_of_neg hc hv).trans (mul_pos hd hw))
  rw [← side_plane, ← side_plane, ← h] at h1
  have h2 := mul_le_mul_of_nonneg_left (S.column_le (B.plane v).re) hcos
  simp only [Slide.plane] at h1
  rcases hS with hS | hS
  · rw [hS] at h1
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (hS (B.plane v).re (B.plane v).im) hsin
    linarith

/-- The stage of a box turned by at most a quarter and of the straight isotopy to one of the slides
`slideBy`. -/
def stage (B : Box) (a b c : I) (hpos : ∀ v, 0 < (B.plane v).im) (hcos : 0 ≤ Real.cos B.angle)
    (hsin : 0 ≤ Real.sin B.angle) (hc : Real.sin B.angle = 0 ∨ c = 0)
    (hmiss : ∀ (t : I) z v, 0 < z.im → (slideBy n (t * a) (t * b) (t * c)).plane
      ((slideBy n a b c).plane z) ≠ B.plane v) : Stage n where
  box := B
  slide t := slideBy n (t * a) (t * b) (t * c)
  continuous_slide := continuous_slideBy (a := fun t => t * a) (b := fun t => t * b)
    (c := fun t => t * c) (by fun_prop) (by fun_prop) (by fun_prop)
  slide_zero z := by
    apply Complex.ext <;> simp [Slide.plane, slideBy, squeezeRight]
  pos := hpos
  miss t z v hz := by
    simpa using hmiss t z v hz
  half t v w hv hw := half_ne B _ hcos hsin (hc.imp_right fun h x y => by
    simpa [slideBy, h] using squeezeRight_le 2 y (t * b).2.1) hv hw

/-- The heights of a slide which does not raise the right stay below `3`. -/
theorem slideBy_im_lt (a t : I) (z : ℂ) :
    ((slideBy n (t * a) (t * 1) (t * 0)).plane ((slideBy n a 1 0).plane z)).im < 3 := by
  have h1 := squeezeRight_one_lt 2 z.im
  have h2 := squeezeRight_le 2 (squeezeRight 2 1 z.im) t.2.1
  simp only [Slide.plane, slideBy, mul_one, mul_zero, Icc.coe_zero, Icc.coe_one, zero_mul, add_zero]
  linarith

/-- A slide which squeezes the columns keeps them off the right. -/
theorem slideBy_re_lt (b c t : I) (z : ℂ) :
    ((slideBy n (t * 1) (t * b) (t * c)).plane ((slideBy n 1 b c).plane z)).re < 4 * n + 2 := by
  have h1 := squeezeRight_one_lt (4 * n + 1) z.re
  have h2 := squeezeRight_le (4 * n + 1) (squeezeRight (4 * n + 1) 1 z.re) t.2.1
  simp only [Slide.plane, slideBy, mul_one, Icc.coe_one]
  linarith

/-- The height of a point of a column slid by an increasing map along the collar.  The map has to
fix the numbers up to `0`, as `mixSqueeze t` does: then heights up to `2` stay (`pressBy_of_le`).
Other maps would move them too. -/
def pressBy (β : IncreasingMap) (y : ℝ) : ℝ :=
  min y 2 + (1 + 2 * Real.exp (β (Real.log ((max 2 y - 1) / 2))) - 2)

variable {β : IncreasingMap}

theorem pressBy_of_le (hβ : β.FixesNonpos) {y : ℝ} (h : y ≤ 2) : pressBy β y = y := by
  rw [pressBy, min_eq_left h, max_eq_left h,
    hβ _ (Real.log_nonpos (by norm_num) (by norm_num)), Real.exp_log (by norm_num)]
  ring

theorem pressBy_of_one_lt (hβ : β.FixesNonpos) {y : ℝ} (h : 1 < y) :
    pressBy β y = 1 + 2 * Real.exp (β (Real.log ((y - 1) / 2))) := by
  rcases le_or_gt y 2 with h' | h'
  · rw [pressBy_of_le hβ h', hβ _ (Real.log_nonpos (by linarith) (by linarith)),
      Real.exp_log (by linarith)]
    ring
  · rw [pressBy, min_eq_right h'.le, max_eq_right h'.le]
    ring

theorem continuous_pressBy {X : Type*} [TopologicalSpace X] (β : X → IncreasingMap)
    (hβ : Continuous fun q : X × ℝ => β q.1 q.2) :
    Continuous fun q : X × ℝ => pressBy (β q.1) q.2 := by
  have h : Continuous fun q : X × ℝ => Real.log ((max 2 q.2 - 1) / 2) :=
    Continuous.log (by fun_prop) fun q => ne_of_gt (by linarith [le_max_left 2 q.2])
  have h' : Continuous fun q : X × ℝ => β q.1 (Real.log ((max 2 q.2 - 1) / 2)) :=
    hβ.comp (continuous_fst.prodMk h)
  unfold pressBy
  fun_prop

theorem strictMono_pressBy (hβ : β.FixesNonpos) : StrictMono (pressBy β) := fun x y hxy => by
  have key : ∀ {a b : ℝ}, 1 < a → a < b → pressBy β a < pressBy β b := fun {a b} ha hab => by
    rw [pressBy_of_one_lt hβ ha, pressBy_of_one_lt hβ (ha.trans hab)]
    have := Real.exp_lt_exp.2 (β.strictMono (Real.log_lt_log
      (div_pos (sub_pos.2 ha) two_pos) (show (a - 1) / 2 < (b - 1) / 2 by linarith)))
    linarith
  rcases le_or_gt y 2 with hy | hy
  · rwa [pressBy_of_le hβ hy, pressBy_of_le hβ (hxy.le.trans hy)]
  rcases lt_or_ge 1 x with hx | hx
  · exact key hx hxy
  · calc pressBy β x = x := pressBy_of_le hβ (by linarith)
      _ < 2 := by linarith
      _ = pressBy β 2 := (pressBy_of_le hβ le_rfl).symm
      _ < pressBy β y := key one_lt_two hy

/-- The sliding of a column along the collar stays below a depth which the map respects. -/
theorem pressBy_lt (hβ : β.FixesNonpos) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x < c, β x < c) {y : ℝ}
    (hy : y < 1 + 2 * Real.exp c) : pressBy β y < 1 + 2 * Real.exp c := by
  have h1 := Real.one_le_exp hc
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [pressBy_of_le hβ (by linarith)]
    linarith
  · rw [pressBy_of_one_lt hβ hy1]
    have := Real.exp_lt_exp.2 (h (Real.log ((y - 1) / 2))
      ((Real.log_lt_iff_lt_exp (by linarith)).2 (by linarith)))
    linarith

/-- The straight isotopy of increasing maps from the identity to the push along a collar. -/
abbrev mixSqueeze (t : I) : IncreasingMap :=
  .mix t .id .squeeze

theorem fixesNonpos_mixSqueeze (t : I) : (mixSqueeze t).FixesNonpos :=
  IncreasingMap.fixesNonpos_id.mix IncreasingMap.fixesNonpos_squeeze t

theorem pressBy_mixSqueeze_zero (y : ℝ) : pressBy (mixSqueeze 0) y = y := by
  rcases le_or_gt y 2 with h | h
  · exact pressBy_of_le (fixesNonpos_mixSqueeze 0) h
  · rw [pressBy_of_one_lt (fixesNonpos_mixSqueeze 0) (by linarith), mixSqueeze,
      IncreasingMap.mix_zero, IncreasingMap.id_apply, Real.exp_log (by linarith)]
    ring

/-- The slides along the collar at the times `t` of its isotopy, moved by `r` to the slides which
lower the heights. -/
def collarSlide (n : ℕ) (r t : I) : Slide n where
  column x := x
  height _ y := (1 - (r : ℝ)) * pressBy (mixSqueeze t) y + r * squeezeRight 2 t y
  continuous_column := continuous_id
  continuous_height := by
    have h := (continuous_pressBy (fun _ : Unit => mixSqueeze t)
      ((mixSqueeze t).contDiff.continuous.comp continuous_snd)).comp (Continuous.prodMk_right ())
    have h' : Continuous (squeezeRight 2 t) := by
      unfold squeezeRight
      fun_prop (disch := intro q; positivity)
    have h'' : Continuous (pressBy (mixSqueeze t)) := h
    fun_prop
  strictMono_column := strictMono_id
  strictMono_height _ x y h := by
    have h1 := strictMono_pressBy (fixesNonpos_mixSqueeze t) h
    have h2 := strictMono_squeezeRight 2 t.2.1 t.2.2 h
    rcases r.2.2.eq_or_lt with e | e
    · simpa [e] using h2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (by linarith))
        (mul_le_mul_of_nonneg_left h2.le r.2.1)
  column_le _ := le_rfl
  column_eq _ := rfl
  height_eq _ h := by
    rw [pressBy_of_le (fixesNonpos_mixSqueeze t) (by linarith), squeezeRight_of_le _ (by linarith)]
    ring
  height_pos {x y} hy := by
    have h1 := strictMono_pressBy (fixesNonpos_mixSqueeze t) hy
    have h2 := strictMono_squeezeRight 2 t.2.1 t.2.2 hy
    rw [pressBy_of_le (fixesNonpos_mixSqueeze t) zero_le_two] at h1
    rw [squeezeRight_of_le _ zero_le_two] at h2
    rcases r.2.2.eq_or_lt with e | e
    · simpa [e] using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg r.2.1 h2.le)

/-- The slides along the collar respect the depths beyond `2`. -/
theorem collarSlide_im_lt (r t : I) {c : ℝ} (hc : 2 ≤ c) {z : ℂ}
    (hz : z.im < 1 + 2 * Real.exp c) :
    ((collarSlide n r t).plane z).im < 1 + 2 * Real.exp c := by
  have h1 := pressBy_lt (fixesNonpos_mixSqueeze t) (by linarith) (fun x hx => by
    have := IncreasingMap.mix_lt (t := t) (a := .id) (b := .squeeze) (x := x) (A := c) (B := c) hx
      ((IncreasingMap.squeeze_lt x).trans_le hc)
    linarith) hz
  have h2 := (squeezeRight_le 2 z.im t.2.1).trans_lt hz
  have h3 := r.2.1
  have h4 := r.2.2
  simp only [Slide.plane, collarSlide]
  rcases h4.eq_or_lt with e | e
  · simpa [e] using h2
  · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 e), mul_le_mul_of_nonneg_left h2.le h3]

/-- The end of the slides along the collar has its heights below the depth `2`. -/
theorem collarSlide_one_im_lt (r : I) (z : ℂ) :
    ((collarSlide n r 1).plane z).im < 1 + 2 * Real.exp 2 := by
  have h1 : pressBy (mixSqueeze 1) z.im < 1 + 2 * Real.exp 2 := by
    rw [mixSqueeze, IncreasingMap.mix_one]
    exact pressHeight_lt
  have h2 : squeezeRight 2 1 z.im < 1 + 2 * Real.exp 2 := by
    linarith [squeezeRight_one_lt 2 z.im, Real.one_lt_exp_iff.2 (zero_lt_two (α := ℝ))]
  have h3 := r.2.1
  have h4 := r.2.2
  simp only [Slide.plane, collarSlide]
  rcases h4.eq_or_lt with e | e
  · simpa [e] using h2
  · simp only [Icc.coe_one]
    nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 e), mul_le_mul_of_nonneg_left h2.le h3]

/-- The stage of the collar, at `r = 0`, with its isotopy moved by `r`. -/
def collarStage (n : ℕ) (r : I) : Stage n where
  box := collarBox
  slide := collarSlide n r
  continuous_slide := by
    have h := (continuous_pressBy mixSqueeze (IncreasingMap.continuous_mix _ _)).comp
      ((continuous_fst (X := I) (Y := ℂ)).prodMk (Complex.continuous_im.comp continuous_snd))
    have h' : Continuous fun q : I × ℂ => pressBy (mixSqueeze q.1) q.2.im := h
    simp only [Slide.plane_eq, collarSlide, squeezeRight]
    fun_prop (disch := intro q; positivity)
  slide_zero z := by
    apply Complex.ext <;> simp [Slide.plane, collarSlide, pressBy_mixSqueeze_zero, squeezeRight]
    ring
  pos := collarBox_plane_im_pos
  miss t z v _ h := (collarSlide_im_lt r t le_rfl (collarSlide_one_im_lt r z)).not_ge
    (h ▸ (lt_collarBox_plane_im v).le)
  half t v w hv hw h := by
    have key : ∀ u : ℂ, (collarBox.plane u).im = 1 + 2 * Real.exp (Real.exp u.re + 2) := fun u => by
      rw [collarBox_plane]
      rfl
    refine (collarSlide_im_lt (n := n) r t (c := 3) (by norm_num)
      (z := collarBox.plane v) ?_).not_ge (h ▸ ?_)
    · rw [key]
      have := Real.exp_lt_one_iff.2 hv
      have := Real.exp_lt_exp.2 (show Real.exp v.re + 2 < 3 by linarith)
      linarith
    · rw [key]
      have := Real.one_lt_exp_iff.2 hw
      have := Real.exp_le_exp.2 (show 3 ≤ Real.exp w.re + 2 by linarith)
      linarith

theorem three_lt : (3 : ℝ) < 1 + 2 * Real.exp 2 := by
  linarith [Real.one_lt_exp_iff.2 (zero_lt_two (α := ℝ))]

theorem sin_turnBox_nonneg (s : I) : 0 ≤ Real.sin (turnBox n s).angle :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg s.2.1 (by positivity))
    (by simp only [turnBox]; nlinarith [Real.pi_pos, s.2.1, s.2.2])

/-- What is pushed up off the marked disc stays off it. -/
theorem turnBox_miss (a t : I) {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    (slideBy n (t * a) (t * 0) (t * 1)).plane ((slideBy n a 0 1).plane z) ≠
      (turnBox n 0).plane v := fun h => by
  rw [turnBox_zero_plane] at h
  have h1 := norm_squeeze_one_lt v
  have hr := abs_le.1 (Complex.abs_re_le_norm (squeeze 1 v))
  have hi := abs_le.1 (Complex.abs_im_le_norm (squeeze 1 v))
  have hc := (squeezeRight_le (4 * (n : ℝ) + 1) (squeezeRight (4 * n + 1) a z.re)
    (t * a).2.1).trans (squeezeRight_le _ z.re a.2.1)
  have h0 : ∀ y, squeezeRight 2 0 y = y := fun y => by simp [squeezeRight]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Slide.plane, slideBy, mul_zero, mul_one, Icc.coe_zero, Icc.coe_one, h0, one_mul]
    at hre him
  rw [hre] at hc
  have h2 := mul_nonneg t.2.1 (le_max_left 0 (squeezeRight (4 * (n : ℝ) + 1) a z.re - 4 * n))
  simp at hc him
  linarith [le_max_right 0 (z.re - 4 * (n : ℝ))]

/-- The columns of the collar are squeezed to the left. -/
def squeezeStage (n : ℕ) (r : I) : Stage n :=
  stage collarBox r 1 0 collarBox_plane_im_pos (by simp [collarBox]) (by simp [collarBox])
    (.inr rfl) fun t z v _ h => ((slideBy_im_lt r t z).trans three_lt).not_ge
      (h ▸ (lt_collarBox_plane_im v).le)

/-- The box of the collar is carried to the right. -/
def rightStage (n : ℕ) (r : I) : Stage n :=
  stage (rightBox n r) 1 1 0 (fun v => lt_trans (by positivity) (lt_rightBox_im r v))
    (by simp [rightBox]) (by simp [rightBox]) (.inr rfl)
    fun t z v _ h => ((slideBy_im_lt 1 t z).trans three_lt).not_ge (h ▸ (lt_rightBox_im r v).le)

/-- The box on the right is carried down. -/
def downStage (n : ℕ) (r : I) : Stage n :=
  stage (downBox n r) 1 1 0 (fun v => (downBox_bounds r v).2) (by simp [downBox])
    (by simp [downBox]) (.inr rfl)
    fun t z v _ h => (slideBy_re_lt 1 0 t z).not_ge (h ▸ (downBox_bounds r v).1.le)

/-- The box is turned to the marked disc. -/
def turnStage (n : ℕ) (r : I) : Stage n :=
  stage (turnBox n (unitInterval.symm r)) 1 1 0 (fun v => (turnBox_bounds _ v).2)
    (cos_mul_pi_div_two_nonneg _) (sin_turnBox_nonneg _) (.inr rfl)
    fun t z v _ h => (slideBy_re_lt 1 0 t z).not_ge (h ▸ (turnBox_bounds _ v).1.le)

/-- The heights are raised on the right instead of lowered. -/
def raiseStage (n : ℕ) (r : I) : Stage n :=
  stage (turnBox n 0) 1 (unitInterval.symm r) r (fun v => (turnBox_bounds _ v).2)
    (cos_mul_pi_div_two_nonneg _) (sin_turnBox_nonneg _) (.inl (by simp [turnBox]))
    fun t z v _ h => (slideBy_re_lt _ r t z).not_ge (h ▸ (turnBox_bounds _ v).1.le)

/-- The columns are no longer squeezed to the left. -/
def freeStage (n : ℕ) (r : I) : Stage n :=
  stage (turnBox n 0) (unitInterval.symm r) 0 1 (fun v => (turnBox_bounds 0 v).2)
    (cos_mul_pi_div_two_nonneg 0) (sin_turnBox_nonneg 0) (.inl (by simp [turnBox]))
    fun t _ v hz => turnBox_miss _ t hz v

variable (Q : Canon.GluingPattern n)

/-- The marked interval of a gluing pattern is that of a stage. -/
theorem interval_freeStage_one :
    (freeStage n 1).interval Q = Q.markedInterval := by
  refine Subtype.ext (Subtype.ext (Prod.ext (DiscEmbeddings.ext fun i z => ?_)
    (ContinuousMap.ext fun ⟨t, x⟩ => ?_)))
  · refine congrArg Q.discMap (Subtype.ext ?_)
    change (turnBox n 0).plane (spreadDisc z) = _
    rw [turnBox_zero_plane, squeeze_spreadDisc]
    rfl
  · rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · refine congrArg Q.discMap (Subtype.ext ?_)
      change (slideBy n (t * unitInterval.symm 1) (t * 0) (t * 1)).plane z = _
      apply Complex.ext <;>
        simp [Slide.plane, slideBy, squeezeRight, Canon.GluingPattern.shearDisc,
          Canon.GluingPattern.shearPlane_apply, Canon.GluingPattern.rampHeight]
    · rfl

/-- The marked interval of the collar is joined to that of the gluing pattern. -/
theorem joined_collarStage : Joined ((collarStage n 0).interval Q) Q.markedInterval := by
  have hsymm := unitInterval.continuous_symm
  have hbeyond := IncreasingMap.beyond.contDiff.continuous
  have hbounded := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
  have h0 := Stage.joined Q (collarStage n) (collarBox.continuous_plane.comp continuous_snd) (by
    have h := (continuous_pressBy mixSqueeze (IncreasingMap.continuous_mix _ _)).comp
      ((continuous_snd.comp continuous_fst).prodMk (Complex.continuous_im.comp continuous_snd) :
        Continuous fun q : (I × I) × ℂ => (q.1.2, q.2.im))
    have h' : Continuous fun q : (I × I) × ℂ => pressBy (mixSqueeze q.1.2) q.2.im := h
    simp only [collarStage, Slide.plane_eq, collarSlide, squeezeRight]
    fun_prop (disch := intro q; positivity))
  have h1 := Stage.joined Q (squeezeStage n) (collarBox.continuous_plane.comp continuous_snd)
    (continuous_slideBy (a := fun p : I × I => p.2 * p.1) (b := fun p => p.2 * 1)
      (c := fun p => p.2 * 0) (by fun_prop) (by fun_prop) (by fun_prop))
  have h2 := Stage.joined Q (rightStage n)
    (Box.continuous_plane_family _ (by simp only [rightBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [rightBox]; fun_prop) (by simp only [rightBox]; fun_prop)
      (by simp only [rightBox]; fun_prop) (by simp only [rightBox]; fun_prop))
    (continuous_slideBy (a := fun p : I × I => p.2 * 1) (b := fun p => p.2 * 1)
      (c := fun p => p.2 * 0) (by fun_prop) (by fun_prop) (by fun_prop))
  have h3 := Stage.joined Q (downStage n)
    (Box.continuous_plane_family _ (by simp only [downBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [downBox]; fun_prop) (by simp only [downBox]; fun_prop)
      (by simp only [downBox]; fun_prop) (by simp only [downBox]; fun_prop))
    (continuous_slideBy (a := fun p : I × I => p.2 * 1) (b := fun p => p.2 * 1)
      (c := fun p => p.2 * 0) (by fun_prop) (by fun_prop) (by fun_prop))
  have hturn : Continuous fun q : I × ℂ => (turnBox n q.1).plane q.2 :=
    Box.continuous_plane_family _ (by simp only [turnBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [turnBox]; fun_prop) (by simp only [turnBox]; fun_prop)
      continuous_boundedMap continuous_boundedMap
  have h4 := Stage.joined Q (turnStage n)
    (hturn.comp ((hsymm.comp continuous_fst).prodMk continuous_snd))
    (continuous_slideBy (a := fun p : I × I => p.2 * 1) (b := fun p => p.2 * 1)
      (c := fun p => p.2 * 0) (by fun_prop) (by fun_prop) (by fun_prop))
  have h5 := Stage.joined Q (raiseStage n) ((turnBox n 0).continuous_plane.comp continuous_snd)
    (continuous_slideBy (a := fun p : I × I => p.2 * 1)
      (b := fun p => p.2 * unitInterval.symm p.1) (c := fun p => p.2 * p.1) (by fun_prop)
      (by fun_prop) (by fun_prop))
  have h6 := Stage.joined Q (freeStage n) ((turnBox n 0).continuous_plane.comp continuous_snd)
    (continuous_slideBy (a := fun p : I × I => p.2 * unitInterval.symm p.1)
      (b := fun p => p.2 * 0) (c := fun p => p.2 * 1) (by fun_prop) (by fun_prop) (by fun_prop))
  rw [Stage.interval_congr Q (F := collarStage n 1) (G := squeezeStage n 0) rfl
    fun t => funext fun z => Complex.ext
      (by simp [Slide.plane, collarStage, collarSlide, squeezeStage, stage, slideBy, squeezeRight])
      (by simp [Slide.plane, collarStage, collarSlide, squeezeStage, stage, slideBy])] at h0
  rw [Stage.interval_congr Q (F := squeezeStage n 1) (G := rightStage n 0) rightBox_zero_plane.symm
    fun _ => rfl] at h1
  rw [Stage.interval_congr Q (F := rightStage n 1) (G := downStage n 0) rightBox_one_plane
    fun _ => rfl] at h2
  rw [Stage.interval_congr Q (F := downStage n 1) (G := turnStage n 0)
    (by simpa [downStage, turnStage, stage] using downBox_one_plane) fun _ => rfl] at h3
  rw [Stage.interval_congr Q (F := turnStage n 1) (G := raiseStage n 0)
    (by simp [raiseStage, turnStage, stage]) fun _ => by simp [raiseStage, turnStage, stage]] at h4
  rw [Stage.interval_congr Q (F := raiseStage n 1) (G := freeStage n 0)
    rfl fun _ => by simp [raiseStage, freeStage, stage]] at h5
  rw [interval_freeStage_one] at h6
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))

variable (P : _root_.Surface.GluingPattern n)

/-- The marked interval given by the collar of the surface of a gluing pattern: the disc attached
along the collar, and the isotopy which pushes the surface below it. -/
def ofCollar : Canon.MarkedInterval (ofPattern P).orientation :=
  (collarStage n 0).interval (ofPattern P)

/-- The disc of `ofCollar` is the plane embedded beyond the depth `2` of the collar. -/
theorem ofCollar_disc (z : PlaneDisc) :
    surfaceHomeomorph.{u} P ((ofCollar P).disc.1 (0, z)) =
      Surface.Hom.toContinuousMap
        (Surface.planeProd .beyond .id ≫ GluingPattern.collarHom.{u} P)
        (ModelDisk.ofPlane (planePoint (spreadDisc z))) := by
  change surfaceHomeomorph.{u} P ((ofPattern P).discMap ⟨collarBox.plane (spreadDisc z), _⟩) = _
  simp only [collarBox_plane]
  rw [surfaceHomeomorph_collarPoint]
  refine (congrArg (Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P))
    ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))).symm
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
    PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]

/-- The isotopy of `ofCollar` is the push along the collar, by the straight isotopy of increasing
maps. -/
theorem ofCollar_pushBy (t : I) (x : (ofPattern P).Surface) :
    surfaceHomeomorph.{u} P ((ofCollar P).pushBy (t, x)) =
      Surface.Hom.toContinuousMap (Surface.push (GluingPattern.collarHom.{u} P)
        (GluingPattern.isProperAtEnd_collarHom P) (.mix t .id .squeeze) (fixesNonpos_mixSqueeze t))
          (surfaceHomeomorph.{u} P x) := by
  have hβ := fixesNonpos_mixSqueeze t
  have himage : ∀ {y : (ofPattern P).Surface},
      (GluingPattern.proj.{u} P (surfaceHomeomorph.{u} P y)).val 1 ≤ 1 / 2 →
      surfaceHomeomorph.{u} P y ∉ Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P) ''
        {p | 0 ≤ ModelDisk.toPlane p 0} := by
    rintro y hy ⟨p, -, e⟩
    rw [← e] at hy
    exact (GluingPattern.half_lt_collarHeight (ModelDisk.toPlane p 0)).not_ge hy
  have hplane : ∀ z, (collarSlide n 0 t).plane z = ⟨z.re, pressBy (mixSqueeze t) z.im⟩ := fun z =>
    Complex.ext rfl (by simp [Slide.plane, collarSlide])
  change surfaceHomeomorph.{u} P ((collarSlide n 0 t).map (ofPattern P) x) = _
  rcases (ofPattern P).exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rcases lt_or_ge 1 (z : ℂ).im with hz | hz
    · obtain ⟨v, hv⟩ := exists_collarPoint_eq hz
      obtain rfl : z = ⟨collarPoint v, collarPoint_mem v⟩ := Subtype.ext hv.symm
      rw [surfaceHomeomorph_collarPoint]
      refine Eq.trans ?_ (Surface.extend_apply (GluingPattern.collarHom.{u} P)
        (Surface.planeProd (mixSqueeze t) .id)
        {p | 0 ≤ ModelDisk.toPlane p 0} (GluingPattern.isProperAtEnd_collarHom P 0)
        (Surface.planeProd_apply_of_fixesNonpos hβ) (ModelDisk.ofPlane (planePoint v))).symm
      rw [Slide.map_discMap]
      have e : (collarSlide n 0 t).move ⟨collarPoint v, collarPoint_mem v⟩ =
          ⟨collarPoint ⟨mixSqueeze t v.re, v.im⟩, collarPoint_mem _⟩ := by
        refine Subtype.ext ((hplane _).trans (Complex.ext rfl ?_))
        change pressBy (mixSqueeze t) (collarPoint v).im = _
        rw [pressBy_of_one_lt hβ (one_lt_collarPoint_im v)]
        simp only [collarPoint]
        rw [show (1 + 2 * Real.exp v.re - 1) / 2 = Real.exp v.re by ring, Real.log_exp]
      rw [e, surfaceHomeomorph_collarPoint]
      refine congrArg (Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P))
        ((congrArg ModelDisk.ofPlane ?_).trans (ModelDisk.ofPlane_toPlane _))
      refine Eq.trans ?_ (Surface.toPlane_forget_map_planeProd _ _ _).symm
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
        PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]
    · rw [Surface.push, Surface.extend_of_notMem _ _ _ _ _ (himage ?_), Slide.map_discMap]
      · rw [show (collarSlide n 0 t).move z = z from Subtype.ext ((hplane _).trans
          (Complex.ext rfl (pressBy_of_le hβ (hz.trans one_le_two))))]
      · rw [proj_surfaceHomeomorph_discMap, planePoint_one]
        rcases le_or_gt (z : ℂ).im 0 with h | h
        · rw [discPlane_of_im_nonpos h]
          linarith
        · simp only [discPlane, max_eq_right h.le]
          rw [div_le_iff₀ (by linarith)]
          linarith
  · rw [Surface.push, Surface.extend_of_notMem _ _ _ _ _ (himage ?_), Slide.map_bandMap]
    rw [proj_surfaceHomeomorph_bandMap, planePoint_one]
    have := bandPlane_im_neg (P.toEquiv (Sum.inl i) : ℕ) (P.toEquiv (Sum.inr i) : ℕ) w.2
    exact this.le.trans (by norm_num)

/-- The marked interval `Canon.GluingPattern.markedInterval` of a gluing pattern, a marked disc of
the surface with an isotopy which pushes the surface off it, is the marked interval
`GluingPattern.markedInterval`, a surface with the collar of a boundary interval: there is a
homeomorphism `φ` of the two surfaces which keeps the orientation, and the disc and the isotopy by
which discs are attached along the collar form a marked interval `J` of the first surface, which is
joined to `Canon.GluingPattern.markedInterval` by a path of marked intervals. -/
theorem markedInterval :
    ∃ (φ : (patternEquiv n P).Surface ≃ₜ (GluingPattern.markedInterval.{u} P).1)
      (J : Canon.MarkedInterval (patternEquiv n P).orientation),
      (∀ (f : Surface.plane.{u} false ⟶ (GluingPattern.markedInterval.{u} P).1) (v : ℂ),
        (patternEquiv n P).orientation.IsPositiveAt (φ.symm ∘ embeddedPlane f) v) ∧
      (∀ z : PlaneDisc, φ (J.disc.1 (0, z)) =
        embeddedPlane (Surface.planeProd .beyond .id ≫ (GluingPattern.markedInterval.{u} P).2)
          (spreadDisc z)) ∧
      (∀ (t : I) (x : (patternEquiv n P).Surface), φ (J.pushBy (t, x)) =
        Surface.Hom.toContinuousMap (Surface.push (GluingPattern.markedInterval.{u} P).2
          (GluingPattern.isProperAtEnd_collarHom P) (.mix t .id .squeeze)
            (fixesNonpos_mixSqueeze t)) (φ x)) ∧
      Joined J (patternEquiv n P).markedInterval :=
  ⟨surfaceHomeomorph P, ofCollar P, isPositiveAt_symm_embeddedPlane P, ofCollar_disc P,
    ofCollar_pushBy P, joined_collarStage _⟩

end Published.Links.MarkedInterval

end
