/-
The curves of a family of link pictures are immersed and pairwise disjoint, and each of them is
injective up to its period.
-/
import Canon.Lemmas.Kontsevich.Plat.Realize

/-!
# The curves of a family of link pictures are embedded circles

The curve `LinkPictureFamily.track` of a component of a family of link pictures with the
properties of a family of Morse links has nowhere vanishing velocity: inside an edge its height
has nonzero derivative, and at a critical point it is the chart of the picture, whose planar
velocity does not vanish.  Two points of the curves of two components coincide only if the
components are the same and the coordinates differ by a multiple of the number of edges of the
component: inside the edges this is the clause that different edges are at different positions
on a common height, and the clauses on the charts separate the critical points from the edges
and from each other.

## Main results

* `LinkPictureFamily.IsRealData.deriv_track_ne_zero`: the velocity of the curve of a component
  vanishes nowhere.
* `LinkPictureFamily.IsRealData.track_inj`: the curves of different components are disjoint and
  the curve of a component is injective up to the number of its edges.
-/

open scoped ContDiff

open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance Plat

variable {k : ℕ}

namespace LinkPictureFamily

variable {F : LinkPictureFamily k}

/-- The chart at a critical point has, at `0`, the height of the level of the critical
point. -/
theorem tipHeight_zero (u : ℝ) (e : Fin F.c) :
    (F.pic u).tipHeight e 0 = (F.pic u).tipLevel e := by
  unfold LinkPicture.tipHeight LinkPicture.tipLevel
  split <;> simp

section Track

variable {f : Fin F.c → ℝ → ℝ → ℂ} {c : ℝ → ℝ} {i : Fin k} {b : Fin F.c} {u : ℝ}

/-- The curve at a coordinate that is not an integer is a point of an edge. -/
theorem track_of_fract_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    F.track f c i b u x = F.edgePoint c (F.edgeAt i b ⌊x⌋) u (Int.fract x) := by
  unfold track
  rw [if_neg hx]

/-- The curve at a coordinate that is an integer is a critical point. -/
theorem track_of_fract_eq_zero {x : ℝ} (hx : Int.fract x = 0) :
    F.track f c i b u x = F.tipPoint f (F.edgeAt i b (⌊x⌋ - 1)) u 0 := by
  unfold track
  rw [if_pos hx]

end Track

namespace IsRealData

variable {Λ : Set ℝ} {f : Fin F.c → ℝ → ℝ → ℂ} {δ : ℝ} {c : ℝ → ℝ} {i j : Fin k}
  {b b' : Fin F.c} {u : ℝ}

/-- Inside an edge the height is one of the heights of the edge. -/
theorem alive_edgeHeight (h : F.IsRealData Λ f δ c) (hu : u ∈ Λ) (e : Fin F.c) {v : ℝ}
    (h0 : 0 < v) (h1 : v < 1) : (F.pic u).Alive e (F.edgeHeight c e u v) :=
  edgeHeight_mem_Ioo (h.c_pos u hu) (h.c_le u hu e) h0 h1

/-- The level of a critical point is not a height of either of its two edges. -/
theorem not_alive_tipLevel (h : F.IsRealData Λ f δ c) (hu : u ∈ Λ) (e : Fin F.c) :
    ¬ (F.pic u).Alive e ((F.pic u).tipLevel e) ∧
      ¬ (F.pic u).Alive (F.succ e) ((F.pic u).tipLevel e) := by
  cases hup : F.up e
  · have hl : (F.pic u).tipLevel e = F.lo e u := by
      show (if F.up e then F.hi e u else F.lo e u) = _
      rw [hup]
      rfl
    rw [hl]
    refine ⟨fun hal => lt_irrefl _ hal.1, fun hal => ?_⟩
    have h1 : F.lo (F.succ e) u < F.lo e u := hal.1
    rw [h.morse.lo_succ u hu e hup] at h1
    exact lt_irrefl _ h1
  · have hl : (F.pic u).tipLevel e = F.hi e u := by
      show (if F.up e then F.hi e u else F.lo e u) = _
      rw [hup]
      rfl
    rw [hl]
    refine ⟨fun hal => lt_irrefl _ hal.2, fun hal => ?_⟩
    have h1 : F.hi e u < F.hi (F.succ e) u := hal.2
    rw [h.morse.hi_succ u hu e hup] at h1
    exact lt_irrefl _ h1

/-- Two counts of steps, from the first edges of two components, that lead to the same edge:
the components are the same and the counts differ by a multiple of the number of edges. -/
theorem eq_of_edgeAt_eq (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hb' : (F.order j).head? = some b') {m m' : ℤ}
    (he : F.edgeAt i b m = F.edgeAt j b' m') :
    i = j ∧ ∃ q : ℤ, m - m' = q * ((F.order i).length : ℤ) := by
  have h1 : F.comp (F.edgeAt i b m) = i :=
    (h.morse.mem_order _ _).1 (edgeAt_mem (h.morse.nodup_order i) hb m)
  have h2 : F.comp (F.edgeAt j b' m') = j :=
    (h.morse.mem_order _ _).1 (edgeAt_mem (h.morse.nodup_order j) hb' m')
  have hij : i = j := by rw [← h1, ← h2, he]
  subst hij
  have hbb : b = b' := Option.some.inj (hb.symm.trans hb')
  subst hbb
  obtain ⟨q, hq⟩ := dvd_sub_of_edgeAt_eq (h.morse.nodup_order i) hb he
  exact ⟨rfl, q, by rw [hq, mul_comm]⟩

/-- A critical point of the curve of a component does not lie inside an edge of the curve of
any component. -/
theorem track_ne_of_fract (h : F.IsRealData Λ f δ c) (hu : u ∈ Λ) {x y : ℝ}
    (hx : Int.fract x = 0) (hy : Int.fract y ≠ 0) :
    F.track f c i b u x ≠ F.track f c j b' u y := by
  intro hxy
  rw [track_of_fract_eq_zero hx, track_of_fract_ne_zero hy] at hxy
  obtain ⟨hz, ht⟩ := spacePoint_inj hxy
  rw [tipHeight_zero] at ht
  have hy0 : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)
  have hal := h.alive_edgeHeight hu (F.edgeAt j b' ⌊y⌋) hy0 (Int.fract_lt_one y)
  rw [← ht] at hal hz
  obtain ⟨hn1, hn2⟩ := h.not_alive_tipLevel hu (F.edgeAt i b (⌊x⌋ - 1))
  by_cases hg1 : F.edgeAt j b' ⌊y⌋ = F.edgeAt i b (⌊x⌋ - 1)
  · rw [hg1] at hal
    exact hn1 hal
  · by_cases hg2 : F.edgeAt j b' ⌊y⌋ = F.succ (F.edgeAt i b (⌊x⌋ - 1))
    · rw [hg2] at hal
      exact hn2 hal
    · exact h.tips.2.2.1 u hu _ _ hg1 hg2 hal hz.symm

/-- **The curves are disjoint and injective.**  If the curves of two components of a family of
link pictures pass through the same point at a time, the components are the same and the two
coordinates differ by a multiple of the number of edges of the component. -/
theorem track_inj (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hb' : (F.order j).head? = some b') (hu : u ∈ Λ) {x y : ℝ}
    (hxy : F.track f c i b u x = F.track f c j b' u y) :
    i = j ∧ ∃ q : ℤ, x - y = q * ((F.order i).length : ℝ) := by
  by_cases hx : Int.fract x = 0
  · by_cases hy : Int.fract y = 0
    · -- two critical points
      have hxy' := hxy
      rw [track_of_fract_eq_zero hx, track_of_fract_eq_zero hy] at hxy'
      obtain ⟨hz, ht⟩ := spacePoint_inj hxy'
      rw [tipHeight_zero, tipHeight_zero] at ht
      have he : F.edgeAt i b (⌊x⌋ - 1) = F.edgeAt j b' (⌊y⌋ - 1) := by
        by_contra hne
        exact h.tips.2.2.2 u hu _ _ hne ht hz
      obtain ⟨hij, q, hq⟩ := h.eq_of_edgeAt_eq hb hb' he
      refine ⟨hij, q, ?_⟩
      have hxm : x = (⌊x⌋ : ℝ) := by
        have := Int.floor_add_fract x
        rw [hx, add_zero] at this
        exact this.symm
      have hym : y = (⌊y⌋ : ℝ) := by
        have := Int.floor_add_fract y
        rw [hy, add_zero] at this
        exact this.symm
      have hq' : ((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ) = (q : ℝ) * ((F.order i).length : ℝ) := by
        have : (⌊x⌋ - 1 : ℤ) - (⌊y⌋ - 1) = ⌊x⌋ - ⌊y⌋ := by ring
        rw [this] at hq
        exact_mod_cast hq
      rw [hxm, hym]
      exact hq'
    · exact absurd hxy (h.track_ne_of_fract hu hx hy)
  · by_cases hy : Int.fract y = 0
    · exact absurd hxy.symm (h.track_ne_of_fract hu hy hx)
    · -- two points inside edges
      have hxy' := hxy
      rw [track_of_fract_ne_zero hx, track_of_fract_ne_zero hy] at hxy'
      obtain ⟨hz, ht⟩ := spacePoint_inj hxy'
      have hx0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
      have hy0 : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)
      have halx := h.alive_edgeHeight hu (F.edgeAt i b ⌊x⌋) hx0 (Int.fract_lt_one x)
      have haly := h.alive_edgeHeight hu (F.edgeAt j b' ⌊y⌋) hy0 (Int.fract_lt_one y)
      have he : F.edgeAt i b ⌊x⌋ = F.edgeAt j b' ⌊y⌋ := by
        by_contra hne
        rw [← ht] at haly hz
        exact h.morse.pos_ne u hu _ _ _ hne halx haly hz
      obtain ⟨hij, q, hq⟩ := h.eq_of_edgeAt_eq hb hb' he
      refine ⟨hij, q, ?_⟩
      rw [← he] at ht
      have hfr : Int.fract x = Int.fract y :=
        edgeHeight_injOn (h.c_pos u hu) (h.c_le u hu _) ⟨hx0, Int.fract_lt_one x⟩
          ⟨hy0, Int.fract_lt_one y⟩ ht
      have hq' : ((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ) = (q : ℝ) * ((F.order i).length : ℝ) := by
        exact_mod_cast hq
      have hxs := Int.floor_add_fract x
      have hys := Int.floor_add_fract y
      linarith

/-- The curve of a component at a fixed time is differentiable. -/
theorem differentiableAt_track (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (x : ℝ) : DifferentiableAt ℝ (F.track f c i b u) x := by
  have h1 := h.contDiffAt_track hb hu x
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ => (u, y)) x := contDiffAt_const.prodMk contDiffAt_id
  have h3 : ContDiffAt ℝ ∞ (fun y : ℝ => F.track f c i b u y) x :=
    ContDiffAt.comp x (g := fun p : ℝ × ℝ => F.track f c i b p.1 p.2) h1 h2
  exact h3.differentiableAt (by simp)

/-- **The curves are immersed.**  The velocity of the curve of a component of a family of link
pictures vanishes nowhere: inside an edge the height has nonzero derivative, and at a critical
point the curve is the chart of the picture, whose velocity does not vanish. -/
theorem deriv_track_ne_zero (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (x : ℝ) : deriv (F.track f c i b u) x ≠ 0 := by
  intro h0
  have hd : HasDerivAt (F.track f c i b u) 0 x := by
    rw [← h0]
    exact (h.differentiableAt_track hb hu x).hasDerivAt
  have hcoord : ∀ l : Fin 3, HasDerivAt (fun y => F.track f c i b u y l) 0 x := fun l => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt x hd
    rw [map_zero] at h1
    exact h1
  have hc := h.c_pos u hu
  by_cases hx : Int.fract x = 0
  · -- at a critical point: the planar velocity of the chart
    have hxm : x = (⌊x⌋ : ℝ) := by
      have := Int.floor_add_fract x
      rw [hx, add_zero] at this
      exact this.symm
    set m : ℤ := ⌊x⌋ with hm
    set e := F.edgeAt i b (m - 1) with he
    obtain ⟨hδ, hchart, -, -⟩ := h.tips
    have hf' : deriv (f e u) 0 ≠ 0 := ((hchart e).2 u hu).1
    have hfd : HasDerivAt (f e u) (deriv (f e u) 0) 0 := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => f e p.1 p.2) (u, 0) :=
        (hchart e).1.contDiffAt (prod_mem_nhds (h.isOpen.mem_nhds hu) univ_mem)
      have h2 : ContDiffAt ℝ ∞ (fun w : ℝ => (u, w)) 0 := contDiffAt_const.prodMk contDiffAt_id
      have h3 : ContDiffAt ℝ ∞ (fun w : ℝ => f e u w) 0 :=
        ContDiffAt.comp 0 (g := fun p : ℝ × ℝ => f e p.1 p.2) h1 h2
      exact (h3.differentiableAt (by simp)).hasDerivAt
    have hin : HasDerivAt (fun y : ℝ => c u * (y - m)) (c u) x := by
      have := ((hasDerivAt_id x).sub_const (m : ℝ)).const_mul (c u)
      simpa using this
    have hg : HasDerivAt (fun y : ℝ => f e u (c u * (y - m))) (c u • deriv (f e u) 0) x :=
      HasDerivAt.scomp_of_eq x hfd hin (by rw [hxm]; simp)
    -- the curve near the critical point
    have hev : ∀ᶠ y in 𝓝 x, F.track f c i b u y = F.tipPoint f e u (c u * (y - m)) := by
      have habs : ContinuousAt (fun y : ℝ => |y - (m : ℝ)|) x :=
        (continuousAt_id.sub continuousAt_const).abs
      have h00 : |x - (m : ℝ)| = 0 := by rw [← hxm, sub_self, abs_zero]
      have e1 : ∀ᶠ y in 𝓝 x, |y - (m : ℝ)| < 1 / 3 :=
        habs.eventually_lt continuousAt_const (by rw [h00]; norm_num)
      have e2 : ∀ᶠ y in 𝓝 x, c u * |y - (m : ℝ)| < δ :=
        (continuousAt_const.mul habs).eventually_lt continuousAt_const (by
          show c u * |x - (m : ℝ)| < δ
          rw [h00, mul_zero]
          exact hδ)
      filter_upwards [e1, e2] with y hy1 hy2
      exact h.track_eq_tipPoint hb hu m hy1 hy2
    have hre : HasDerivAt (fun y => F.track f c i b u y 0) ((c u • deriv (f e u) 0).re) x := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg
      refine HasDerivAt.congr_of_eventuallyEq h1 ?_
      filter_upwards [hev] with y hy
      rw [hy]
      rfl
    have him : HasDerivAt (fun y => F.track f c i b u y 1) ((c u • deriv (f e u) 0).im) x := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg
      refine HasDerivAt.congr_of_eventuallyEq h1 ?_
      filter_upwards [hev] with y hy
      rw [hy]
      rfl
    have h1 : (c u • deriv (f e u) 0).re = 0 := hre.unique (hcoord 0)
    have h2 : (c u • deriv (f e u) 0).im = 0 := him.unique (hcoord 1)
    have h3 : c u • deriv (f e u) 0 = 0 := Complex.ext h1 h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact hc.ne' h4
    · exact hf' h4
  · -- inside an edge: the derivative of the height
    have hx0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have hxs := Int.floor_add_fract x
    set m : ℤ := ⌊x⌋ with hm
    set e := F.edgeAt i b m with he
    have h1 : (m : ℝ) < x := by linarith
    have h2 : x < (m : ℝ) + 1 := by
      have := Int.fract_lt_one x
      linarith
    have hev : ∀ᶠ y in 𝓝 x, F.track f c i b u y 2 = F.edgeHeight c e u (y - m) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      rw [track_eq_edgePoint hy.1 hy.2]
      rfl
    have hE : HasDerivAt (fun y : ℝ => F.edgeHeight c e u (y - m))
        (deriv (F.edgeHeight c e u) (x - m)) x :=
      HasDerivAt.comp_sub_const x (m : ℝ)
        (hasDerivAt_edgeHeight c e u (x - m)).differentiableAt.hasDerivAt
    have h3 : deriv (F.edgeHeight c e u) (x - m) = 0 :=
      (hE.congr_of_eventuallyEq hev).unique (hcoord 2)
    exact deriv_edgeHeight_ne_zero hc (h.c_le u hu e) (by linarith) (by linarith) h3

end IsRealData

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
