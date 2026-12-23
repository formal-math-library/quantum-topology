/-
The standard graph of a state of a thickened trivalent ribbon graph.
-/
import Canon.Bridge.Proofs.CGP.Exists.Loose
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core

/-!
# The state graphs of a thickened ribbon graph

In a drawing of a thickened trivalent ribbon graph a state is drawn by one coupon at each vertex,
flat in the middle of the vertex chart with its top base towards the legs, and one straight ribbon
along the middle of each edge, with the blackboard framing of the top sheet. The bottom bases of
the coupons are empty; the three legs are attached to the top base in the order of their first
coordinates. The colours of the ribbons and of the coupons are arbitrary.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.coupColour`: the object carried by a vertex coupon.
* `LatticeConjectures.Skein.ThickGraph.stateShape`: the data of a state graph.

## Main results

* `LatticeConjectures.Skein.ThickGraph.stateShape_isLoose`: they are loose data.
* `LatticeConjectures.Skein.ThickGraph.shapePoints_stateShape_subset`: they lie in the region.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- A smooth bounded increasing reparametrisation of the symmetric interval: it is odd, takes
`1` to `1` and `4 / 5` to `25 / 29`. -/
def bend (x : ℝ) : ℝ := 5 * x / (4 + x ^ 2)

/-- The reparametrisation `bend` is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    fun x => by positivity

/-- The values of `bend` have absolute value at most `5 / 4`. -/
theorem bend_mem (x : ℝ) : bend x ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := by
  have h : (0 : ℝ) < 4 + x ^ 2 := by positivity
  constructor
  · rw [bend, le_div_iff₀ h]
    nlinarith [sq_nonneg (x + 2)]
  · rw [bend, div_le_iff₀ h]
    nlinarith [sq_nonneg (x - 2)]

/-- The velocity of `bend`. -/
theorem hasDerivAt_bend (x : ℝ) :
    HasDerivAt bend (5 * (4 - x ^ 2) / (4 + x ^ 2) ^ 2) x := by
  refine (((hasDerivAt_id x).const_mul (5 : ℝ)).div ((hasDerivAt_pow 2 x).const_add 4)
    (by positivity)).congr_deriv ?_
  simp only [id_eq]
  ring

/-- On the symmetric interval `bend` increases. -/
theorem strictMonoOn_bend : StrictMonoOn bend (Icc (-1) 1) := by
  intro x hx y hy hxy
  rw [bend, bend, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h4 : (0 : ℝ) < 4 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2, mul_self_nonneg (x + y)]
  nlinarith [mul_pos (sub_pos.2 hxy) h4]

/-- The velocity of `bend` after the affine map of the unit interval onto the symmetric one,
positive inside the interval. -/
theorem exists_hasDerivAt_bend_affine {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ δ > (0 : ℝ), HasDerivAt (fun x => bend (2 * x - 1)) δ x := by
  refine ⟨_, ?_, (hasDerivAt_bend (2 * x - 1)).comp (h₂ := bend) x
    (by simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1)⟩
  have h : (0 : ℝ) < 4 - (2 * x - 1) ^ 2 := by nlinarith [hx.1, hx.2]
  positivity

/-- `bend` after the affine map of the unit interval onto the symmetric one is injective. -/
theorem injOn_bend_affine : InjOn (fun x : ℝ => bend (2 * x - 1)) (Icc 0 1) := fun x hx y hy h => by
  have := strictMonoOn_bend.injOn (x₁ := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (x₂ := 2 * y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩ h
  linarith

/-- The length parameter of a state ribbon, from a little before the start of the band to a
little after its end. -/
def edgeParam (s : ℝ) : ℝ := 1 / 2 + 9 / 16 * bend (2 * s - 1)

/-- The values of `edgeParam` lie strictly between `-1 / 4` and `5 / 4`. -/
theorem edgeParam_mem (s : ℝ) : edgeParam s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
  obtain ⟨h1, h2⟩ := bend_mem (2 * s - 1)
  constructor <;> rw [edgeParam] <;> linarith

/-- The length parameter increases on the unit interval. -/
theorem strictMonoOn_edgeParam : StrictMonoOn edgeParam (Icc 0 1) := fun x hx y hy hxy => by
  have h := strictMonoOn_bend (a := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (b := 2 * y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  rw [edgeParam, edgeParam]
  linarith

/-- The length parameter of the unit interval runs from `-1 / 16` to `17 / 16`. -/
theorem edgeParam_zero_one : edgeParam 0 = -(1 / 16) ∧ edgeParam 1 = 17 / 16 := by
  norm_num [edgeParam, bend]

/-- The velocity of the length parameter. -/
theorem exists_hasDerivAt_edgeParam {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, HasDerivAt edgeParam δ s := by
  refine ⟨_, ?_, (((hasDerivAt_bend (2 * s - 1)).comp s
    (((hasDerivAt_id s).const_mul 2).sub_const 1)).const_mul (9 / 16)).const_add (1 / 2)⟩
  have h : (0 : ℝ) < 4 - (2 * s - 1) ^ 2 := by nlinarith [hs.1, hs.2]
  have := div_pos (mul_pos (by norm_num : (0 : ℝ) < 5) h)
    (pow_pos (by positivity : (0 : ℝ) < 4 + (2 * s - 1) ^ 2) 2)
  positivity

/-- The square of a state coupon in the chart of its vertex. -/
def couponSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (29 / 25 * bend (2 * q.1 - 1), 1 / 2 + 1 / 4 * bend (2 * q.2 - 1), 0)

/-- The square of a state coupon lies in the body of the vertex chart. -/
theorem couponSquare_mem (q : ℝ × ℝ) : couponSquare q ∈ vertexDom := by
  obtain ⟨h1, h2⟩ := bend_mem (2 * q.1 - 1)
  obtain ⟨h3, h4⟩ := bend_mem (2 * q.2 - 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [couponSquare] <;> linarith

/-- The square of a state coupon lies at height at most `3 / 4`, and reaches it on its top base. -/
theorem couponSquare_height {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (couponSquare q).2.1 ≤ 3 / 4 ∧ ((couponSquare q).2.1 = 3 / 4 → q.2 = 1) := by
  obtain ⟨-, hq2⟩ := hq
  have hb : bend 1 = 1 := by norm_num [bend]
  have hle := strictMonoOn_bend.monotoneOn (a := 2 * q.2 - 1)
    ⟨by linarith [hq2.1], by linarith [hq2.2]⟩ (b := 1) ⟨by norm_num, le_rfl⟩
    (by linarith [hq2.2])
  refine ⟨by simp only [couponSquare]; linarith, fun h => ?_⟩
  by_contra hne
  have hlt := strictMonoOn_bend (a := 2 * q.2 - 1) ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
    (b := 1) ⟨by norm_num, le_rfl⟩ (by linarith [lt_of_le_of_ne hq2.2 hne])
  simp only [couponSquare] at h
  linarith

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The two ends of an edge as darts: the tail for `false` and the other dart for `true`. -/
def endDart (e : E) (b : Bool) : D :=
  bif b then Γ.flip (G.tail e) else G.tail e

/-- Which end of its edge a dart is. -/
def isHead (d : D) : Bool :=
  decide (d ≠ G.tail (Γ.edge d))

/-- The edge of an end is that edge. -/
theorem edge_endDart (e : E) (b : Bool) : Γ.edge (G.endDart e b) = e := by
  cases b <;> simp [endDart, Γ.edge_flip_apply, G.edge_tail]

/-- An end dart knows its end. -/
theorem isHead_endDart (e : E) (b : Bool) : G.isHead (G.endDart e b) = b := by
  cases b <;> simp [isHead, endDart, Γ.edge_flip_apply, G.edge_tail, Γ.flip_ne]

/-- A dart is the end of its edge that it says it is. -/
theorem endDart_isHead (d : D) : G.endDart (Γ.edge d) (G.isHead d) = d := by
  rcases (Γ.edge_eq_iff d (G.tail (Γ.edge d))).1 (G.edge_tail _).symm with h | h <;>
    by_cases hd : d = G.tail (Γ.edge d)
  all_goals first
    | (simp only [endDart, isHead, decide_not, hd.symm, decide_true, Bool.not_true]; rfl)
    | (simp only [endDart, isHead, decide_not, decide_eq_false hd, Bool.not_false, cond_true]
       rw [h] at hd ⊢; simp_all [Γ.flip_flip])

section Geometry

/-- The point at length `t` of the lane of an edge at distance `u` to the left of its middle. -/
def lanePoint (e : E) (u t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ 0 then
    G.vertexMap (Γ.vert (G.tail e)) (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0)
  else if t < 1 then G.bandMap e (t, u, 0)
  else G.vertexMap (Γ.vert (Γ.flip (G.tail e)))
    (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0)

/-- The framing at length `t` of a lane: towards the top sheet. -/
def laneFraming (e : E) (u t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ 0 then fderiv ℝ (G.vertexMap (Γ.vert (G.tail e)))
    (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0) (0, 0, 1)
  else if t < 1 then fderiv ℝ (G.bandMap e) (t, u, 0) (0, 0, 1)
  else fderiv ℝ (G.vertexMap (Γ.vert (Γ.flip (G.tail e))))
    (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0) (0, 0, 1)

/-- The point at length `t` of the middle line of an edge. -/
abbrev corePoint (e : E) (t : ℝ) : ℝ × ℝ × ℝ :=
  G.lanePoint e 0 t

/-- The framing at length `t` of the middle line of an edge: towards the top sheet. -/
abbrev coreFraming (e : E) (t : ℝ) : ℝ × ℝ × ℝ :=
  G.laneFraming e 0 t

/-- A point of a leg line below height `2` is in the vertex chart. -/
theorem legLine_mem_vertexDom {d : D} {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 2) :
    ((legPosition Γ G.base d, y, 0) : ℝ × ℝ × ℝ) ∈ vertexDom := by
  obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d
  exact ⟨⟨by linarith, by linarith⟩, hy, by norm_num⟩

/-- The middle line of a band is in the band chart. -/
theorem midLine_mem_bandDom {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandDom :=
  ⟨ht, by norm_num, by norm_num⟩

/-- A point of a lane below height `2` is in the vertex chart. -/
theorem lanePlace_mem_vertexDom {d : D} {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 2) :
    ((legPosition Γ G.base d + x, y, 0) : ℝ × ℝ × ℝ) ∈ vertexDom := by
  obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy, by norm_num⟩

/-- Near its start a band is the affinely moved vertex chart, with the same direction across
the sheets. -/
theorem band_start_frame (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    G.bandMap e (t, u, 0) =
        G.vertexMap (Γ.vert (G.tail e)) (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0) ∧
      fderiv ℝ (G.bandMap e) (t, u, 0) (0, 0, 1) =
        fderiv ℝ (G.vertexMap (Γ.vert (G.tail e)))
          (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0) (0, 0, 1) := by
  have hq : ((t, u, 0) : ℝ × ℝ × ℝ) ∈ bandDom :=
    ⟨⟨ht.1, by linarith [ht.2]⟩, hu, by norm_num⟩
  have hv : ((legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0) : ℝ × ℝ × ℝ) ∈ vertexDom := by
    simpa [sub_eq_add_neg] using G.lanePlace_mem_vertexDom (d := G.tail e)
      (x := -(u / 4)) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (y := 1 + 4 * t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨G.bandMap_start e _ hq ht.2, ?_⟩
  have hb : DifferentiableAt ℝ (G.bandMap e) (t, u, 0) :=
    ((G.bandMap_positive e).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds hq)).differentiableAt
      (by simp)
  have hw : DifferentiableAt ℝ (G.vertexMap (Γ.vert (G.tail e)))
      (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0) :=
    ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds hv)).differentiableAt (by simp)
  have hl : ∀ c : ℝ × ℝ × ℝ, HasDerivAt (fun z : ℝ => (c.1, c.2.1, z)) (0, 0, 1) 0 := fun c =>
    (hasDerivAt_const (0 : ℝ) c.1).prodMk
      ((hasDerivAt_const (0 : ℝ) c.2.1).prodMk (hasDerivAt_id 0))
  have h1 := hb.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl (t, u, 0))
  have h2 := hw.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hl (legPosition Γ G.base (G.tail e) - u / 4, 1 + 4 * t, 0))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz
  simp only [Function.comp_apply]
  rw [G.bandMap_start e (t, u, z) ⟨⟨ht.1, by linarith [ht.2]⟩, hu, hz⟩ ht.2]

/-- Near its end a band is the affinely moved vertex chart, with the same direction across the
sheets. -/
theorem band_end_frame (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (3 / 4 : ℝ) 1) :
    G.bandMap e (t, u, 0) = G.vertexMap (Γ.vert (Γ.flip (G.tail e)))
        (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0) ∧
      fderiv ℝ (G.bandMap e) (t, u, 0) (0, 0, 1) =
        fderiv ℝ (G.vertexMap (Γ.vert (Γ.flip (G.tail e))))
          (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0) (0, 0, 1) := by
  have hq : ((t, u, 0) : ℝ × ℝ × ℝ) ∈ bandDom :=
    ⟨⟨by linarith [ht.1], ht.2⟩, hu, by norm_num⟩
  have hv : ((legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0) : ℝ × ℝ × ℝ) ∈
      vertexDom := G.lanePlace_mem_vertexDom ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨G.bandMap_end e _ hq ht.1, ?_⟩
  have hb : DifferentiableAt ℝ (G.bandMap e) (t, u, 0) :=
    ((G.bandMap_positive e).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds hq)).differentiableAt
      (by simp)
  have hw : DifferentiableAt ℝ (G.vertexMap (Γ.vert (Γ.flip (G.tail e))))
      (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0) :=
    ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds hv)).differentiableAt (by simp)
  have hl : ∀ c : ℝ × ℝ × ℝ, HasDerivAt (fun z : ℝ => (c.1, c.2.1, z)) (0, 0, 1) 0 := fun c =>
    (hasDerivAt_const (0 : ℝ) c.1).prodMk
      ((hasDerivAt_const (0 : ℝ) c.2.1).prodMk (hasDerivAt_id 0))
  have h1 := hb.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl (t, u, 0))
  have h2 := hw.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hl (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1 + 4 * (1 - t), 0))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz
  simp only [Function.comp_apply]
  rw [G.bandMap_end e (t, u, z) ⟨⟨by linarith [ht.1], ht.2⟩, hu, hz⟩ ht.1]

/-- Near every length the lane and its framing are given by one chart, along a line that
the length parametrises at a non-zero constant speed. -/
theorem exists_lane_chart (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    ∃ (m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (N : Set (ℝ × ℝ × ℝ)) (p w : ℝ × ℝ × ℝ), IsOpen N ∧
      IsPositiveMap m N ∧ p + t • w ∈ N ∧ (w = (1, 0, 0) ∨ w.1 = 0 ∧ w.2.1 ≠ 0 ∧ w.2.2 = 0) ∧
      (G.lanePoint e u =ᶠ[𝓝 t] fun τ => m (p + τ • w)) ∧
      G.laneFraming e u =ᶠ[𝓝 t] fun τ => fderiv ℝ m (p + τ • w) (0, 0, 1) := by
  by_cases h0 : t < 1 / 8
  · refine ⟨G.vertexMap (Γ.vert (G.tail e)), vertexDom,
      (legPosition Γ G.base (G.tail e) - u / 4, 1, 0), (0, 4, 0), isOpen_vertexDom,
      G.vertexMap_positive _, ?_, Or.inr ⟨rfl, by norm_num, rfl⟩, ?_, ?_⟩
    · simpa [mul_comm, sub_eq_add_neg] using
        G.lanePlace_mem_vertexDom (d := G.tail e) (x := -(u / 4))
          ⟨by linarith [hu.2], by linarith [hu.1]⟩ (y := 1 + 4 * t)
          ⟨by linarith [ht.1], by linarith⟩
    all_goals
      filter_upwards [Ioo_mem_nhds ht.1 h0] with τ hτ
      simp only [lanePoint, laneFraming, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_mul,
        add_zero, mul_comm τ]
      by_cases hτ0 : τ ≤ 0
      · rw [if_pos hτ0]
      · have hb := G.band_start_frame e hu (t := τ) ⟨not_le.1 hτ0, by linarith [hτ.2]⟩
        rw [if_neg hτ0, if_pos (by linarith [hτ.2])]
        first | exact hb.1 | exact hb.2
  by_cases h1 : t < 7 / 8
  · refine ⟨G.bandMap e, bandDom, (0, u, 0), (1, 0, 0), isOpen_bandDom, G.bandMap_positive e, ?_,
      Or.inl rfl, ?_, ?_⟩
    · simpa using (show ((t, u, 0) : ℝ × ℝ × ℝ) ∈ bandDom from
        ⟨⟨by linarith, by linarith⟩, hu, by norm_num⟩)
    all_goals
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < t by linarith) (show t < 1 by linarith)]
        with τ hτ
      simp [lanePoint, laneFraming, not_le.2 hτ.1, hτ.2]
  · refine ⟨G.vertexMap (Γ.vert (Γ.flip (G.tail e))), vertexDom,
      (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 5, 0), (0, -4, 0), isOpen_vertexDom,
      G.vertexMap_positive _, ?_, Or.inr ⟨rfl, by norm_num, rfl⟩, ?_, ?_⟩
    · have := G.lanePlace_mem_vertexDom (d := Γ.flip (G.tail e)) (x := u / 4)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ (y := 1 + 4 * (1 - t))
        ⟨by linarith [ht.2], by linarith⟩
      convert this using 1
      simp [Prod.ext_iff]
      ring
    all_goals
      filter_upwards [Ioo_mem_nhds (show (3 / 4 : ℝ) < t by linarith) ht.2] with τ hτ
      simp only [lanePoint, laneFraming, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
        add_zero, show (5 : ℝ) + τ * -4 = 1 + 4 * (1 - τ) by ring]
      by_cases hτ1 : τ < 1
      · have hb := G.band_end_frame e hu (t := τ) ⟨hτ.1, hτ1⟩
        rw [if_neg (by linarith [hτ.1]), if_pos hτ1]
        first | exact hb.1 | exact hb.2
      · rw [if_neg (by linarith [hτ.1]), if_neg hτ1]

/-- The lane and its framing are smooth. -/
theorem contDiffAt_lane (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    ContDiffAt ℝ ∞ (G.lanePoint e u) t ∧ ContDiffAt ℝ ∞ (G.laneFraming e u) t := by
  obtain ⟨m, N, p, w, hN, hm, hp, -, h1, h2⟩ := G.exists_lane_chart e hu ht
  have hl : ContDiffAt ℝ ∞ (fun τ : ℝ => p + τ • w) t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hmp : ContDiffAt ℝ ∞ m (p + t • w) := hm.contDiffOn.contDiffAt (hN.mem_nhds hp)
  exact ⟨(hmp.comp t hl).congr_of_eventuallyEq h1,
    (((hmp.fderiv_right (m := ∞) (by simp)).comp t hl).clm_apply
      contDiffAt_const).congr_of_eventuallyEq h2⟩

/-- The framing of the lane is nowhere tangent to it. -/
theorem independent_lane (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {t δ : ℝ}
    (ht : t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) (hδ : δ ≠ 0) :
    LinearIndependent ℝ ![δ • deriv (G.lanePoint e u) t, G.laneFraming e u t] := by
  obtain ⟨m, N, p, w, hN, hm, hp, hw, h1, h2⟩ := G.exists_lane_chart e hu ht
  have hl : HasDerivAt (fun τ : ℝ => p + τ • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add p
  have hc := ((hm.contDiffOn.contDiffAt (hN.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  rw [h1.deriv_eq, h2.eq_of_nhds, show (fun τ : ℝ => m (p + τ • w)) = m ∘ fun τ => p + τ • w
    from rfl, hc.deriv]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add] at hab
  have hz := injective_of_det3_pos _ (hm.det_pos _ hp) (hab.trans (map_zero _).symm)
  rcases hw with rfl | ⟨hw1, hw2, hw3⟩
  · simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
      Prod.ext_iff, Prod.fst_zero, mul_eq_zero, hδ, or_false, Prod.snd_zero, true_and] at hz
    exact hz
  · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.ext_iff, Prod.fst_add,
      Prod.smul_fst, hw1, add_zero, Prod.fst_zero, Prod.snd_add, Prod.smul_snd, Prod.snd_zero,
      mul_eq_zero, hδ, hw2, or_self, or_false, hw3, zero_add, true_and] at hz
    exact hz

/-- Every length of a middle line gives a point of a vertex body or a point of its band. -/
theorem corePoint_cases (e : E) (t : ℝ) :
    (t ≤ 0 ∧ G.corePoint e t = G.vertexMap (Γ.vert (G.endDart e false))
        (legPosition Γ G.base (G.endDart e false), 1 + 4 * t, 0)) ∨
      (t ∈ Ioo (0 : ℝ) 1 ∧ G.corePoint e t = G.bandMap e (t, 0, 0)) ∨
      (1 ≤ t ∧ G.corePoint e t = G.vertexMap (Γ.vert (G.endDart e true))
        (legPosition Γ G.base (G.endDart e true), 1 + 4 * (1 - t), 0)) := by
  unfold corePoint lanePoint
  simp only [zero_div, sub_zero, add_zero]
  split_ifs with h0 h1
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨not_le.1 h0, h1⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨not_lt.1 h1, rfl⟩)

/-- A point of a band is not a point of a vertex body. -/
theorem bandMap_ne_vertexMap (e : E) {q p : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) (v : V)
    (hp : p ∈ vertexDom) (hy : p.2.1 ≤ 1) : G.bandMap e q ≠ G.vertexMap v p := by
  intro h
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hb : ((q.1, q.2.1, q.2.2) : ℝ × ℝ × ℝ) ∈ bandDom := ⟨hq1, hq2, hq3⟩
  rcases G.overlap e q hb v p hp h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
  · obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base (G.tail e)
    have hmem : ((legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) : ℝ × ℝ × ℝ) ∈
        vertexDom := ⟨⟨by linarith [hq2.1, hq2.2], by linarith [hq2.1, hq2.2]⟩,
          ⟨by linarith [hq1.1], by linarith⟩, hq3⟩
    have := (G.vertexMap_positive _).injOn hp hmem (h.symm.trans (G.bandMap_start e q hb ht))
    rw [this] at hy
    linarith [hq1.1]
  · obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base (Γ.flip (G.tail e))
    have hmem : ((legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1),
        q.2.2) : ℝ × ℝ × ℝ) ∈ vertexDom :=
      ⟨⟨by linarith [hq2.1, hq2.2], by linarith [hq2.1, hq2.2]⟩,
        ⟨by linarith [hq1.2], by linarith⟩, hq3⟩
    have := (G.vertexMap_positive _).injOn hp hmem (h.symm.trans (G.bandMap_end e q hb ht))
    rw [this] at hy
    linarith [hq1.2]

/-- Darts at one vertex of a trivalent map with the same leg position are equal. -/
theorem legPosition_inj (hΓ : Γ.IsTrivalent) {d d' : D} (hv : Γ.vert d = Γ.vert d')
    (h : legPosition Γ G.base d = legPosition Γ G.base d') : d = d' := by
  have hb := G.vert_base (Γ.vert d)
  have h1 : Γ.rot (G.base (Γ.vert d)) ≠ G.base (Γ.vert d) := (hΓ _).2
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d) hb.symm with
    e | e | e <;>
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d')
      (hv.symm.trans hb.symm) with e' | e' | e' <;>
  first
    | exact e.trans e'.symm
    | (exfalso
       simp only [legPosition, ← hv] at h
       rw [e, e'] at h
       simp [Γ.vert_rot_apply, hb, h1, hΓ.rot_rot_ne, hΓ.rot_rot_ne_rot] at h <;> norm_num at h)

/-- At the start and at the end of its parameter a state ribbon is on the top base of the coupon
of that vertex, leaving it along the leg, with the framing of the top sheet. -/
theorem core_end (e : E) (b : Bool) : ∃ δ > (0 : ℝ),
    G.corePoint e (edgeParam (level b)) =
        G.vertexMap (Γ.vert (G.endDart e b)) (legPosition Γ G.base (G.endDart e b), 3 / 4, 0) ∧
      G.coreFraming e (edgeParam (level b)) = fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
        (legPosition Γ G.base (G.endDart e b), 3 / 4, 0) (0, 0, 1) ∧
      -outward b • deriv (fun s => G.corePoint e (edgeParam s)) (level b) =
        δ • fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
          (legPosition Γ G.base (G.endDart e b), 3 / 4, 0) (0, 1, 0) := by
  obtain ⟨hlo, hhi⟩ := edgeParam_zero_one
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_edgeParam (s := level b) (by cases b <;> simp [level])
  set d := G.endDart e b with hdart
  refine ⟨δ * 4, by positivity, ?_⟩
  let line : ℝ → ℝ × ℝ × ℝ := fun t =>
    (legPosition Γ G.base d, 1 + 4 * (bif b then 1 - t else t), 0)
  have hline : HasDerivAt line ((-outward b * 4) • (0, 1, 0)) (edgeParam (level b)) := by
    refine ((hasDerivAt_const _ _).prodMk ((((?_ : HasDerivAt (fun t => bif b then 1 - t else t)
      (-outward b) (edgeParam (level b))).const_mul 4).const_add 1).prodMk
        (hasDerivAt_const _ (0 : ℝ)))).congr_deriv (by simp; ring)
    cases b
    · simpa [outward, Function.id_def] using hasDerivAt_id (edgeParam (level false))
    · simpa [outward] using (hasDerivAt_id _).const_sub (1 : ℝ)
  have hat : line (edgeParam (level b)) = (legPosition Γ G.base d, 3 / 4, 0) := by
    cases b <;> simp [line, level, hlo, hhi] <;> norm_num
  have hev : (G.corePoint e =ᶠ[𝓝 (edgeParam (level b))] fun t => G.vertexMap (Γ.vert d) (line t)) ∧
      G.coreFraming e (edgeParam (level b)) =
        fderiv ℝ (G.vertexMap (Γ.vert d)) (line (edgeParam (level b))) (0, 0, 1) := by
    cases b
    · refine ⟨?_, by simp [laneFraming, line, level, hlo, hdart, endDart]⟩
      filter_upwards [Iio_mem_nhds (show edgeParam (level false) < 0 by simp [level, hlo])]
        with t ht
      simp [lanePoint, line, le_of_lt (show t < 0 from ht), hdart, endDart]
    · refine ⟨?_, by norm_num [laneFraming, line, level, hhi, hdart, endDart]⟩
      filter_upwards [Ioi_mem_nhds (show 1 < edgeParam (level true) by simp [level, hhi]; norm_num)]
        with t ht
      simp [lanePoint, line, not_le.2 (lt_trans one_pos (show 1 < t from ht)),
        not_lt.2 (le_of_lt (show 1 < t from ht)), hdart, endDart]
  refine ⟨by rw [hev.1.eq_of_nhds, hat], by rw [hev.2, hat], ?_⟩
  have hm : HasFDerivAt (G.vertexMap (Γ.vert d))
      (fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, 3 / 4, 0))
      (line (edgeParam (level b))) := by
    rw [hat]
    exact (((G.vertexMap_positive _).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (G.legLine_mem_vertexDom ⟨by norm_num, by norm_num⟩))).differentiableAt (by simp)).hasFDerivAt
  have hc := ((hm.comp_hasDerivAt _ hline).congr_of_eventuallyEq hev.1).scomp (level b) hd
  change -outward b • deriv (G.corePoint e ∘ edgeParam) (level b) = _
  rw [hc.deriv, map_smul, smul_smul, smul_smul]
  congr 1
  cases b <;> simp [outward]

/-- The base leg is at `1`, the next one at `0` and the last one at `-1`. -/
theorem legPosition_values (hΓ : Γ.IsTrivalent) (v : V) :
    legPosition Γ G.base (G.base v) = 1 ∧ legPosition Γ G.base (Γ.rot (G.base v)) = 0 ∧
      legPosition Γ G.base (Γ.rot (Γ.rot (G.base v))) = -1 := by
  simp [legPosition, Γ.vert_rot_apply, G.vert_base, (hΓ _).2, hΓ.rot_rot_ne]

/-- The middles of the edges meet only at one point of one edge. -/
theorem corePoint_edgeParam_inj (hΓ : Γ.IsTrivalent) {e e' : E} {s s' : ℝ}
    (h : G.corePoint e (edgeParam s) = G.corePoint e' (edgeParam s')) :
    e = e' ∧ edgeParam s = edgeParam s' := by
  obtain ⟨h0, h1⟩ := edgeParam_mem s
  obtain ⟨h0', h1'⟩ := edgeParam_mem s'
  have hend : ∀ {e e' : E} {b b' : Bool}, Γ.vert (G.endDart e b) = Γ.vert (G.endDart e' b') →
      legPosition Γ G.base (G.endDart e b) = legPosition Γ G.base (G.endDart e' b') →
      e = e' ∧ b = b' := fun {e e' b b'} hv hl => by
    have := G.legPosition_inj hΓ hv hl
    exact ⟨by rw [← G.edge_endDart e b, this, G.edge_endDart],
      by rw [← G.isHead_endDart e b, this, G.isHead_endDart]⟩
  rcases G.corePoint_cases e (edgeParam s) with
    ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;>
  rcases G.corePoint_cases e' (edgeParam s') with
    ⟨ht', he'⟩ | ⟨ht', he'⟩ | ⟨ht', he'⟩ <;> rw [he, he'] at h
  all_goals
    first
    | (exfalso
       refine G.bandMap_ne_vertexMap _ (midLine_mem_bandDom ht) _
         (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) (by simp; linarith) h)
    | (exfalso
       refine G.bandMap_ne_vertexMap _ (midLine_mem_bandDom ht') _
         (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) (by simp; linarith) h.symm)
    | (obtain ⟨hv, hp⟩ := G.vertexMap_inj
         (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
         (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) h
       simp only [Prod.mk.injEq] at hp
       obtain ⟨he1, he2⟩ := hend hv hp.1
       first
       | exact absurd he2 (by decide)
       | exact ⟨he1, by linarith [hp.2.1]⟩)
    | skip
  have hne : ∀ {e e' : E}, e ≠ e' →
      G.bandMap e (edgeParam s, 0, 0) ≠ G.bandMap e' (edgeParam s', 0, 0) :=
    fun {e e'} hne heq => Set.disjoint_left.1 (G.bandMap_disjoint hne)
      (mem_image_of_mem _ (midLine_mem_bandDom ht))
      (heq ▸ mem_image_of_mem _ (midLine_mem_bandDom ht'))
  obtain he0 : e = e' := by
    by_contra hcon
    exact hne hcon h
  rw [← he0] at h
  exact ⟨he0, (Prod.mk.inj ((G.bandMap_positive _).injOn (midLine_mem_bandDom ht)
    (midLine_mem_bandDom ht') h)).1⟩

/-- The middle of an edge meets a coupon square only at an end, on the top base. -/
theorem exists_level_of_corePoint_eq {e : E} {v : V} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : G.corePoint e (edgeParam s) = G.vertexMap v (couponSquare q)) :
    ∃ b, edgeParam s = edgeParam (level b) ∧ q.2 = 1 ∧ Γ.vert (G.endDart e b) = v := by
  obtain ⟨hy, hy'⟩ := couponSquare_height hq
  obtain ⟨hlo, hhi⟩ := edgeParam_zero_one
  have hm0 := strictMonoOn_edgeParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have hm1 := strictMonoOn_edgeParam.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  rcases G.corePoint_cases e (edgeParam s) with
    ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;> rw [he] at h
  · obtain ⟨hv, hp⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
      (couponSquare_mem q) h
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp
    simp only at this
    exact ⟨false, by simp only [level]; norm_num; linarith, hy' (by linarith), hv⟩
  · exact absurd h (G.bandMap_ne_vertexMap _ (midLine_mem_bandDom ht) _ (couponSquare_mem q)
      (by linarith))
  · obtain ⟨hv, hp⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
      (couponSquare_mem q) h
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp
    simp only at this
    exact ⟨true, by simp only [level]; norm_num; linarith, hy' (by linarith), hv⟩

end Geometry

section State

variable [Fintype V] [Fintype E]

/-- The underlying graph of a state: a ribbon for each edge, running from the tail and directed
by `up`, and a coupon for each vertex, with the three legs on its top base from left to right. -/
abbrev stateGraph (hΓ : Γ.IsTrivalent) (up : E → Bool) : RibbonGraphB where
  ribbons := Fintype.card E
  coupons := Fintype.card V
  dir r := up ((Fintype.equivFin E).symm r)
  annular _ := false
  legs c top :=
    bif top then
      [Γ.rot (Γ.rot (G.base ((Fintype.equivFin V).symm c))),
        Γ.rot (G.base ((Fintype.equivFin V).symm c)), G.base ((Fintype.equivFin V).symm c)].map
          fun d => (Fintype.equivFin E (Γ.edge d), G.isHead d)
    else []
  legs_nodup c top := by
    cases top
    · exact List.nodup_nil
    · refine List.Nodup.map (fun d d' h => ?_) ?_
      · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
        rw [← G.endDart_isHead d, ← G.endDart_isHead d', h.1, h.2]
      · simp [(hΓ _).2, hΓ.rot_rot_ne]
  legs_disjoint c top c' top' hne := by
    cases top
    · exact List.disjoint_nil_left _
    cases top'
    · exact List.disjoint_nil_right _
    intro x hx hx'
    simp only [cond_true, List.mem_map] at hx hx'
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨d', hd', hdd⟩ := hx'
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hdd
    obtain rfl : d' = d := by rw [← G.endDart_isHead d, ← G.endDart_isHead d', hdd.1, hdd.2]
    have hv : ∀ {w : V} {d : D}, d ∈ [Γ.rot (Γ.rot (G.base w)), Γ.rot (G.base w), G.base w] →
        Γ.vert d = w := fun {w d} h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, G.vert_base]
    exact hne (by rw [(Fintype.equivFin V).symm.injective ((hv hd).symm.trans (hv hd'))])
  annular_not_leg _ _ _ _ h := by simp at h

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object carried by the top base of the coupon at a vertex: the legs from left to right,
each with the colour of its edge if the edge is directed away from the vertex and its dual
otherwise. -/
def coupColour (up : E → Bool) (col : E → C) (v : V) : C :=
  tensorList ([Γ.rot (Γ.rot (G.base v)), Γ.rot (G.base v), G.base v].map fun d =>
    if (G.isHead d == up (Γ.edge d)) == false then col (Γ.edge d) else (col (Γ.edge d))ᘁ)

/-- The top base of a state coupon carries `coupColour`. -/
theorem baseColour_stateGraph (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
    (c : Fin (G.stateGraph hΓ up).coupons) :
    (G.stateGraph hΓ up).baseColour (fun r => col ((Fintype.equivFin E).symm r)) c true =
      G.coupColour up col ((Fintype.equivFin V).symm c) := by
  simp only [baseColour, coupColour, stateGraph, cond_true, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Bool.not_true, Function.comp_apply, legColour, upward, Equiv.symm_apply_apply,
    beq_false, Bool.not_eq_eq_eq_not, beq_eq_false_iff_ne, ne_eq, ite_not]
  split_ifs <;> first | rfl | exact congrArg (fun e => (col e)ᘁ) (Equiv.symm_apply_apply _ _)

/-- The data of the state graph with ribbons coloured by `col` and directed by `up` and vertex
coupons coloured by `φ`. -/
abbrev stateShape (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) : Shape C :=
  Shape.mk (G.stateGraph hΓ up)
    { ribbon := fun r => col ((Fintype.equivFin E).symm r)
      coupon := fun c => φ ((Fintype.equivFin V).symm c) ≫
        eqToHom (G.baseColour_stateGraph hΓ up col c).symm }
    (fun r s => G.corePoint ((Fintype.equivFin E).symm r) (edgeParam s))
    (fun r s => G.coreFraming ((Fintype.equivFin E).symm r) (edgeParam s))
    (fun c q => G.vertexMap ((Fintype.equivFin V).symm c) (couponSquare q))

variable (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
  (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

/-- A state graph lies in the region of the drawing. -/
theorem shapePoints_stateShape_subset :
    shapePoints (G.stateShape hΓ up col φ) ⊆ G.region := by
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp
  · obtain ⟨r, s, hs, rfl⟩ := hp
    obtain ⟨h0, h1⟩ := edgeParam_mem s
    rcases G.corePoint_cases ((Fintype.equivFin E).symm r) (edgeParam s) with
      ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;>
      refine (?_ : G.corePoint ((Fintype.equivFin E).symm r) (edgeParam s) ∈ G.region) <;>
      rw [he]
    · exact G.vertexMap_mem_region (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
    · exact G.bandMap_mem_region (midLine_mem_bandDom ht)
    · exact G.vertexMap_mem_region (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
  · obtain ⟨c, q, -, rfl⟩ := hp
    exact G.vertexMap_mem_region (couponSquare_mem q)

omit [Fintype V] [Fintype E] in
/-- The end of a middle line is a leg on the square of its vertex at the place of its leg. -/
theorem isLegAt_core (d : D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hpos : 29 / 25 * bend (2 * x - 1) = legPosition Γ G.base d) :
    IsLegAt (fun s => G.corePoint (Γ.edge d) (edgeParam s))
      (fun s => G.coreFraming (Γ.edge d) (edgeParam s))
      (G.vertexMap (Γ.vert d) ∘ couponSquare) (G.isHead d) true x := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := G.core_end (Γ.edge d) (G.isHead d)
  rw [G.endDart_isHead] at h1 h2 h3
  have hq : couponSquare (x, level true) = (legPosition Γ G.base d, 3 / 4, 0) := by
    simp only [couponSquare, hpos]
    norm_num [level, bend]
  obtain ⟨δx, hδx, hbx⟩ := exists_hasDerivAt_bend_affine hx
  obtain ⟨δy, hδy, hby⟩ := exists_hasDerivAt_bend_affine (x := level true) (by simp [level])
  have hk : HasFDerivAt couponSquare
      (((29 / 25 * δx : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 / 4 * δy : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) (x, level true) :=
    ((hbx.const_mul (29 / 25)).comp_hasFDerivAt (f := Prod.fst) (x, level true)
      hasFDerivAt_fst).prodMk
      ((((hby.const_mul (1 / 4)).const_add (1 / 2)).comp_hasFDerivAt (f := Prod.snd) (x, level true)
        hasFDerivAt_snd).prodMk (hasFDerivAt_const _ _))
  have hm := ((G.vertexMap_positive (Γ.vert d)).contDiffOn.contDiffAt
    (isOpen_vertexDom.mem_nhds (couponSquare_mem (x, level true)))).differentiableAt (by simp)
  have hfd := (hm.hasFDerivAt.comp (x, level true) hk).fderiv
  have hdet := (G.vertexMap_positive (Γ.vert d)).det_pos _ (couponSquare_mem (x, level true))
  rw [hq] at hfd hdet
  refine ⟨by simp only [Function.comp_apply, h1, hq], ⟨0, δ / (1 / 4 * δy), by positivity, ?_⟩, ?_⟩
  · rw [h3, hfd, zero_smul, zero_add]
    simp only [ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    simp [outward]
    field_simp
  · simp only [h2, hfd, ContinuousLinearMap.comp_apply]
    rw [det3_map]
    refine mul_pos hdet ?_
    simp only [det3, one_div, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', mul_zero,
      zero_apply, sub_zero, sub_self, add_zero]
    positivity

/-- A state graph is loose data. -/
theorem stateShape_isLoose : (G.stateShape hΓ up col φ).IsLoose where
  closed b := by
    obtain ⟨r, b⟩ := b
    rintro ⟨-, hfree⟩
    set d := G.endDart ((Fintype.equivFin E).symm r) b with hd
    refine hfree (Fintype.equivFin V (Γ.vert d)) true ?_
    simp only [stateShape, stateGraph, cond_true, Equiv.symm_apply_apply]
    refine List.mem_map.2 ⟨d, ?_, by rw [hd, edge_endDart, isHead_endDart]; simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d)
      (G.vert_base _).symm with e | e | e <;> tauto
  strand_contDiff r := contDiff_iff_contDiffAt.2 fun s =>
    (G.contDiffAt_lane _ (u := 0) (by norm_num) (edgeParam_mem s)).1.comp s
      (contDiff_const.add (contDiff_const.mul (contDiff_bend.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contDiffAt
  framing_contDiff r := contDiff_iff_contDiffAt.2 fun s =>
    (G.contDiffAt_lane _ (u := 0) (by norm_num) (edgeParam_mem s)).2.comp s
      (contDiff_const.add (contDiff_const.mul (contDiff_bend.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contDiffAt
  plaque_contDiff c := contDiff_iff_contDiffAt.2 fun q =>
    ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (couponSquare_mem q))).comp q
      ((contDiff_const.mul (contDiff_bend.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const))).prodMk ((contDiff_const.add (contDiff_const.mul (contDiff_bend.comp
          ((contDiff_const.mul contDiff_snd).sub contDiff_const)))).prodMk
            contDiff_const)).contDiffAt
  framing_independent r s hs := by
    obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_edgeParam hs
    change LinearIndependent ℝ ![deriv (G.corePoint _ ∘ edgeParam) s, _]
    rw [((((G.contDiffAt_lane _ (u := 0) (by norm_num) (edgeParam_mem s)).1.differentiableAt
      (by simp)).hasDerivAt).scomp s hd).deriv]
    exact G.independent_lane _ (u := 0) (by norm_num) (edgeParam_mem s) hδ.ne'
  plaque_immersion c q hq := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_hasDerivAt_bend_affine hq.1
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_hasDerivAt_bend_affine hq.2
    have hk : HasFDerivAt couponSquare
        (((29 / 25 * δ₁ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((1 / 4 * δ₂ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
      ((h₁.const_mul _).comp_hasFDerivAt (f := Prod.fst) q hasFDerivAt_fst).prodMk
        ((((h₂.const_mul _).const_add _).comp_hasFDerivAt (f := Prod.snd) q hasFDerivAt_snd).prodMk
          (hasFDerivAt_const _ q))
    change Function.Injective (fderiv ℝ (G.vertexMap _ ∘ couponSquare) q)
    rw [((((G.vertexMap_positive _).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (couponSquare_mem q))).differentiableAt (by simp)).hasFDerivAt.comp q hk).fderiv]
    refine (injective_of_det3_pos _ ((G.vertexMap_positive _).det_pos _
      (couponSquare_mem q))).comp fun a b hab => ?_
    simpa [hδ₁.ne', hδ₂.ne', Prod.ext_iff] using hab
  annular_periodic r h := by simp at h
  strand_injective r r' s hs s' hs' h := by
    obtain ⟨he, hp⟩ := G.corePoint_edgeParam_inj hΓ h
    exact ⟨(Fintype.equivFin E).symm.injective he,
      Or.inl (strictMonoOn_edgeParam.injOn hs hs' hp)⟩
  plaque_injective c c' q hq q' hq' h := by
    obtain ⟨hv, hp⟩ := G.vertexMap_inj (couponSquare_mem q) (couponSquare_mem q') h
    simp only [couponSquare, Prod.mk.injEq, mul_eq_mul_left_iff, add_right_inj] at hp
    exact ⟨(Fintype.equivFin V).symm.injective hv,
      Prod.ext (injOn_bend_affine hq.1 hq'.1 (hp.1.resolve_right (by norm_num)))
        (injOn_bend_affine hq.2 hq'.2 (hp.2.1.resolve_right (by norm_num)))⟩
  strand_plaque r c s hs q hq h := by
    obtain ⟨b, hsb, hq2, hv⟩ := G.exists_level_of_corePoint_eq hs hq h
    refine ⟨b, true, ?_, strictMonoOn_edgeParam.injOn hs ?_ hsb, hq2⟩
    · simp only [stateShape, stateGraph, cond_true]
      refine List.mem_map.2 ⟨G.endDart ((Fintype.equivFin E).symm r) b, ?_,
        by rw [edge_endDart, isHead_endDart]; simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hv.trans (G.vert_base _).symm) with e | e | e <;>
        tauto
    · cases b <;> simp [level]
  legs_attached c top := by
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    set v := (Fintype.equivFin V).symm c with hv
    refine ⟨[1 / 10, 1 / 2, 9 / 10], by simp [List.sortedLT_iff_pairwise]; norm_num,
      by simp; norm_num, ?_⟩
    have key : ∀ (d : D) (x : ℝ), Γ.vert d = v → x ∈ Icc (0 : ℝ) 1 →
        29 / 25 * bend (2 * x - 1) = legPosition Γ G.base d →
        IsLegAt ((G.stateShape hΓ up col φ).strand (Fintype.equivFin E (Γ.edge d)))
          ((G.stateShape hΓ up col φ).framing (Fintype.equivFin E (Γ.edge d)))
          ((G.stateShape hΓ up col φ).plaque c) (G.isHead d) true x := fun d x hd hx hpos => by
      have h := G.isLegAt_core d hx hpos
      rw [hd] at h
      change IsLegAt
        (fun s => G.corePoint ((Fintype.equivFin E).symm (Fintype.equivFin E (Γ.edge d)))
          (edgeParam s))
        (fun s => G.coreFraming ((Fintype.equivFin E).symm (Fintype.equivFin E (Γ.edge d)))
          (edgeParam s))
        (fun q => G.vertexMap v (couponSquare q)) _ _ _
      rw [Equiv.symm_apply_apply]
      exact h
    obtain ⟨hp1, hp0, hp2⟩ := G.legPosition_values hΓ v
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    all_goals
      refine key _ _ (by simp [hv, Γ.vert_rot_apply, G.vert_base]) (by norm_num) ?_
      simp only [← hv, hp0, hp1, hp2]
      norm_num [bend]

end State

end ThickGraph

end LatticeConjectures.Skein
