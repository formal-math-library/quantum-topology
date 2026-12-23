/-
A smooth family of knots near a time at which the knot is a Morse knot is presented by a smooth
family of pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.Family
import Canon.Lemmas.Kontsevich.Invariance.EdgePoint
import Canon.Lemmas.Kontsevich.Invariance.PresentsCount
import Canon.Lemmas.Analysis.SortedCritical
import Canon.Lemmas.Analysis.CriticalFamily
import Canon.Lemmas.Analysis.ArcInverseFamily
import Canon.Lemmas.Analysis.TipChart
import Canon.Lemmas.Analysis.PeriodicArcsMonotone
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Order.FinitePositive

/-!
# Pictures of a family of knots near a Morse time

Let `G u` be a smooth family of knots in `ℝ³` such that `G u₀` is a Morse knot.  For the times
`u` near `u₀` the critical parameters of the height of `G u` are the values of smooth functions
`σ 0 u < σ 1 u < ⋯ < σ c u = σ 0 u + 2π`, and they stay non-degenerate
(`ParametricMorse.exists_critical_family`).  They cut the knot `G u` into arcs on which the height
is strictly monotone; the height has a jointly smooth inverse on each arc
(`ParametricMorse.exists_arcInverse`) and a normal form at each critical point
(`ParametricMorse.exists_tipChart`).

## Main definitions

* `Kontsevich.Invariance.arcFamily`: the family of pictures cut out of a family of knots by
  moving parameters.
* `Kontsevich.Invariance.IsArcData`: the conditions under which this family presents the knots.
* `Kontsevich.Invariance.tipChart`: the chart at a critical point.

## Main results

* `Kontsevich.Invariance.IsArcData.presents`: the picture at a time presents the knot at that
  time.
* `Kontsevich.Invariance.IsArcData.isMorseLikeOn`: the family has the properties of the pictures
  of Morse knots.
* `Kontsevich.Invariance.exists_isArcData_of_critical`: such a family exists near a Morse time,
  and at that time its critical parameters are any given list of the critical parameters.
* `Kontsevich.Invariance.exists_pictureFamily_presentsOn`: a smooth family of knots that is a
  Morse knot at a time is presented by such a family of pictures at the times nearby, where the
  knots are Morse knots with a constant number of critical points.
* `Kontsevich.Invariance.numCritical_eq_of_isMorse_family`: along a smooth family of Morse knots
  over an interval the number of critical points of the height is constant.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section


namespace Kontsevich.Invariance

open scoped Manifold

/-- The height of a smooth family of knots is jointly smooth. -/
theorem IsSmoothFamily.contDiff_height {G : ℝ → Knot3} (hG : IsSmoothFamily G) :
    ContDiff ℝ ∞ (Function.uncurry fun u x => (G u).height 0 x) :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hG

/-- The complex coordinate of a smooth family of knots is jointly smooth. -/
theorem IsSmoothFamily.contDiff_planar {G : ℝ → Knot3} (hG : IsSmoothFamily G) :
    ContDiff ℝ ∞ (Function.uncurry fun u x => integral.planar (G u) 0 x) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hG
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hG
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h0.prodMk h1)

/-- Two parameters of a knot with the same complex coordinate and the same height give the same
point of the circle. -/
theorem exists_int_of_planar_eq_of_height_eq {K : Knot3} {x y : ℝ}
    (hp : integral.planar K 0 x = integral.planar K 0 y)
    (hh : K.height 0 x = K.height 0 y) : ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  have h : K 0 x = K 0 y := by
    ext i
    fin_cases i
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp
    · exact hh
  exact (K.injective h).2

/-- At a critical point of the height the complex coordinate of a knot has nonzero velocity. -/
theorem deriv_planar_ne_zero_of_deriv_height_eq_zero {K : Knot3} {x : ℝ}
    (hx : deriv (K.height 0) x = 0) : deriv (integral.planar K 0) x ≠ 0 := by
  have hd : DifferentiableAt ℝ (K 0) x := (K.contDiff 0).differentiable (by simp) x
  intro h0
  apply K.mfderiv_ne_zero 0 x
  rw [mfderiv_eq_fderiv]
  have hv : deriv (K 0) x = 0 := by
    ext i
    have hpl : HasDerivAt (integral.planar K 0)
        (Complex.equivRealProdCLM.symm (deriv (K 0) x 0, deriv (K 0) x 1)) x := by
      have h0' : HasDerivAt (fun t => K 0 t 0) (deriv (K 0) x 0) x :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivAt x hd.hasDerivAt
      have h1' : HasDerivAt (fun t => K 0 t 1) (deriv (K 0) x 1) x :=
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivAt x hd.hasDerivAt
      exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
        (h0'.prodMk h1')
    rw [hpl.deriv] at h0
    have h2 := K.deriv_height 0 x
    rw [hx] at h2
    fin_cases i
    · exact congrArg Complex.re h0
    · exact congrArg Complex.im h0
    · exact h2.symm
  refine ContinuousLinearMap.ext_ring ?_
  exact hv


/-- The family of pictures of the family `G` of knots cut at the moving parameters `σ`, with
directions `up`, where `ξ e u` inverts the height of `G u` on the arc number `e`. -/
def arcFamily (G : ℝ → Knot3) {c : ℕ} (σ : Fin (c + 1) → ℝ → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) : PictureFamily where
  c := c
  up := up
  lo e u := if up e = true then (G u).height 0 (σ e.castSucc u) else (G u).height 0 (σ e.succ u)
  hi e u := if up e = true then (G u).height 0 (σ e.succ u) else (G u).height 0 (σ e.castSucc u)
  pos e u t := integral.planar (G u) 0 (ξ e u t)

/-- The conditions under which `arcFamily G σ up ξ` is the family of pictures of the knots `G u`
at the times `u` of `Λ`: the parameters `σ j u` are the critical parameters of the height of
`G u` in increasing order over one period, the critical points are non-degenerate, `up` tells the
arcs on which the height increases, and `ξ e u` is the inverse of the height on the arc number
`e`, jointly smooth. -/
structure IsArcData (G : ℝ → Knot3) {c : ℕ} (σ : Fin (c + 1) → ℝ → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) (Λ : Set ℝ) : Prop where
  /-- The family of knots is jointly smooth. -/
  smooth : IsSmoothFamily G
  /-- The parameters move smoothly. -/
  contDiff_σ : ∀ j, ContDiff ℝ ∞ (σ j)
  /-- The parameters are in increasing order. -/
  strictMono : ∀ u ∈ Λ, StrictMono fun j => σ j u
  /-- The last parameter is the first one a period later. -/
  last : ∀ u ∈ Λ, σ (Fin.last c) u = σ 0 u + 2 * Real.pi
  /-- The parameters are the critical parameters of the height. -/
  crit : ∀ u ∈ Λ, ∀ x, deriv ((G u).height 0) x = 0 ↔
    ∃ (e : Fin c) (k : ℤ), x = σ e.castSucc u + k * (2 * Real.pi)
  /-- The critical points of the height are non-degenerate. -/
  nondeg : ∀ u ∈ Λ, ∀ x, deriv ((G u).height 0) x = 0 → deriv (deriv ((G u).height 0)) x ≠ 0
  /-- The directions of the arcs. -/
  up_iff : ∀ u ∈ Λ, ∀ e, up e = true ↔
    (G u).height 0 (σ e.castSucc u) < (G u).height 0 (σ e.succ u)
  /-- The inverse of the height on an arc. -/
  inv_left : ∀ e, ∀ u ∈ Λ, ∀ x ∈ Ioo (σ e.castSucc u) (σ e.succ u),
    ξ e u ((G u).height 0 x) = x
  /-- The inverse of the height on an arc is defined between the heights of the ends. -/
  inv_mem : ∀ e, ∀ u ∈ Λ, ∀ t,
    min ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) < t →
    t < max ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) →
      ξ e u t ∈ Ioo (σ e.castSucc u) (σ e.succ u) ∧ (G u).height 0 (ξ e u t) = t
  /-- The inverse of the height on an arc is jointly smooth. -/
  contDiffOn_ξ : ∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ξ e p.1 p.2)
    {p | p.1 ∈ Λ ∧
      min ((G p.1).height 0 (σ e.castSucc p.1)) ((G p.1).height 0 (σ e.succ p.1)) < p.2 ∧
      p.2 < max ((G p.1).height 0 (σ e.castSucc p.1)) ((G p.1).height 0 (σ e.succ p.1))}

namespace IsArcData

variable {G : ℝ → Knot3} {c : ℕ} {σ : Fin (c + 1) → ℝ → ℝ} {up : Fin c → Bool}
  {ξ : Fin c → ℝ → ℝ → ℝ} {Λ : Set ℝ}

/-- The height of a knot is of class `C²`. -/
theorem contDiff_two (G : ℝ → Knot3) (u : ℝ) : ContDiff ℝ 2 ((G u).height 0) :=
  ((G u).contDiff_height 0).of_le (by norm_cast)

/-- The lower end of the interval of heights of an arc is the smaller height of its ends. -/
theorem lo_eq (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    (arcFamily G σ up ξ).lo e u =
      min ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) := by
  by_cases he : up e = true
  · have h1 := (hD.up_iff u hu e).1 he
    simp only [arcFamily, he, if_true]
    exact (min_eq_left h1.le).symm
  · have h1 : ¬ (G u).height 0 (σ e.castSucc u) < (G u).height 0 (σ e.succ u) :=
      fun h => he ((hD.up_iff u hu e).2 h)
    simp only [arcFamily, he]
    exact (min_eq_right (not_lt.1 h1)).symm

/-- The upper end of the interval of heights of an arc is the larger height of its ends. -/
theorem hi_eq (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    (arcFamily G σ up ξ).hi e u =
      max ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) := by
  by_cases he : up e = true
  · have h1 := (hD.up_iff u hu e).1 he
    simp only [arcFamily, he, if_true]
    exact (max_eq_right h1.le).symm
  · have h1 : ¬ (G u).height 0 (σ e.castSucc u) < (G u).height 0 (σ e.succ u) :=
      fun h => he ((hD.up_iff u hu e).2 h)
    simp only [arcFamily, he]
    exact (max_eq_left (not_lt.1 h1)).symm

/-- The heights of the two ends of an arc are different. -/
theorem ne_ends (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    (G u).height 0 (σ e.castSucc u) ≠ (G u).height 0 (σ e.succ u) :=
  PeriodicArcs.ne_ends (s := fun j => σ j u) (contDiff_two G u) (hD.strictMono u hu)
    (hD.last u hu) (hD.crit u hu) e

/-- Each arc has heights. -/
theorem lo_lt_hi (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    (arcFamily G σ up ξ).lo e u < (arcFamily G σ up ξ).hi e u := by
  rw [hD.lo_eq hu, hD.hi_eq hu]
  exact min_lt_max.2 (hD.ne_ends hu e)

/-- The picture at a time presents the knot at that time with the critical parameters
`σ j u`. -/
theorem presentsBy (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) :
    ((arcFamily G σ up ξ).pic u).PresentsBy (G u) fun j => σ j u := by
  refine ⟨hD.strictMono u hu, hD.last u hu, hD.crit u hu, hD.up_iff u hu, hD.lo_eq hu,
    hD.hi_eq hu, fun e x hx => ?_⟩
  change integral.planar (G u) 0 (ξ e u ((G u).height 0 x)) = integral.planar (G u) 0 x
  rw [hD.inv_left e u hu x hx]

/-- The picture at a time presents the knot at that time. -/
theorem presents (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) :
    ((arcFamily G σ up ξ).pic u).Presents (G u) :=
  Picture.presents_iff.2 ⟨_, hD.presentsBy hu⟩

/-- At a height of an edge, the position of the edge is the complex coordinate of a point of
its arc at that height. -/
theorem exists_mem_Ioo_of_alive (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c}
    {t : ℝ} (ht : ((arcFamily G σ up ξ).pic u).Alive e t) :
    ∃ x ∈ Ioo (σ e.castSucc u) (σ e.succ u), (G u).height 0 x = t ∧
      (arcFamily G σ up ξ).pos e u t = integral.planar (G u) 0 x := by
  have h1 : (arcFamily G σ up ξ).lo e u < t := ht.1
  have h2 : t < (arcFamily G σ up ξ).hi e u := ht.2
  rw [hD.lo_eq hu] at h1
  rw [hD.hi_eq hu] at h2
  obtain ⟨h3, h4⟩ := hD.inv_mem e u hu t h1 h2
  exact ⟨ξ e u t, h3, h4, rfl⟩

/-- Different edges are at different positions on a common height. -/
theorem pos_ne (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e f : Fin c} {t : ℝ}
    (hef : e ≠ f) (he : ((arcFamily G σ up ξ).pic u).Alive e t)
    (hf : ((arcFamily G σ up ξ).pic u).Alive f t) :
    (arcFamily G σ up ξ).pos e u t ≠ (arcFamily G σ up ξ).pos f u t := by
  obtain ⟨x, hx, hxt, hxp⟩ := hD.exists_mem_Ioo_of_alive hu he
  obtain ⟨y, hy, hyt, hyp⟩ := hD.exists_mem_Ioo_of_alive hu hf
  rw [hxp, hyp]
  intro h
  exact PeriodicArcs.not_exists_int_of_mem_Ioo (s := fun j => σ j u) (hD.strictMono u hu)
    (hD.last u hu) hef hx hy (exists_int_of_planar_eq_of_height_eq h (hxt.trans hyt.symm))

end IsArcData


namespace IsArcData

variable {G : ℝ → Knot3} {c : ℕ} {σ : Fin (c + 1) → ℝ → ℝ} {up : Fin c → Bool}
  {ξ : Fin c → ℝ → ℝ → ℝ} {Λ : Set ℝ}

/-- The height increases along the arcs with `up e = true`. -/
theorem strictMonoOn (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c}
    (he : up e = true) :
    StrictMonoOn ((G u).height 0) (Icc (σ e.castSucc u) (σ e.succ u)) :=
  PeriodicArcs.strictMonoOn_of_lt (s := fun j => σ j u) (contDiff_two G u) (hD.strictMono u hu)
    (hD.last u hu) (hD.crit u hu) ((hD.up_iff u hu e).1 he)

/-- The height decreases along the arcs with `up e = false`. -/
theorem strictAntiOn (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c}
    (he : ¬ up e = true) :
    StrictAntiOn ((G u).height 0) (Icc (σ e.castSucc u) (σ e.succ u)) :=
  PeriodicArcs.strictAntiOn_of_not_lt (s := fun j => σ j u) (contDiff_two G u)
    (hD.strictMono u hu) (hD.last u hu) (hD.crit u hu) fun h => he ((hD.up_iff u hu e).2 h)

/-- The start of an arc comes before its end. -/
theorem castSucc_lt_succ (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    σ e.castSucc u < σ e.succ u :=
  PeriodicArcs.castSucc_lt_succ (s := fun j => σ j u) (hD.strictMono u hu) e

/-- The end of an arc is the start of the next one, up to the period. -/
theorem exists_rotate_eq (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    ∃ k : ℤ, σ e.succ u = σ (finRotate c e).castSucc u + k * (2 * Real.pi) :=
  PeriodicArcs.exists_rotate_eq (s := fun j => σ j u) (hD.last u hu) e

/-- The end of an arc is a critical parameter of the height. -/
theorem deriv_height_succ (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    deriv ((G u).height 0) (σ e.succ u) = 0 := by
  obtain ⟨k, hk⟩ := hD.exists_rotate_eq hu e
  exact (hD.crit u hu _).2 ⟨finRotate c e, k, hk⟩

/-- The height at the end of an arc is the height at the start of the next one. -/
theorem height_rotate (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    (G u).height 0 (σ (finRotate c e).castSucc u) = (G u).height 0 (σ e.succ u) := by
  obtain ⟨k, hk⟩ := hD.exists_rotate_eq hu e
  rw [hk, ((G u).periodic_height 0).int_mul k]

/-- Directions alternate. -/
theorem up_rotate (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) :
    up (finRotate c e) = !up e := by
  have h1 := PeriodicArcs.lt_iff_not_lt_rotate (s := fun j => σ j u) (contDiff_two G u)
    ((G u).periodic_height 0) (hD.strictMono u hu) (hD.last u hu) (hD.crit u hu)
    (hD.nondeg u hu) e
  have h2 := hD.up_iff u hu e
  have h3 := hD.up_iff u hu (finRotate c e)
  have h4 : up e = true ↔ ¬ up (finRotate c e) = true := by
    rw [h2, h3]
    exact h1
  by_cases hue : up e = true
  · rw [hue, Bool.eq_false_iff.2 (h4.1 hue)]
    rfl
  · have h5 : up (finRotate c e) = true := by
      by_contra h
      exact hue (h4.2 h)
    rw [Bool.eq_false_iff.2 hue, h5]
    rfl

/-- The heights of the points inside an arc are heights of its edge. -/
theorem alive_of_mem_Ioo (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c} {x : ℝ}
    (hx : x ∈ Ioo (σ e.castSucc u) (σ e.succ u)) :
    (arcFamily G σ up ξ).lo e u < (G u).height 0 x ∧
      (G u).height 0 x < (arcFamily G σ up ξ).hi e u := by
  have hlt := hD.castSucc_lt_succ hu e
  have ha : σ e.castSucc u ∈ Icc (σ e.castSucc u) (σ e.succ u) := left_mem_Icc.2 hlt.le
  have hb : σ e.succ u ∈ Icc (σ e.castSucc u) (σ e.succ u) := right_mem_Icc.2 hlt.le
  have hx' : x ∈ Icc (σ e.castSucc u) (σ e.succ u) := Ioo_subset_Icc_self hx
  by_cases he : up e = true
  · have hm := hD.strictMonoOn hu he
    simp only [arcFamily, he, if_true]
    exact ⟨hm ha hx' hx.1, hm hx' hb hx.2⟩
  · have hm := hD.strictAntiOn hu he
    simp only [arcFamily, he]
    exact ⟨hm hx' hb hx.2, hm ha hx' hx.1⟩

/-- The two edges at a maximum have the same upper end. -/
theorem hi_rotate (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c}
    (he : up e = true) :
    (arcFamily G σ up ξ).hi (finRotate c e) u = (arcFamily G σ up ξ).hi e u := by
  have h1 : ¬ up (finRotate c e) = true := by
    rw [hD.up_rotate hu e, he]
    simp
  simp only [arcFamily, he, h1, if_true]
  exact hD.height_rotate hu e

/-- The two edges at a minimum have the same lower end. -/
theorem lo_rotate (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e : Fin c}
    (he : up e = false) :
    (arcFamily G σ up ξ).lo (finRotate c e) u = (arcFamily G σ up ξ).lo e u := by
  have h1 : up (finRotate c e) = true := by
    rw [hD.up_rotate hu e, he]
    rfl
  have h2 : ¬ up e = true := by
    rw [he]
    simp
  simp only [arcFamily, h1, h2, if_true]
  exact hD.height_rotate hu e

/-- The lower ends move smoothly. -/
theorem contDiff_lo (hD : IsArcData G σ up ξ Λ) (e : Fin c) :
    ContDiff ℝ ∞ ((arcFamily G σ up ξ).lo e) := by
  have h1 : ∀ j, ContDiff ℝ ∞ fun u => (G u).height 0 (σ j u) := fun j =>
    hD.smooth.contDiff_height.comp (contDiff_id.prodMk (hD.contDiff_σ j))
  by_cases he : up e = true
  · simpa only [arcFamily, he, if_true] using h1 e.castSucc
  · simpa only [arcFamily, Bool.eq_false_iff.2 he, Bool.false_eq_true, if_false] using h1 e.succ

/-- The upper ends move smoothly. -/
theorem contDiff_hi (hD : IsArcData G σ up ξ Λ) (e : Fin c) :
    ContDiff ℝ ∞ ((arcFamily G σ up ξ).hi e) := by
  have h1 : ∀ j, ContDiff ℝ ∞ fun u => (G u).height 0 (σ j u) := fun j =>
    hD.smooth.contDiff_height.comp (contDiff_id.prodMk (hD.contDiff_σ j))
  by_cases he : up e = true
  · simpa only [arcFamily, he, if_true] using h1 e.succ
  · simpa only [arcFamily, Bool.eq_false_iff.2 he, Bool.false_eq_true, if_false] using
      h1 e.castSucc

/-- Positions are jointly smooth inside the intervals of heights. -/
theorem contDiffOn_pos (hD : IsArcData G σ up ξ Λ) (e : Fin c) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (arcFamily G σ up ξ).pos e p.1 p.2)
      {p | p.1 ∈ Λ ∧ (arcFamily G σ up ξ).lo e p.1 < p.2 ∧
        p.2 < (arcFamily G σ up ξ).hi e p.1} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ξ e p.1 p.2)
      {p | p.1 ∈ Λ ∧ (arcFamily G σ up ξ).lo e p.1 < p.2 ∧
        p.2 < (arcFamily G σ up ξ).hi e p.1} := by
    refine (hD.contDiffOn_ξ e).mono fun p hp => ⟨hp.1, ?_, ?_⟩
    · rw [← hD.lo_eq hp.1]
      exact hp.2.1
    · rw [← hD.hi_eq hp.1]
      exact hp.2.2
  exact hD.smooth.contDiff_planar.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk h1)

/-- The level of a critical point is the height of the knot at the end of its first arc. -/
theorem tipLevel_eq (u : ℝ) (e : Fin c) :
    ((arcFamily G σ up ξ).pic u).tipLevel e = (G u).height 0 (σ e.succ u) := by
  by_cases he : up e = true
  · simp only [Picture.tipLevel, PictureFamily.pic, arcFamily, he, if_true]
  · simp only [Picture.tipLevel, PictureFamily.pic, arcFamily, he]
    rfl

/-- The height at the distance `v ^ 2` from a critical point, on the side of its two edges. -/
theorem tipHeight_eq (u : ℝ) (e : Fin c) (v : ℝ) :
    ((arcFamily G σ up ξ).pic u).tipHeight e v =
      (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2 := by
  by_cases he : up e = true
  · simp only [Picture.tipHeight, PictureFamily.pic, arcFamily, he, if_true]
    ring
  · simp only [Picture.tipHeight, PictureFamily.pic, arcFamily, he]
    simp

end IsArcData

/-- The complex coordinate of a knot is a smooth function of the parameter. -/
theorem contDiff_planar_knot (K : Knot3) : ContDiff ℝ ∞ (integral.planar K 0) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (K.contDiff 0)).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (K.contDiff 0)))

/-- The chart of a family of knots at a moving critical parameter `τ u`: the complex coordinate
of the point of parameter `τ u + v * w u v`. -/
def tipChart (G : ℝ → Knot3) (τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (u v : ℝ) : ℂ :=
  integral.planar (G u) 0 (τ u + v * w u v)

/-- The chart at a critical point is jointly smooth. -/
theorem contDiff_tipChart {G : ℝ → Knot3} (hG : IsSmoothFamily G) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => tipChart G τ w p.1 p.2 :=
  hG.contDiff_planar.comp
    (contDiff_fst.prodMk ((hτ.comp contDiff_fst).add (contDiff_snd.mul hw)))

/-- The chart at a critical point starts at the critical point. -/
theorem tipChart_zero (G : ℝ → Knot3) (τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (u : ℝ) :
    tipChart G τ w u 0 = integral.planar (G u) 0 (τ u) := by
  simp [tipChart]

/-- The chart at a critical point has nonzero velocity there. -/
theorem deriv_tipChart_ne_zero {G : ℝ → Knot3} {τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {u : ℝ}
    (hcrit : deriv ((G u).height 0) (τ u) = 0) (hw0 : w u 0 ≠ 0)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) : deriv (tipChart G τ w u) 0 ≠ 0 := by
  have hwd : DifferentiableAt ℝ (fun v => w u v) 0 :=
    (hw.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
  have hin : HasDerivAt (fun v => τ u + v * w u v) (w u 0) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul hwd.hasDerivAt).const_add (τ u)
    simpa using h1
  have hpl : DifferentiableAt ℝ (integral.planar (G u) 0) (τ u + 0 * w u 0) :=
    (contDiff_planar_knot (G u)).differentiable (by simp) _
  have hout : HasDerivAt (integral.planar (G u) 0) (deriv (integral.planar (G u) 0) (τ u))
      (τ u + 0 * w u 0) := by
    have h2 := hpl.hasDerivAt
    simpa using h2
  have hcomp : HasDerivAt (tipChart G τ w u) (w u 0 • deriv (integral.planar (G u) 0) (τ u)) 0 :=
    hout.scomp 0 hin
  rw [hcomp.deriv]
  exact smul_ne_zero hw0 (deriv_planar_ne_zero_of_deriv_height_eq_zero hcrit)

namespace IsArcData

variable {G : ℝ → Knot3} {c : ℕ} {σ : Fin (c + 1) → ℝ → ℝ} {up : Fin c → Bool}
  {ξ : Fin c → ℝ → ℝ → ℝ} {Λ : Set ℝ} {w : Fin c → ℝ → ℝ → ℝ} {δ ρ : ℝ}

/-- The points of the chart before the critical point lie in the arc that ends there. -/
theorem mem_Ioo_left
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2)
    {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) δ) :
    σ e.succ u + -v * w e u (-v) ∈ Ioo (σ e.castSucc u) (σ e.succ u) := by
  obtain ⟨h1, h2, -⟩ := htip e u hu (-v) ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩
  have h3 : -v * w e u (-v) < 0 := mul_neg_of_neg_of_pos (by linarith [hv.1]) h1
  have h4 := (abs_lt.1 h2).1
  have h5 := hρ u hu e
  exact ⟨by linarith, by linarith⟩

/-- The points of the chart after the critical point lie in the next arc, up to the period. -/
theorem mem_Ioo_right
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2)
    {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) δ) :
    σ (finRotate c e).castSucc u + v * w e u v ∈
      Ioo (σ (finRotate c e).castSucc u) (σ (finRotate c e).succ u) := by
  obtain ⟨h1, h2, -⟩ := htip e u hu v ⟨by linarith [hv.1, hv.2], hv.2⟩
  have h3 : 0 < v * w e u v := mul_pos hv.1 h1
  have h4 := (abs_lt.1 h2).2
  have h5 := hρ u hu (finRotate c e)
  exact ⟨by linarith, by linarith⟩

/-- The edge before a critical point follows the chart backwards. -/
theorem pos_tipHeight_left (hD : IsArcData G σ up ξ Λ)
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2)
    {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) δ) :
    (arcFamily G σ up ξ).pos e u (((arcFamily G σ up ξ).pic u).tipHeight e v) =
      tipChart G (σ e.succ) (w e) u (-v) := by
  have hx := mem_Ioo_left hρ htip hu e hv
  have hh := (htip e u hu (-v) ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩).2.2
  rw [neg_sq] at hh
  rw [tipHeight_eq, ← hh]
  exact congrArg (integral.planar (G u) 0) (hD.inv_left e u hu _ hx)

/-- The edge after a critical point follows the chart forwards. -/
theorem pos_tipHeight_right (hD : IsArcData G σ up ξ Λ)
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2)
    {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) δ) :
    (arcFamily G σ up ξ).pos (finRotate c e) u
        (((arcFamily G σ up ξ).pic u).tipHeight e v) =
      tipChart G (σ e.succ) (w e) u v := by
  have hx := mem_Ioo_right hρ htip hu e hv
  have hh := (htip e u hu v ⟨by linarith [hv.1, hv.2], hv.2⟩).2.2
  obtain ⟨k, hk⟩ := hD.exists_rotate_eq hu e
  have hxx : σ e.succ u + v * w e u v =
      σ (finRotate c e).castSucc u + v * w e u v + k * (2 * Real.pi) := by
    rw [hk]
    ring
  have h1 : (G u).height 0 (σ (finRotate c e).castSucc u + v * w e u v) =
      (G u).height 0 (σ e.succ u + v * w e u v) := by
    rw [hxx, ((G u).periodic_height 0).int_mul k]
  have hper : Function.Periodic (integral.planar (G u) 0) (2 * Real.pi) := fun x => by
    change (⟨G u 0 (x + 2 * Real.pi) 0, G u 0 (x + 2 * Real.pi) 1⟩ : ℂ) = ⟨G u 0 x 0, G u 0 x 1⟩
    rw [(G u).periodic 0 x]
  have h2 : integral.planar (G u) 0 (σ (finRotate c e).castSucc u + v * w e u v) =
      integral.planar (G u) 0 (σ e.succ u + v * w e u v) := by
    rw [hxx, hper.int_mul k]
  rw [tipHeight_eq, ← hh, ← h1]
  exact (congrArg (integral.planar (G u) 0) (hD.inv_left _ u hu _ hx)).trans h2

/-- The square of the size of the charts is less than the length of the interval of heights of
an edge. -/
theorem sq_lt_hi_sub_lo (hD : IsArcData G σ up ξ Λ)
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2)
    {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) δ) :
    v ^ 2 < (arcFamily G σ up ξ).hi e u - (arcFamily G σ up ξ).lo e u := by
  have hx := mem_Ioo_left hρ htip hu e hv
  have hh := (htip e u hu (-v) ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩).2.2
  rw [neg_sq] at hh
  obtain ⟨h1, h2⟩ := hD.alive_of_mem_Ioo hu hx
  rw [hh] at h1 h2
  by_cases he : up e = true
  · have h3 : (arcFamily G σ up ξ).hi e u = (G u).height 0 (σ e.succ u) := by
      simp only [arcFamily, he, if_true]
    rw [if_pos he] at h1
    rw [h3]
    linarith
  · have h3 : (arcFamily G σ up ξ).lo e u = (G u).height 0 (σ e.succ u) := by
      simp only [arcFamily, Bool.eq_false_iff.2 he, Bool.false_eq_true, if_false]
    rw [if_neg he] at h2
    rw [h3]
    linarith

/-- A critical point is on no edge at its level. -/
theorem pos_tipLevel_ne (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e g : Fin c)
    (hg : ((arcFamily G σ up ξ).pic u).Alive g (((arcFamily G σ up ξ).pic u).tipLevel e)) :
    (arcFamily G σ up ξ).pos g u (((arcFamily G σ up ξ).pic u).tipLevel e) ≠
      tipChart G (σ e.succ) (w e) u 0 := by
  rw [tipLevel_eq] at hg ⊢
  obtain ⟨x, hx, hxt, hxp⟩ := hD.exists_mem_Ioo_of_alive hu hg
  rw [hxp, tipChart_zero]
  intro h
  exact PeriodicArcs.not_exists_int_of_mem_Ioo_succ (s := fun j => σ j u)
    (hD.strictMono u hu) (hD.last u hu) g e hx (exists_int_of_planar_eq_of_height_eq h hxt)

/-- Different critical points on one level are at different positions. -/
theorem tipChart_zero_ne (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) {e e' : Fin c}
    (hee : e ≠ e')
    (hlev : ((arcFamily G σ up ξ).pic u).tipLevel e =
      ((arcFamily G σ up ξ).pic u).tipLevel e') :
    tipChart G (σ e.succ) (w e) u 0 ≠ tipChart G (σ e'.succ) (w e') u 0 := by
  rw [tipLevel_eq, tipLevel_eq] at hlev
  rw [tipChart_zero, tipChart_zero]
  intro h
  exact PeriodicArcs.not_exists_int_succ (s := fun j => σ j u) (hD.strictMono u hu)
    (hD.last u hu) hee (exists_int_of_planar_eq_of_height_eq h hlev)

/-- The family of pictures cut out of a family of knots has the properties of the pictures of
Morse knots, with the charts `tipChart` at the critical points. -/
theorem isMorseLikeOn (hD : IsArcData G σ up ξ Λ) {u₀ : ℝ} (hu₀ : u₀ ∈ Λ) (hδ : 0 < δ)
    (hw : ∀ e, ContDiff ℝ ∞ (Function.uncurry (w e)))
    (hρ : ∀ u ∈ Λ, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u)
    (htip : ∀ e, ∀ u ∈ Λ, ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2) :
    (arcFamily G σ up ξ).IsMorseLikeOn Λ := by
  refine ⟨fun u hu e => hD.lo_lt_hi hu e, fun e => hD.up_rotate hu₀ e,
    fun u hu e he => hD.hi_rotate hu he, fun u hu e he => hD.lo_rotate hu he,
    fun e => (hD.contDiff_lo e).contDiffOn, fun e => (hD.contDiff_hi e).contDiffOn,
    fun e => hD.contDiffOn_pos e, fun u hu e f t hef he hf => hD.pos_ne hu hef he hf, ?_⟩
  have hδ2 : ∀ v ∈ Ioo (0 : ℝ) (δ / 2), v ∈ Ioo (0 : ℝ) δ := fun v hv =>
    ⟨hv.1, by linarith [hv.2]⟩
  refine ⟨fun e => tipChart G (σ e.succ) (w e), δ / 2, half_pos hδ, fun e =>
    ⟨(contDiff_tipChart hD.smooth (hD.contDiff_σ e.succ) (hw e)).contDiffOn, fun u hu =>
      ⟨?_, ?_, fun v hv => ⟨?_, ?_⟩⟩⟩, ?_, ?_⟩
  · exact deriv_tipChart_ne_zero (hD.deriv_height_succ hu e)
      (htip e u hu 0 ⟨by linarith, hδ⟩).1.ne' (hw e)
  · exact hD.sq_lt_hi_sub_lo hρ htip hu e ⟨half_pos hδ, by linarith⟩
  · exact hD.pos_tipHeight_left hρ htip hu e (hδ2 v hv)
  · exact hD.pos_tipHeight_right hρ htip hu e (hδ2 v hv)
  · exact fun u hu e g _ _ hg => hD.pos_tipLevel_ne hu e g hg
  · exact fun u hu e e' hee hlev => hD.tipChart_zero_ne hu hee hlev

end IsArcData

/-- A continuous function without zeros on an interval is positive at one of its points exactly
if it is positive at another one. -/
theorem pos_iff_pos_of_forall_ne {d : ℝ → ℝ} (hd : Continuous d) {a b : ℝ}
    (hne : ∀ u ∈ Ioo a b, d u ≠ 0) {u₀ u : ℝ} (hu₀ : u₀ ∈ Ioo a b) (hu : u ∈ Ioo a b) :
    0 < d u₀ ↔ 0 < d u := by
  have key : ∀ {x y : ℝ}, x ∈ Ioo a b → y ∈ Ioo a b → 0 < d x → 0 < d y := by
    intro x y hx hy hpos
    have h1 := NondegenerateCritical.neg_of_forall_ne_zero (g := fun u => -d u) hd.neg
      (fun s hs => neg_ne_zero.2 (hne s hs)) hx (neg_lt_zero.2 hpos) y hy
    exact neg_lt_zero.1 h1
  exact ⟨key hu₀ hu, key hu hu₀⟩

namespace IsArcData

variable {G : ℝ → Knot3} {c : ℕ} {σ : Fin (c + 1) → ℝ → ℝ} {up : Fin c → Bool}
  {ξ : Fin c → ℝ → ℝ → ℝ} {Λ : Set ℝ}

/-- The sign in the normal form of the height at the end of an arc is negative exactly if the
height increases along the arc. -/
theorem kappa_eq (hD : IsArcData G σ up ξ Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin c) {κ y v : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (hv : v ≠ 0)
    (hy : σ e.succ u + y ∈ Ioo (σ e.castSucc u) (σ e.succ u))
    (hh : (G u).height 0 (σ e.succ u + y) = (G u).height 0 (σ e.succ u) + κ * v ^ 2) :
    κ = if up e = true then -1 else 1 := by
  have hv2 : 0 < v ^ 2 := by positivity
  have hlt := hD.castSucc_lt_succ hu e
  have hb : σ e.succ u ∈ Icc (σ e.castSucc u) (σ e.succ u) := right_mem_Icc.2 hlt.le
  have hx' : σ e.succ u + y ∈ Icc (σ e.castSucc u) (σ e.succ u) := Ioo_subset_Icc_self hy
  by_cases he : up e = true
  · have h1 := hD.strictMonoOn hu he hx' hb hy.2
    rw [hh] at h1
    rw [if_pos he]
    rcases hκ with rfl | rfl
    · linarith
    · rfl
  · have h1 := hD.strictAntiOn hu he hx' hb hy.2
    rw [hh] at h1
    rw [if_neg he]
    rcases hκ with rfl | rfl
    · rfl
    · linarith

end IsArcData

/-- **The arcs of a family of knots near a Morse time, with given critical parameters.**  Let a
smooth family of knots be a Morse knot at the time `u₀`, and let `s` list the critical
parameters of its height at that time in increasing order over one period.  Then near `u₀` the
critical parameters continue as smooth functions `σ j` of the time with `σ j u₀ = s j`, and with
suitable directions `up` and inverses `ξ` of the height on the arcs the family
`arcFamily G σ up ξ` of pictures has the properties of the pictures of Morse knots. -/
theorem exists_isArcData_of_critical {G : ℝ → Knot3} (hG : IsSmoothFamily G) {u₀ : ℝ}
    (h : (G u₀).IsMorse) {c : ℕ} {s : Fin (c + 1) → ℝ} (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv ((G u₀).height 0) x = 0 ↔
      ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi)) :
    ∃ (σ : Fin (c + 1) → ℝ → ℝ) (up : Fin c → Bool) (ξ : Fin c → ℝ → ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ j, σ j u₀ = s j) ∧ IsArcData G σ up ξ (Ioo (u₀ - ε) (u₀ + ε)) ∧
      (arcFamily G σ up ξ).IsMorseLikeOn (Ioo (u₀ - ε) (u₀ + ε)) := by
  have hH := hG.contDiff_height
  have hper : ∀ u, Function.Periodic ((G u).height 0) (2 * Real.pi) := fun u =>
    (G u).periodic_height 0
  obtain ⟨σ, ε₁, hε₁, hσ, hσ0, hfam⟩ := ParametricMorse.exists_critical_family
    (H := fun u x => (G u).height 0 x) hH hper (h 0) hs hlast hcrit
  have hu₁ : u₀ ∈ Ioo (u₀ - ε₁) (u₀ + ε₁) := ⟨by linarith, by linarith⟩
  -- a lower bound for the lengths of the arcs
  obtain ⟨ρ, hρ, hρle⟩ := Finite.exists_pos_forall_le
    (f := fun e : Fin c => (s e.succ - s e.castSucc) / 2)
    (fun e => half_pos (sub_pos.2 (hs Fin.castSucc_lt_succ)))
  have hρev : ∀ᶠ u in 𝓝 u₀, ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u := by
    rw [Filter.eventually_all]
    intro e
    have hc : ContinuousAt (fun u => σ e.succ u - σ e.castSucc u) u₀ :=
      ((hσ _).continuous.sub (hσ _).continuous).continuousAt
    refine hc.tendsto.eventually_const_lt ?_
    have h1 := hρle e
    have h2 : 0 < s e.succ - s e.castSucc := sub_pos.2 (hs Fin.castSucc_lt_succ)
    rw [hσ0, hσ0]
    linarith
  -- the charts at the critical points
  have htipex : ∀ e : Fin c, ∃ (κ : ℝ) (w : ℝ → ℝ → ℝ) (ε δ : ℝ), (κ = 1 ∨ κ = -1) ∧ 0 < ε ∧
      0 < δ ∧ ContDiff ℝ ∞ (Function.uncurry w) ∧
      ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ v ∈ Ioo (-δ) δ, 0 < w u v ∧ |v * w u v| < ρ ∧
        (G u).height 0 (σ e.succ u + v * w u v) = (G u).height 0 (σ e.succ u) + κ * v ^ 2 := by
    intro e
    refine ParametricMorse.exists_tipChart (H := fun u x => (G u).height 0 x) hH (hσ e.succ)
      ?_ ?_ hρ
    · filter_upwards [Ioo_mem_nhds hu₁.1 hu₁.2] with u hu
      obtain ⟨-, hl, hcr, -⟩ := hfam u hu
      obtain ⟨k, hk⟩ := PeriodicArcs.exists_rotate_eq (s := fun j => σ j u) hl e
      exact (hcr _).2 ⟨finRotate c e, k, hk⟩
    · obtain ⟨-, hl, hcr, hnd⟩ := hfam u₀ hu₁
      obtain ⟨k, hk⟩ := PeriodicArcs.exists_rotate_eq (s := fun j => σ j u₀) hl e
      exact hnd _ ((hcr _).2 ⟨finRotate c e, k, hk⟩)
  choose κ w εt δt hκ hεt hδt hw htip using htipex
  obtain ⟨ε₂, hε₂, hε₂le⟩ := Finite.exists_pos_forall_le hεt
  obtain ⟨δ, hδ, hδle⟩ := Finite.exists_pos_forall_le hδt
  obtain ⟨ε₃, hε₃, hε₃ball⟩ := Metric.eventually_nhds_iff.1 hρev
  -- the interval of times
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hΛ1 : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), u ∈ Ioo (u₀ - ε₁) (u₀ + ε₁) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hΛ2 : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ e, u ∈ Ioo (u₀ - εt e) (u₀ + εt e) :=
    fun u hu e => ⟨by linarith [hu.1, hε₂le e], by linarith [hu.2, hε₂le e]⟩
  have hΛ3 : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), dist u u₀ < ε₃ := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu₀ : u₀ ∈ Ioo (u₀ - ε) (u₀ + ε) := ⟨by linarith, by linarith⟩
  -- the directions of the arcs
  have hne : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ e : Fin c,
      (G u).height 0 (σ e.castSucc u) ≠ (G u).height 0 (σ e.succ u) := by
    intro u hu e
    obtain ⟨hsm, hl, hcr, -⟩ := hfam u (hΛ1 u hu)
    exact PeriodicArcs.ne_ends (s := fun j => σ j u) (IsArcData.contDiff_two G u) hsm hl hcr e
  have hupex : ∃ up : Fin c → Bool, ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ e, up e = true ↔
      (G u).height 0 (σ e.castSucc u) < (G u).height 0 (σ e.succ u) := by
    refine ⟨fun e => decide ((G u₀).height 0 (σ e.castSucc u₀) < (G u₀).height 0 (σ e.succ u₀)),
      fun u hu e => ?_⟩
    have hd : Continuous fun u => (G u).height 0 (σ e.succ u) - (G u).height 0 (σ e.castSucc u) :=
      (hH.comp (contDiff_id.prodMk (hσ _))).continuous.sub
        (hH.comp (contDiff_id.prodMk (hσ _))).continuous
    have h1 := pos_iff_pos_of_forall_ne hd (fun u hu => sub_ne_zero.2 (hne u hu e).symm) hu₀ hu
    rw [decide_eq_true_eq]
    exact ⟨fun h2 => sub_pos.1 (h1.1 (sub_pos.2 h2)), fun h2 => sub_pos.1 (h1.2 (sub_pos.2 h2))⟩
  obtain ⟨up, hup⟩ := hupex
  -- the inverses of the height on the arcs
  have hξex : ∀ e : Fin c, ∃ ξ : ℝ → ℝ → ℝ,
      (∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ x ∈ Ioo (σ e.castSucc u) (σ e.succ u),
        ξ u ((G u).height 0 x) = x) ∧
      (∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ t,
        min ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) < t →
        t < max ((G u).height 0 (σ e.castSucc u)) ((G u).height 0 (σ e.succ u)) →
        ξ u t ∈ Ioo (σ e.castSucc u) (σ e.succ u) ∧ (G u).height 0 (ξ u t) = t) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ξ p.1 p.2)
        {p | p.1 ∈ Ioo (u₀ - ε) (u₀ + ε) ∧
          min ((G p.1).height 0 (σ e.castSucc p.1)) ((G p.1).height 0 (σ e.succ p.1)) < p.2 ∧
          p.2 < max ((G p.1).height 0 (σ e.castSucc p.1)) ((G p.1).height 0 (σ e.succ p.1))} :=
    fun e => ParametricMorse.exists_arcInverse (H := fun u x => (G u).height 0 x) hH
      (hσ e.castSucc).continuous (hσ e.succ).continuous isOpen_Ioo
      (fun u hu => PeriodicArcs.castSucc_lt_succ (s := fun j => σ j u) (hfam u (hΛ1 u hu)).1 e)
      (fun u hu x hx => by
        obtain ⟨hsm, hl, hcr, -⟩ := hfam u (hΛ1 u hu)
        exact PeriodicArcs.deriv_ne_zero_of_mem_Ioo (s := fun j => σ j u) hsm hl hcr e hx)
  choose ξ hξ1 hξ2 hξ3 using hξex
  have hD : IsArcData G σ up ξ (Ioo (u₀ - ε) (u₀ + ε)) :=
    ⟨hG, hσ, fun u hu => (hfam u (hΛ1 u hu)).1, fun u hu => (hfam u (hΛ1 u hu)).2.1,
      fun u hu => (hfam u (hΛ1 u hu)).2.2.1, fun u hu => (hfam u (hΛ1 u hu)).2.2.2, hup,
      hξ1, hξ2, hξ3⟩
  have hρΛ : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ e : Fin c, ρ < σ e.succ u - σ e.castSucc u :=
    fun u hu => hε₃ball (hΛ3 u hu)
  -- the signs of the charts
  have hκ' : ∀ e, κ e = if up e = true then -1 else 1 := by
    intro e
    have hv0 : -(δ / 2) ∈ Ioo (-δt e) (δt e) :=
      ⟨by linarith [hδle e], by linarith [hδle e]⟩
    obtain ⟨g1, g2, g3⟩ := htip e u₀ (hΛ2 u₀ hu₀ e) (-(δ / 2)) hv0
    refine hD.kappa_eq hu₀ e (hκ e) (v := -(δ / 2)) (by linarith) ?_ g3
    have g4 : -(δ / 2) * w e u₀ (-(δ / 2)) < 0 := mul_neg_of_neg_of_pos (by linarith) g1
    have g5 := (abs_lt.1 g2).1
    have g6 := hρΛ u₀ hu₀ e
    exact ⟨by linarith, by linarith⟩
  have htip' : ∀ e, ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ v ∈ Ioo (-δ) δ, 0 < w e u v ∧
      |v * w e u v| < ρ ∧ (G u).height 0 (σ e.succ u + v * w e u v) =
        (G u).height 0 (σ e.succ u) + (if up e = true then -1 else 1) * v ^ 2 := by
    intro e u hu v hv
    have hv' : v ∈ Ioo (-δt e) (δt e) :=
      ⟨by linarith [hv.1, hδle e], by linarith [hv.2, hδle e]⟩
    obtain ⟨h1, h2, h3⟩ := htip e u (hΛ2 u hu e) v hv'
    exact ⟨h1, h2, by rw [h3, hκ' e]⟩
  exact ⟨σ, up, ξ, ε, hε, hσ0, hD, hD.isMorseLikeOn hu₀ hδ hw hρΛ htip'⟩

/-- **Pictures of a family of knots near a Morse time.**  A smooth family of knots that is a
Morse knot at the time `u₀` is presented, at the times near `u₀`, by a family of pictures with
the properties of the pictures of Morse knots; at these times the knots are Morse knots with a
constant number of critical points. -/
theorem exists_pictureFamily_presentsOn {G : ℝ → Knot3} (hG : IsSmoothFamily G) {u₀ : ℝ}
    (h : (G u₀).IsMorse) :
    ∃ (F : PictureFamily) (ε : ℝ), 0 < ε ∧ F.IsMorseLikeOn (Ioo (u₀ - ε) (u₀ + ε)) ∧
      F.PresentsOn G (Ioo (u₀ - ε) (u₀ + ε)) ∧
      ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), (G u).IsMorse ∧ numCritical (G u) 0 = F.c := by
  obtain ⟨c, s, hs, hlast, hcrit⟩ := ParametricMorse.exists_sorted_critical
    (IsArcData.contDiff_two G u₀) ((G u₀).periodic_height 0) (h 0)
  obtain ⟨σ, up, ξ, ε, hε, -, hD, hM⟩ := exists_isArcData_of_critical hG h hs hlast hcrit
  refine ⟨arcFamily G σ up ξ, ε, hε, hM, fun u hu => hD.presents hu, fun u hu =>
    ⟨fun i t => ?_, (hD.presents hu).numCritical_eq⟩⟩
  rw [Subsingleton.elim i 0]
  exact hD.nondeg u hu t

/-- Along a smooth family of Morse knots over an interval of times the number of critical points
of the height does not change: near each time it is the number of edges of a family of pictures
that presents the knots, and the interval is connected. -/
theorem numCritical_eq_of_isMorse_family {F : ℝ → Knot3} (hF : IsSmoothFamily F) {a b : ℝ}
    (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (F u).IsMorse) :
    numCritical (F a) 0 = numCritical (F b) 0 := by
  have hcont : ContinuousOn (fun u => numCritical (F u) 0) (Icc a b) := by
    intro u₀ hu₀
    obtain ⟨P, ε, hε, -, -, hP⟩ := exists_pictureFamily_presentsOn hF (hM u₀ hu₀)
    have h₀ : numCritical (F u₀) 0 = P.c := (hP u₀ ⟨by linarith, by linarith⟩).2
    have hev : (fun _ : ℝ => numCritical (F u₀) 0) =ᶠ[nhds u₀] fun u => numCritical (F u) 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
        fun u hu => h₀.trans (hP u hu).2.symm
    exact (continuousAt_const.congr hev).continuousWithinAt
  exact isPreconnected_Icc.constant hcont (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

end Kontsevich.Invariance
