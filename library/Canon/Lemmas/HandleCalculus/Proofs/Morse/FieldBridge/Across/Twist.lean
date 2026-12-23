/-
A twisted band below the end of a crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Chart
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Models
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide

/-!
# Twisted families

At a normalised crossing a family with four parameters twists the band below the end in a chart
of its lower level: two parameters move the circle of the end across the axis of the start, one
straightens the transition to the box of the start, and one straightens the tube of the end.
Members have connections only where the moved circle meets the axis.

## Main definitions

* `HandleCalculus.Cerf.TwistData M`: the data of a twisted family;
* `HandleCalculus.Cerf.IsTwist g a b X φ c l k v v' D`: its properties.

## Main results

* `HandleCalculus.Cerf.IsTwist.exists_level_transfer`: the orbits through the band;
* `HandleCalculus.Cerf.IsTwist.not_isConnection`: the members without connections.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The point of a level on the orbit through the side of a box with given angle and normal
coordinate. -/
def sidePoint {M : Type*} (φ : ℝ → M → M) (h : M → ℝ) (d : ℂ × ℂ → M) (q : ℝ × ℂ) : M :=
  crossPoint φ h (d ((Circle.exp q.1 : ℂ), q.2))

/-- The displacement of the circle of the end by the two moving parameters. -/
def twistGraph (p : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  -3 * p 1 * straightCut ((x / 14) ^ 2) + 6 * p 2 * Real.smoothTransition ((9 - x ^ 2) / 5)

/-- The move of a point of space by the two moving parameters. -/
def twistShift (p : Fin 4 → ℝ) (u : ℂ × ℝ) : ℂ × ℝ :=
  (⟨u.1.re, u.1.im + twistGraph p u.1.re⟩, u.2)

/-- The graph over the middle. -/
theorem twistGraph_zero (p : Fin 4 → ℝ) : twistGraph p 0 = -3 * p 1 + 6 * p 2 := by
  rw [twistGraph, straightCut_of_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- The data of a twisted family: the constants of the stretched coordinates, the radii of the
tubes at the two ends, the members with their flows and the stages of the moves. -/
structure TwistData (M : Type*) where
  /-- The slant of the axis. -/
  shear : ℝ
  /-- The rise of the axis. -/
  normal : ℝ
  /-- The factor of the transition. -/
  gain : ℝ
  /-- The stretch along the axis. -/
  stretch : ℝ
  /-- The scale of the chart. -/
  scale : ℝ
  /-- The radius of the tube of the start. -/
  radius : ℝ
  /-- The radius of the side of the end. -/
  side : ℝ
  /-- The members. -/
  field : (Fin 4 → ℝ) → M → EuclideanSpace ℝ (Fin 4)
  /-- Their flows. -/
  flow : (Fin 4 → ℝ) → ℝ → M → M
  /-- The straightening of the transition. -/
  untwist : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ
  /-- The straightening of the tube. -/
  straighten : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ
  /-- The moves of the level. -/
  move : (Fin 4 → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ

namespace TwistData

variable {M : Type*} (D : TwistData M)

/-- The stretched coordinates. -/
def coord (q : ℂ × ℝ) : ℝ × ℂ := crossingChart D.shear D.normal D.stretch D.scale q

/-- The coordinates of a point of the first axis. -/
theorem coord_axis (x : ℝ) : D.coord ((x : ℂ), 0) = (D.scale * x, 0) := by
  simp [coord, crossingChart]

/-- The domain of the chart. -/
def domain : Set (ℂ × ℝ) := {q | |(D.coord q).1| < 3 ∧ ‖(D.coord q).2‖ < D.side}

/-- The chart of the level. -/
def point (φ : ℝ → M → M) (h : M → ℝ) (d : ℂ × ℂ → M) (q : ℂ × ℝ) : M :=
  sidePoint φ h d (D.coord q)

/-- The tube of the start at the lower level. -/
def axisTube (φ : ℝ → M → M) (h : M → ℝ) (d : ℂ × ℂ → M) : ℝ × ℂ → M :=
  sideTube φ h fun p => d (p.1, D.radius • p.2)

/-- The meridian region of the start. -/
def meridian (φ : ℝ → M → M) (h : M → ℝ) (d : ℂ × ℂ → M) (u : ℂ × ℝ) : M :=
  meridianMap (D.axisTube φ h d) 0 1 ((D.scale * D.gain / D.radius : ℝ) : ℂ)
    (D.scale * D.stretch) u

end TwistData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ}

/-- A twisted family at a crossing of the flow `φ` of `X` from the centre `l` to the centre `k`,
in the band from `v` to `v'`. -/
structure IsTwist (g : M → ℝ) (a b : ℝ) (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M)
    (c : Fin m → ℂ × ℂ → M) (l k : Fin m) (v v' : ℝ) (D : TwistData M) : Prop where
  /-- The flow. -/
  isFlow : IsFlowOf φ X
  /-- The members form an ordered family. -/
  family : IsOrderedFamily g a b D.field D.flow c
  /-- At the parameter zero it is the field. -/
  zero : D.field 0 = X
  /-- The lower end of the band is a cut. -/
  cut : IsFlowCut X fun x => g x - v
  /-- The only connections of the field. -/
  only : ∀ l' k' e, IsConnection φ (c l') (c k') e → l' = l ∧ k' = k
  /-- The band is above the lower level. -/
  lt : a < v
  /-- The band. -/
  lt' : v < v'
  /-- The band lies below the end. -/
  lt_centre : v' < g (c k 0)
  /-- The band lies above the start. -/
  below : g (c l 0) < v
  /-- The boxes avoid the band. -/
  boxes : ∀ i, ∀ p ∈ boxDomain, g (c i p) ∉ Icc v v'
  /-- The band is crossed at unit speed. -/
  unit : ∀ x, g x ∈ Icc v v' → differential (𝓡 4) 𝓘(ℝ, ℝ) g x (X x) = 1
  /-- The chart is small. -/
  scale_pos : 0 < D.scale
  /-- The factor of the transition is positive. -/
  gain_pos : 0 < D.gain
  /-- The axis rises. -/
  normal_pos : 0 < D.normal
  /-- The stretch is positive. -/
  stretch_pos : 0 < D.stretch
  /-- The radius of the tube of the start. -/
  radius_mem : D.radius ∈ Ioc (0 : ℝ) 1
  /-- The radius of the side. -/
  side_mem : D.side ∈ Ioc (0 : ℝ) 1
  /-- The meridian region is narrow. -/
  angle_le : D.scale * D.stretch ≤ 1
  /-- The tube of the end fits in the side. -/
  scale_le : D.scale * (1 + D.normal * D.stretch) < D.side
  /-- Below the band the orbits are those of the field. -/
  flow_below : ∀ p t x, g x ≤ v → t ≤ 0 → D.flow p t x = φ t x
  /-- Above the band they are those of the field. -/
  flow_above : ∀ p t x, v' ≤ g x → 0 ≤ t → D.flow p t x = φ t x
  /-- Through the band the chart is moved. -/
  transfer : ∀ p, ∀ q ∈ D.domain,
    D.flow p (v' - v) (D.point φ (fun x => g x - v) (c k) (D.move p q)) =
      φ (v' - v) (D.point φ (fun x => g x - v) (c k) q)
  /-- The moves have a compact support in the domain, and the rest of the level is not moved. -/
  exists_support : ∃ K, IsCompact K ∧ K ⊆ D.domain ∧ (∀ p, ∀ q ∉ K, D.move p q = q) ∧
    ∀ p x, g x = v → x ∉ D.point φ (fun x => g x - v) (c k) '' K →
      D.flow p (v' - v) x = φ (v' - v) x
  /-- The chart is smooth. -/
  contMDiffOn_point :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (D.point φ (fun x => g x - v) (c k)) D.domain
  /-- The narrow side of the end crosses the lower end of the band. -/
  crossed : ∀ q : ℝ × ℂ, ‖q.2‖ < D.side →
    c k ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed φ fun x => g x - v
  /-- It meets each orbit once. -/
  injOn : InjOn (sidePoint φ (fun x => g x - v) (c k))
    {q | q.1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖q.2‖ < D.side}
  /-- Off the circle its points rise above the upper level. -/
  exit : ∀ q : ℝ × ℂ, q.1 ∈ Icc (-Real.pi) Real.pi → ‖q.2‖ < D.side → q.2 ≠ 0 →
    ∃ t, b < g (φ t (c k ((Circle.exp q.1 : ℂ), q.2)))
  /-- Its points come from below the lower level or from the start. -/
  enter : ∀ q : ℝ × ℂ, q.1 ∈ Icc (-Real.pi) Real.pi → ‖q.2‖ < D.side →
    c k ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed φ (fun x => g x - a) ∨
      |q.1| < 3 ∧ Tendsto (fun t => φ t (c k ((Circle.exp q.1 : ℂ), q.2))) atBot (𝓝 (c l 0))
  /-- The tube of the start. -/
  isTubeSystem_axisTube : IsTubeSystem {x | g x - a = 0}
    fun _ : Fin 1 => D.axisTube φ (fun x => g x - a) (c l)
  /-- The straightening of the transition begins at the identity. -/
  untwist_zero : ∀ q, D.untwist 0 q = q
  /-- The points of the middle plane, and in the end those of a thick one, which do not reach the
  lower level lie over the axis. -/
  axis : ∀ s u, u.2 = 0 ∨ s = 1 ∧ |u.2| ≤ 2 → D.untwist s u ∈ D.domain →
    D.point φ (fun x => g x - v) (c k) (D.untwist s u) ∉
      IsFlowCut.crossed φ (fun x => g x - a) → u.1 = 0
  /-- At the end the chart falls on the meridian region. -/
  meridian_eq : ∀ u : ℂ × ℝ, |u.1.re| ≤ 12 → |u.1.im| ≤ 12 → |u.2| ≤ 2 →
    D.untwist 1 u ∈ D.domain ∧ (u.1 ≠ 0 →
      D.point φ (fun x => g x - v) (c k) (D.untwist 1 u) ∈
          IsFlowCut.crossed φ (fun x => g x - a) ∧
        crossPoint φ (fun x => g x - a) (D.point φ (fun x => g x - v) (c k) (D.untwist 1 u)) =
          D.meridian φ (fun x => g x - a) (c l) u)
  /-- The crossing itself does not reach the lower level. -/
  origin : D.point φ (fun x => g x - v) (c k) (D.untwist 1 0) ∉
    IsFlowCut.crossed φ fun x => g x - a
  /-- The straightening of the tube begins at the identity. -/
  straighten_zero : ∀ q, D.straighten 0 q = q
  /-- It keeps a slab. -/
  straighten_slab : ∀ s q, |q.1.im| < 2 → |q.2| < 2 →
    |(D.straighten s q).1.im| < 2 ∧ |(D.straighten s q).2| < 2
  /-- It keeps the circle. -/
  straighten_axis : ∀ s x : ℝ, ∃ y : ℝ, D.straighten s ((x : ℂ), 0) = ((y : ℂ), 0)
  /-- It straightens the tube of the end near the crossing. -/
  straighten_near : ∀ (x : ℝ) (w : ℂ), |x| ≤ 3 / (4 * D.scale) → ‖w‖ ≤ 1 →
    D.straighten 1 (⟨x - D.shear * D.stretch * ((squash w).im / 8), (squash w).re / 8⟩,
        (squash w).im / 8) = (⟨16 * D.scale * x, w.re / 8⟩, w.im / 8)
  /-- Elsewhere it moves the tube out of the slab. -/
  straighten_far : ∀ (x : ℝ) (w : ℂ), 1 / (2 * D.scale) ≤ |x| →
    8 ≤ |(D.straighten 1 (⟨x - D.shear * D.stretch * ((squash w).im / 8), (squash w).re / 8⟩,
        (squash w).im / 8)).1.re|
  /-- For moderate parameters the moves are the straightenings and a shift. -/
  move_eq : ∀ p : Fin 4 → ℝ, (∀ i, |p i| ≤ 1) → ∀ q : ℂ × ℝ,
    |(D.straighten (p 3) q).1.im| ≤ 2 → |(D.straighten (p 3) q).2| ≤ 2 →
      D.move p q = D.untwist (p 0) (twistShift p (D.straighten (p 3) q))

variable [T2Space M] [CompactSpace M] {g : M → ℝ} {a b : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {l k : Fin m}
  {v v' : ℝ} {D : TwistData M}

namespace IsTwist

variable (T : IsTwist g a b X φ c l k v v' D)
include T

omit [T2Space M] [CompactSpace M] in
/-- The field at the start is a pseudo-gradient of the function. -/
theorem pseudo : IsPseudoGradient g X := T.zero ▸ T.family.pseudo 0

omit [CompactSpace M] in
/-- The boxes are boxes of the field. -/
theorem isFlowBox (i : Fin m) : IsFlowBox φ (c i) :=
  isFlowBox_of_eqOn (T.family.isFlowBox 0 i) (T.family.isFlow 0) T.isFlow
    T.pseudo.contMDiff_field fun x _ => by rw [T.zero]

omit [CompactSpace M] in
/-- The centres stay. -/
theorem flow_centre (i : Fin m) (t : ℝ) : φ t (c i 0) = c i 0 :=
  T.pseudo.flow_eq_self T.isFlow (T.family.critical i) t

omit [T2Space M] [CompactSpace M] in
/-- A point of the domain stays in it. -/
theorem move_mem {p : Fin 4 → ℝ} {q : ℂ × ℝ} (hq : q ∈ D.domain) : D.move p q ∈ D.domain := by
  obtain ⟨K, -, hK, hfix, -⟩ := T.exists_support
  by_contra h
  have e : D.move p (D.move p q) = D.move p q := hfix p _ fun h' => h (hK h')
  exact h (by rwa [(D.move p).injective e])

omit [T2Space M] [CompactSpace M] in
/-- The chart lies in the level. -/
theorem apply_point {q : ℂ × ℝ} (hq : q ∈ D.domain) :
    g (D.point φ (fun x => g x - v) (c k) q) = v :=
  sub_eq_zero.1 (apply_crossPoint (h := fun x => g x - v) (T.crossed _ hq.2))

omit [T2Space M] [CompactSpace M] in
/-- The orbit through a point of the chart meets the side. -/
theorem exists_flow_point (q : ℂ × ℝ) :
    ∃ t, φ t (D.point φ (fun x => g x - v) (c k) q) =
      c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2) :=
  ⟨_, T.isFlow.apply_neg _ _⟩

omit [T2Space M] [CompactSpace M] in
/-- **The orbits through the band**: above it the orbit of a point of the lower end under a member
is that of the field from a point which is the same or comes from it by the move of the chart. -/
theorem exists_level_transfer (p : Fin 4 → ℝ) {x : M} (hx : g x = v) :
    ∃ y, g y = v ∧ (∀ s, v' - v ≤ s → D.flow p s x = φ s y) ∧
      ((∃ q ∈ D.domain, y = D.point φ (fun x => g x - v) (c k) q ∧
          x = D.point φ (fun x => g x - v) (c k) (D.move p q)) ∨
        y = x ∧ x ∉ D.point φ (fun x => g x - v) (c k) '' D.domain) := by
  set e := D.point φ (fun x => g x - v) (c k)
  obtain ⟨K, -, hK, hfix, hout⟩ := T.exists_support
  have hstep : ∀ y, g y = v → D.flow p (v' - v) x = φ (v' - v) y →
      ∀ s, v' - v ≤ s → D.flow p s x = φ s y := fun y hy he s hs => by
    have htop : v' ≤ g (D.flow p (v' - v) x) := by
      rw [he, height_eq_add T.pseudo T.isFlow T.family.isMorse.1 T.unit hy
        ⟨by linarith [T.lt'], le_rfl⟩]
      linarith
    rw [show s = (s - (v' - v)) + (v' - v) by ring, (T.family.isFlow p).map_add,
      T.flow_above p _ _ htop (by linarith), he, ← T.isFlow.map_add]
  by_cases hx' : x ∈ e '' D.domain
  · obtain ⟨z, hz, rfl⟩ := hx'
    obtain ⟨q, rfl⟩ := (D.move p).surjective z
    have hq : q ∈ D.domain := by
      by_contra h
      exact h (hfix p q (fun h' => h (hK h')) ▸ hz)
    exact ⟨e q, T.apply_point hq, hstep _ (T.apply_point hq) (T.transfer p q hq),
      .inl ⟨q, hq, rfl, rfl⟩⟩
  · exact ⟨x, hx, hstep x hx (hout p x hx fun h => hx' (image_mono hK h)), .inr ⟨rfl, hx'⟩⟩

omit [T2Space M] [CompactSpace M] in
/-- An orbit of a member which stays below the band is one of the field. -/
theorem flow_eq_of_le {p : Fin 4 → ℝ} {x : M} (h : ∀ s, g (D.flow p s x) ≤ v) (t : ℝ) :
    D.flow p t x = φ t x := by
  rcases le_total t 0 with ht | ht
  · exact T.flow_below p t x (by simpa [(T.family.isFlow p).map_zero] using h 0) ht
  · have e := T.flow_below p (-t) (D.flow p t x) (h t) (neg_nonpos.2 ht)
    rw [(T.family.isFlow p).neg_apply] at e
    exact (T.isFlow.apply_neg t (D.flow p t x) ▸ congrArg (φ t) e).symm

omit [T2Space M] [CompactSpace M] in
/-- An orbit of a member which stays above the band is one of the field. -/
theorem flow_eq_of_ge {p : Fin 4 → ℝ} {x : M} (h : ∀ s, v' ≤ g (D.flow p s x)) (t : ℝ) :
    D.flow p t x = φ t x := by
  rcases le_total 0 t with ht | ht
  · exact T.flow_above p t x (by simpa [(T.family.isFlow p).map_zero] using h 0) ht
  · have e := T.flow_above p (-t) (D.flow p t x) (h t) (neg_nonneg.2 ht)
    rw [(T.family.isFlow p).neg_apply] at e
    exact (T.isFlow.apply_neg t (D.flow p t x) ▸ congrArg (φ t) e).symm

omit [T2Space M] [CompactSpace M] in
/-- The points of the chart on the circle are those of the first axis. -/
theorem eq_of_coord_snd_eq_zero {q : ℂ × ℝ} (h : (D.coord q).2 = 0) :
    q = ((q.1.re : ℂ), 0) := by
  simp only [TwistData.coord, crossingChart, mul_eq_zero, Complex.ofReal_eq_zero,
    T.scale_pos.ne', false_or] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [T.normal_pos.ne', T.stretch_pos.ne'] at h1 h2
  exact Prod.ext (Complex.ext (by simp) (by simp [h1])) h2

omit [CompactSpace M] in
/-- The orbits of the circle end at the centre. -/
theorem tendsto_circle (s : ℝ) :
    Tendsto (fun t => φ t (c k ((Circle.exp s : ℂ), 0))) atTop (𝓝 (c k 0)) :=
  box_tendsto_center (T.isFlowBox k) (by simp)

omit [CompactSpace M] in
/-- A point of the level whose orbit ends at the centre of the end is on its circle, and one
whose orbit comes in addition from the start is in the chart. -/
theorem eq_sidePoint_of_tendsto {y : M} (hy : g y = v)
    (hlim : Tendsto (fun t => φ t y) atTop (𝓝 (c k 0))) :
    ∃ s ∈ Ioc (-Real.pi) Real.pi, y = sidePoint φ (fun x => g x - v) (c k) (s, 0) := by
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_core (T.isFlowBox k) T.isFlow (T.flow_centre k)
    (x := y) (fun e' => absurd (e' ▸ hy : g (c k 0) = v)
      (T.lt'.trans T.lt_centre).ne') hlim
  refine ⟨e.arg, ⟨Complex.neg_pi_lt_arg e, Complex.arg_le_pi e⟩, ?_⟩
  have hne : e ≠ 0 := norm_pos_iff.1 (he ▸ one_pos)
  have h := crossPoint_eq_of_flow_eq (y := y) (t := -t) T.cut T.isFlow
    (x := c k (e, 0)) (by rw [← ht, T.isFlow.neg_apply]) (sub_eq_zero.2 hy)
  rw [sidePoint, show ((Circle.exp e.arg : Circle) : ℂ) = e from by
    rw [circleExp_arg hne, he, Complex.ofReal_one, div_one]]
  exact h.2.symm

omit [CompactSpace M] in
/-- **No connections** in a member whose moved circle misses the axis. -/
theorem not_isConnection {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ 1)
    (hne : -3 * p 1 + 6 * p 2 ≠ 0) (l' k' : Fin m) (e : ℂ) :
    ¬IsConnection (D.flow p) (c l') (c k') e := by
  intro hcon
  have F := T.family
  have hcrit : ∀ i, g (c i 0) < v ∨ v' < g (c i 0) := fun i => by
    have h := T.boxes i 0 (by simp [boxDomain])
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact h
  have hlk := F.lt_of_isConnection hcon
  set x := c l' (0, e)
  have hxc : ¬IsCriticalPoint (𝓡 4) g x := F.not_critical_snd l' hcon.1
  have hbot : Tendsto (fun t => D.flow p t x) atBot (𝓝 (c l' 0)) :=
    (F.isFlowBox p l').tendsto_snd (hcon.1.trans_lt one_lt_two)
  have hm : Monotone fun t => g (D.flow p t x) :=
    monotone_height (F.pseudo p) (F.isFlow p) F.isMorse.1 x
  have hlo : ∀ t, g (c l' 0) ≤ g (D.flow p t x) := fun t =>
    hm.le_of_tendsto ((F.isMorse.1.continuous.tendsto _).comp hbot) t
  have hhi : ∀ t, g (D.flow p t x) ≤ g (c k' 0) := fun t =>
    hm.ge_of_tendsto ((F.isMorse.1.continuous.tendsto _).comp hcon.2) t
  -- a connection of the field joins the start and the end
  have hfield : Tendsto (fun t => φ t x) atTop (𝓝 (c k' 0)) → l' = l ∧ k' = k := fun h =>
    T.only l' k' e ⟨hcon.1, h⟩
  rcases hcrit k' with hk | hk
  · -- below the band
    obtain ⟨-, rfl⟩ := hfield (hcon.2.congr fun t =>
      T.flow_eq_of_le (fun s => (hhi s).trans hk.le) t)
    linarith [T.lt_centre, T.lt']
  rcases hcrit l' with hl | hl
  swap
  · -- above the band
    obtain ⟨rfl, -⟩ := hfield (hcon.2.congr fun t =>
      T.flow_eq_of_ge (fun s => hl.le.trans (hlo s)) t)
    linarith [T.below, T.lt']
  -- through the band
  have hcont : Continuous fun t => g (D.flow p t x) :=
    F.isMorse.1.continuous.comp ((F.isFlow p).continuous.comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨t₀, ht₀⟩ := (((F.isMorse.1.continuous.tendsto _).comp hbot).eventually
    (eventually_lt_nhds hl)).exists
  obtain ⟨t₁, ht₁⟩ := (((F.isMorse.1.continuous.tendsto _).comp hcon.2).eventually
    (eventually_gt_nhds (T.lt'.trans hk))).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := t₀) (b := t₁) hcont.continuousOn
    (Icc_subset_uIcc ⟨ht₀.le, ht₁.le⟩)
  set y₁ := D.flow p t x
  have ht : g y₁ = v := ht
  obtain ⟨y, hy, htop, hcase⟩ := T.exists_level_transfer p ht
  have htopy : Tendsto (fun s => φ s y) atTop (𝓝 (c k' 0)) := by
    refine ((tendsto_flow_iff (F.isFlow p) t).1.2 hcon.2).congr' ?_
    filter_upwards [eventually_ge_atTop (v' - v)] with s hs using htop s hs
  have hboty : Tendsto (fun s => φ s y₁) atBot (𝓝 (c l' 0)) := by
    refine ((tendsto_flow_iff (F.isFlow p) t).2.2 hbot).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs using T.flow_below p s y₁ ht.le hs
  have hncr : y₁ ∉ IsFlowCut.crossed φ fun x => g x - a := by
    rintro ⟨s, hs⟩
    have hs' : g (φ s y₁) = a := sub_eq_zero.1 hs
    have := (monotone_height T.pseudo T.isFlow F.isMorse.1 y₁).le_of_tendsto
      ((F.isMorse.1.continuous.tendsto _).comp hboty) s
    linarith [(F.middle l').1]
  -- the end is that of the crossing
  obtain ⟨rfl, q, hq, rfl, hy₁⟩ : k' = k ∧ ∃ q ∈ D.domain,
      y = D.point φ (fun x => g x - v) (c k) q ∧
      y₁ = D.point φ (fun x => g x - v) (c k) (D.move p q) := by
    rcases hcase with ⟨q, hq, e1, e2⟩ | ⟨e1, hout⟩
    · refine ⟨?_, q, hq, e1, e2⟩
      obtain ⟨s, hs⟩ := T.exists_flow_point q
      rw [← e1] at hs
      have hlim : Tendsto (fun r => φ r (φ s y)) atTop (𝓝 (c k' 0)) :=
        (tendsto_flow_iff T.isFlow s).1.2 htopy
      have hq1 : (D.coord q).1 ∈ Icc (-Real.pi) Real.pi :=
        ⟨by linarith [(abs_lt.1 hq.1).1, Real.pi_gt_three],
          by linarith [(abs_lt.1 hq.1).2, Real.pi_gt_three]⟩
      rw [hs] at hlim
      by_cases hz : (D.coord q).2 = 0
      · rw [hz] at hlim
        exact F.eq_of_value (congrArg g (tendsto_nhds_unique hlim (T.tendsto_circle _)))
      · obtain ⟨r, hr⟩ := T.exit _ hq1 hq.2 hz
        have := (monotone_height T.pseudo T.isFlow F.isMorse.1 _).ge_of_tendsto
          ((F.isMorse.1.continuous.tendsto _).comp hlim) r
        linarith [(F.middle k').2]
    · exfalso
      rw [e1] at htopy
      obtain ⟨s, e', he', hs⟩ := exists_flow_eq_axis (T.isFlowBox l') T.isFlow (T.flow_centre l')
        (x := y₁) (fun h => absurd (h ▸ ht : g (c l' 0) = v) hl.ne) hboty
      obtain ⟨-, rfl⟩ := T.only l' k' e' ⟨he', by
        rw [← hs]; exact (tendsto_flow_iff T.isFlow s).1.2 htopy⟩
      obtain ⟨r, hr, e2⟩ := T.eq_sidePoint_of_tendsto ht htopy
      rcases T.enter (r, 0) ⟨hr.1.le, hr.2⟩ (by simpa using T.side_mem.1) with h | ⟨h, -⟩
      · obtain ⟨τ, hτ⟩ := h
        obtain ⟨σ, hσ⟩ : ∃ σ, φ σ y₁ = c k' ((Circle.exp r : ℂ), 0) :=
          ⟨_, by rw [e2]; exact T.isFlow.apply_neg _ _⟩
        exact hncr ⟨τ + σ, by rw [T.isFlow.map_add, hσ]; exact hτ⟩
      · refine hout ⟨(((r / D.scale : ℝ) : ℂ), 0), ?_, ?_⟩
        · show _ ∧ _
          rw [D.coord_axis, mul_div_cancel₀ _ T.scale_pos.ne', norm_zero]
          exact ⟨h, T.side_mem.1⟩
        · rw [e2, TwistData.point, D.coord_axis, mul_div_cancel₀ _ T.scale_pos.ne']
  have hzero : (D.coord q).2 = 0 := by
    by_contra hz
    obtain ⟨s, hs⟩ := T.exists_flow_point q
    obtain ⟨r, hr⟩ := T.exit _ ⟨by linarith [(abs_lt.1 hq.1).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hq.1).2, Real.pi_gt_three]⟩ hq.2 hz
    have := (monotone_height T.pseudo T.isFlow F.isMorse.1 _).ge_of_tendsto
      ((F.isMorse.1.continuous.tendsto _).comp ((tendsto_flow_iff T.isFlow s).1.2 htopy)) r
    rw [hs] at this
    linarith [(F.middle k').2]
  obtain ⟨x', hx'⟩ := T.straighten_axis (p 3) q.1.re
  rw [← T.eq_of_coord_snd_eq_zero hzero] at hx'
  have hmove := T.move_eq p hp q (by simp [hx']) (by simp [hx'])
  set u := twistShift p (D.straighten (p 3) q)
  have hu : u = (⟨x', twistGraph p x'⟩, 0) := by simp [u, hx', twistShift]
  have h0 := T.axis (p 0) u (.inl (by rw [hu])) (hmove ▸ T.move_mem hq)
    (by rw [← hmove, ← hy₁]; exact hncr)
  rw [hu] at h0
  obtain rfl : x' = 0 := congrArg Complex.re h0
  exact hne (by rw [← twistGraph_zero]; exact congrArg Complex.im h0)

end IsTwist

end HandleCalculus.Cerf

end
