/-
Frames along the edges of a web and the projection to its nearest point.
-/
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# Frames along edges and the nearest-point projection

At each point of an edge of a web there is a chart straightening the web with an orthonormal frame
of tangent and normal vectors.  The nearest point of the web is, near every point of an edge, a
smooth projection along the normal planes.

## Main results

* `GaugeAnalysis.WebAtlas.exists_edgeFrame`: frames exist.
* `GaugeAnalysis.WebAtlas.EdgeFrame.eventually_nearest`: the projection near an edge.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- The vector product of three-space. -/
def cross (a b : E3) : E3 :=
  pt (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

theorem inner_eq (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_cross_left (a b : E3) : ⟪cross a b, a⟫ = 0 := by simp [inner_eq, cross]; ring

theorem inner_cross_right (a b : E3) : ⟪cross a b, b⟫ = 0 := by simp [inner_eq, cross]; ring

theorem inner_cross_cycle (a b c : E3) : ⟪cross a b, c⟫ = ⟪cross c a, b⟫ := by
  simp [inner_eq, cross]; ring

theorem cross_anticomm (a b : E3) : cross a b = -cross b a :=
  coord_ext fun k => by fin_cases k <;> simp [cross] <;> ring

theorem cross_cross (a b c : E3) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c :=
  coord_ext fun k => by fin_cases k <;> simp [cross, inner_eq] <;> ring

theorem inner_cross_cross (a b c d : E3) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp [cross, inner_eq]; ring

theorem cross_smul (s : ℝ) (a b : E3) :
    cross (s • a) b = s • cross a b ∧ cross a (s • b) = s • cross a b :=
  ⟨coord_ext fun k => by fin_cases k <;> simp [cross] <;> ring,
    coord_ext fun k => by fin_cases k <;> simp [cross] <;> ring⟩

theorem cross_add (a b c : E3) : cross a (b + c) = cross a b + cross a c :=
  coord_ext fun k => by fin_cases k <;> simp [cross] <;> ring

theorem contDiffAt_cross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : G → E3}
    {x : G} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => cross (f y) (g y)) x := by
  have cf := contDiffAt_euclidean.1 hf
  have cg := contDiffAt_euclidean.1 hg
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((cf 1).mul (cg 2)).sub ((cf 2).mul (cg 1))
  · exact ((cf 2).mul (cg 0)).sub ((cf 0).mul (cg 2))
  · exact ((cf 0).mul (cg 1)).sub ((cf 1).mul (cg 0))

/-- The unit vector along a vector. -/
def unit (a : E3) : E3 := ‖a‖⁻¹ • a

theorem norm_unit {a : E3} (h : a ≠ 0) : ‖unit a‖ = 1 := by
  simp [unit, norm_smul, norm_ne_zero_iff.2 h]

theorem contDiffAt_unit {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → E3}
    {x : G} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => unit (f y)) x :=
  ((hf.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hf

/-- The line along the coordinate `0`. -/
def axisPoint (t : ℝ) : E3 := pt t 0 0

theorem axisPoint_eq (t : ℝ) : axisPoint t = t • EuclideanSpace.single 0 1 :=
  coord_ext fun k => by fin_cases k <;> simp [axisPoint]

theorem eq_axisPoint {y : E3} (h : y 1 = 0 ∧ y 2 = 0) : y = axisPoint (y 0) :=
  coord_ext fun k => by fin_cases k <;> simp [axisPoint, h.1, h.2]

theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint := by
  simp only [funext axisPoint_eq]
  exact contDiff_id.smul contDiff_const

theorem hasDerivAt_axisPoint (t : ℝ) : HasDerivAt axisPoint (EuclideanSpace.single 0 1) t := by
  simp only [funext axisPoint_eq]
  simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- A chart straightening a web near a point of an edge, with a vector nowhere parallel to it. -/
structure EdgeFrame (K : Web) where
  /-- The straightening. -/
  chart : OpenPartialHomeomorph E3 E3
  /-- The reference vector. -/
  ref : E3
  /-- It is smooth. -/
  smooth : ContDiffOn ℝ ∞ chart chart.source
  /-- Its inverse is smooth. -/
  smooth_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- The web is the line in the chart. -/
  mem_iff : ∀ x ∈ chart.source, x ∈ K.carrier ↔ chart x 1 = 0 ∧ chart x 2 = 0
  /-- The chart contains no vertex. -/
  not_vertex : ∀ x ∈ chart.source, x ∉ K.vertices
  /-- The reference vector is parallel to no level direction. -/
  ref_ne : ∀ x ∈ chart.source,
    cross ref (fderiv ℝ chart.symm (chart x) (EuclideanSpace.single 0 1)) ≠ 0

namespace EdgeFrame

variable {K : Web} (F : EdgeFrame K)

/-- The direction of the level lines. -/
def direction (x : E3) : E3 := fderiv ℝ F.chart.symm (F.chart x) (EuclideanSpace.single 0 1)

/-- The unit tangent. -/
def tangent (x : E3) : E3 := unit (F.direction x)

/-- The first normal. -/
def normal₁ (x : E3) : E3 := unit (cross F.ref (F.tangent x))

/-- The second normal. -/
def normal₂ (x : E3) : E3 := cross (F.tangent x) (F.normal₁ x)

/-- The parametrisation of the edge. -/
def curve (t : ℝ) : E3 := F.chart.symm (axisPoint t)

theorem isDiffeoAt_chart {x : E3} (hx : x ∈ F.chart.source) : IsDiffeoAt F.chart x :=
  IsDiffeoAt.of_leftInverse (g := F.chart.symm)
    (SmoothNear.of_contDiffOn F.chart.open_source F.smooth hx)
    (SmoothNear.of_contDiffOn F.chart.open_target F.smooth_symm
      (F.chart.map_source hx)).differentiableAt
    (by filter_upwards [F.chart.open_source.mem_nhds hx] with y hy using F.chart.left_inv hy)

theorem fderiv_symm_comp {x : E3} (hx : x ∈ F.chart.source) (v : E3) :
    fderiv ℝ F.chart.symm (F.chart x) (fderiv ℝ F.chart x v) = v := by
  have e : (fun y => F.chart.symm (F.chart y)) =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [F.chart.open_source.mem_nhds hx] with y hy using F.chart.left_inv hy
  have h2 := fderiv_fun_comp x
    (SmoothNear.of_contDiffOn F.chart.open_target F.smooth_symm
      (F.chart.map_source hx)).differentiableAt (F.isDiffeoAt_chart hx).differentiableAt
  rw [e.fderiv_eq, fderiv_fun_id] at h2
  simpa using (DFunLike.congr_fun h2 v).symm

theorem direction_ne {x : E3} (hx : x ∈ F.chart.source) : F.direction x ≠ 0 := fun h =>
  F.ref_ne x hx (by
    rw [show fderiv ℝ F.chart.symm (F.chart x) (EuclideanSpace.single 0 1) = F.direction x from rfl,
      h]
    exact coord_ext fun k => by fin_cases k <;> simp [cross])

theorem cross_ref_tangent_ne {x : E3} (hx : x ∈ F.chart.source) :
    cross F.ref (F.tangent x) ≠ 0 := by
  rw [tangent, unit, (cross_smul _ _ _).2]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (F.direction_ne hx))) (F.ref_ne x hx)

theorem norm_tangent {x : E3} (hx : x ∈ F.chart.source) : ‖F.tangent x‖ = 1 :=
  norm_unit (F.direction_ne hx)

theorem inner_tangent_self {x : E3} (hx : x ∈ F.chart.source) :
    ⟪F.tangent x, F.tangent x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, F.norm_tangent hx, one_pow]

theorem inner_normal₁_tangent (x : E3) : ⟪F.normal₁ x, F.tangent x⟫ = 0 := by
  rw [normal₁, unit, inner_smul_left, inner_cross_right, mul_zero]

theorem inner_normal₁_self {x : E3} (hx : x ∈ F.chart.source) :
    ⟪F.normal₁ x, F.normal₁ x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, normal₁, norm_unit (F.cross_ref_tangent_ne hx), one_pow]

theorem inner_normal₂_tangent (x : E3) : ⟪F.normal₂ x, F.tangent x⟫ = 0 := inner_cross_left _ _

theorem inner_normal₂_normal₁ (x : E3) : ⟪F.normal₂ x, F.normal₁ x⟫ = 0 := inner_cross_right _ _

theorem inner_normal₂_self {x : E3} (hx : x ∈ F.chart.source) :
    ⟪F.normal₂ x, F.normal₂ x⟫ = 1 := by
  rw [normal₂, inner_cross_cross, F.inner_tangent_self hx, F.inner_normal₁_self hx,
    F.inner_normal₁_tangent, real_inner_comm (F.normal₁ x) (F.tangent x), F.inner_normal₁_tangent]
  ring

theorem cross_normal₂_tangent {x : E3} (hx : x ∈ F.chart.source) :
    cross (F.normal₂ x) (F.tangent x) = F.normal₁ x := by
  rw [normal₂, cross_anticomm, cross_cross, F.inner_tangent_self hx,
    real_inner_comm (F.normal₁ x) (F.tangent x), F.inner_normal₁_tangent]
  simp

/-- The expansion in the frame. -/
theorem eq_frame {x : E3} (hx : x ∈ F.chart.source) (v : E3) :
    v = ⟪v, F.tangent x⟫ • F.tangent x + ⟪v, F.normal₁ x⟫ • F.normal₁ x +
      ⟪v, F.normal₂ x⟫ • F.normal₂ x := by
  set t := F.tangent x with ht
  set m := F.normal₁ x with hm
  have h1 : ⟪t, t⟫ = 1 := F.inner_tangent_self hx
  have h2 : ⟪m, m⟫ = 1 := F.inner_normal₁_self hx
  have h3 : ⟪t, m⟫ = 0 := by rw [real_inner_comm]; exact F.inner_normal₁_tangent x
  have h4 : ⟪cross v t, m⟫ = ⟪v, cross t m⟫ := by rw [inner_cross_cycle, inner_cross_cycle,
    real_inner_comm]
  have key : v = ⟪v, t⟫ • t + cross t (cross v t) := by
    rw [cross_cross, h1, one_smul, real_inner_comm v t]
    abel
  have key2 : cross v t = ⟪cross v t, m⟫ • m + cross m (cross (cross v t) m) := by
    rw [cross_cross, h2, one_smul, real_inner_comm (cross v t) m]
    abel
  have e1 : cross (cross v t) m = ⟪v, m⟫ • t := by
    rw [cross_anticomm, cross_cross, real_inner_comm v m, real_inner_comm t m, h3]
    simp
  have e2 : cross t (cross m t) = m := by rw [cross_cross, h1, h3]; simp
  conv_lhs => rw [key, key2, e1, (cross_smul _ _ _).2, cross_add, (cross_smul _ _ _).2,
    (cross_smul _ _ _).2, e2, h4]
  rw [show F.normal₂ x = cross t m from rfl]
  abel

theorem contDiffAt_direction {x : E3} (hx : x ∈ F.chart.source) :
    ContDiffAt ℝ ∞ F.direction x :=
  ((((F.smooth_symm.fderiv_of_isOpen F.chart.open_target (by simp)).contDiffAt
    (F.chart.open_target.mem_nhds (F.chart.map_source hx))).comp x
    (F.smooth.contDiffAt (F.chart.open_source.mem_nhds hx)))).clm_apply contDiffAt_const

theorem contDiffAt_tangent {x : E3} (hx : x ∈ F.chart.source) : ContDiffAt ℝ ∞ F.tangent x :=
  contDiffAt_unit (F.contDiffAt_direction hx) (F.direction_ne hx)

theorem contDiffAt_normal₁ {x : E3} (hx : x ∈ F.chart.source) : ContDiffAt ℝ ∞ F.normal₁ x :=
  contDiffAt_unit (contDiffAt_cross contDiffAt_const (F.contDiffAt_tangent hx))
    (F.cross_ref_tangent_ne hx)

theorem contDiffAt_normal₂ {x : E3} (hx : x ∈ F.chart.source) : ContDiffAt ℝ ∞ F.normal₂ x :=
  contDiffAt_cross (F.contDiffAt_tangent hx) (F.contDiffAt_normal₁ hx)

variable {a : E3}

theorem chart_eq_axis (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    F.chart a = axisPoint (F.chart a 0) :=
  eq_axisPoint ((F.mem_iff a ha).1 haK)

theorem axis_mem_target (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    axisPoint (F.chart a 0) ∈ F.chart.target := F.chart_eq_axis ha haK ▸ F.chart.map_source ha

theorem curve_chart (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    F.curve (F.chart a 0) = a := by
  rw [curve, ← F.chart_eq_axis ha haK, F.chart.left_inv ha]

theorem curve_mem {t : ℝ} (ht : axisPoint t ∈ F.chart.target) :
    F.curve t ∈ F.chart.source ∧ F.curve t ∈ K.carrier ∧ F.chart (F.curve t) 0 = t := by
  have h := F.chart.map_target ht
  have e : F.chart (F.curve t) = axisPoint t := F.chart.right_inv ht
  exact ⟨h, (F.mem_iff _ h).2 (by rw [show F.chart (F.chart.symm (axisPoint t)) = axisPoint t from e]
                                  simp [axisPoint]), by rw [e]; rfl⟩

theorem eventually_axis_mem (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    ∀ᶠ t in 𝓝 (F.chart a 0), axisPoint t ∈ F.chart.target :=
  contDiff_axisPoint.continuous.continuousAt.preimage_mem_nhds
    (F.chart.open_target.mem_nhds (F.axis_mem_target ha haK))

theorem hasDerivAt_curve {t : ℝ} (ht : axisPoint t ∈ F.chart.target) :
    HasDerivAt F.curve (F.direction (F.curve t)) t := by
  rw [direction, curve, F.chart.right_inv ht]
  exact (SmoothNear.of_contDiffOn F.chart.open_target F.smooth_symm
    ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axisPoint t)

theorem contDiffAt_curve {t : ℝ} (ht : axisPoint t ∈ F.chart.target) :
    ContDiffAt ℝ ∞ F.curve t :=
  (F.smooth_symm.contDiffAt (F.chart.open_target.mem_nhds ht)).comp t contDiff_axisPoint.contDiffAt

/-- The velocity of a curve in the web is a multiple of the tangent, and the chart sees it in
the coordinate `0` alone. -/
theorem velocity_eq {c : ℝ → E3} {w : E3} {s : ℝ} (hc : HasDerivAt c w s)
    (hK : ∀ᶠ t in 𝓝 s, c t ∈ K.carrier) (hs : c s ∈ F.chart.source) :
    w = (fderiv ℝ F.chart (c s) w 0 * ‖F.direction (c s)‖) • F.tangent (c s) := by
  have hd := (F.isDiffeoAt_chart hs).differentiableAt.hasFDerivAt.comp_hasDerivAt s hc
  have hz : ∀ k : Fin 3, k = 1 ∨ k = 2 → fderiv ℝ F.chart (c s) w k = 0 := by
    intro k hk
    have e : (fun t => F.chart (c t) k) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [hK, hc.continuousAt.preimage_mem_nhds (F.chart.open_source.mem_nhds hs)]
        with t htK hts
      rcases hk with rfl | rfl
      · exact ((F.mem_iff _ hts).1 htK).1
      · exact ((F.mem_iff _ hts).1 htK).2
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hd).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e)
  have e : fderiv ℝ F.chart (c s) w = fderiv ℝ F.chart (c s) w 0 • EuclideanSpace.single 0 1 :=
    coord_ext fun k => by fin_cases k <;> simp [hz 1 (Or.inl rfl), hz 2 (Or.inr rfl)]
  conv_lhs => rw [← F.fderiv_symm_comp hs w, e, map_smul]
  rw [tangent, unit, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (F.direction_ne hs)),
    mul_one]
  rfl

theorem coord_velocity_ne_zero {c : ℝ → E3} {w : E3} {s : ℝ} (hc : HasDerivAt c w s)
    (hK : ∀ᶠ t in 𝓝 s, c t ∈ K.carrier) (hs : c s ∈ F.chart.source) (hw : w ≠ 0) :
    fderiv ℝ F.chart (c s) w 0 ≠ 0 := fun h => hw (by
  rw [F.velocity_eq hc hK hs, h, zero_mul, zero_smul])

/-- Two frames have the same tangent line at a common point. -/
theorem exists_sign_tangent (G : EdgeFrame K) (ha : a ∈ F.chart.source) (haG : a ∈ G.chart.source)
    (haK : a ∈ K.carrier) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ G.tangent a = e • F.tangent a := by
  have ht := G.axis_mem_target haG haK
  have hd := G.hasDerivAt_curve ht
  have hK : ∀ᶠ t in 𝓝 (G.chart a 0), G.curve t ∈ K.carrier := by
    filter_upwards [G.eventually_axis_mem haG haK] with t ht using (G.curve_mem ht).2.1
  have h := F.velocity_eq hd hK (by rwa [G.curve_chart haG haK])
  rw [G.curve_chart haG haK] at h
  set r := fderiv ℝ F.chart a (G.direction a) 0 * ‖F.direction a‖ with hr
  have hT : G.tangent a = (‖G.direction a‖⁻¹ * r) • F.tangent a := by
    conv_lhs => rw [tangent, unit]
    conv_rhs => rw [← smul_smul, ← h]
  refine ⟨_, ?_, hT⟩
  have h1 := congrArg norm hT
  rw [G.norm_tangent haG, norm_smul, F.norm_tangent ha, mul_one, Real.norm_eq_abs] at h1
  exact (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 h1.symm

end EdgeFrame

/-- Frames exist at every point of an edge. -/
theorem exists_edgeFrame (K : Web) {p : E3} (hp : p ∈ K.carrier \ K.vertices) :
    ∃ F : EdgeFrame K, p ∈ F.chart.source := by
  obtain ⟨φ, hpφ, -, hs, hs', hK⟩ := K.smooth_edge p hp
  have hsp := SmoothNear.of_contDiffOn φ.open_target hs' (φ.map_source hpφ)
  set w := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1) with hw
  have hw0 : w ≠ 0 := by
    have hd : IsDiffeoAt φ.symm (φ p) := IsDiffeoAt.of_leftInverse (g := φ) hsp
      (by rw [φ.left_inv hpφ]
          exact (SmoothNear.of_contDiffOn φ.open_source hs hpφ).differentiableAt)
      (by filter_upwards [φ.open_target.mem_nhds (φ.map_source hpφ)] with y hy
            using φ.right_inv hy)
    intro h
    have := hd.bij.1 (hw ▸ h.trans (map_zero _).symm)
    simpa using congrArg (fun v : E3 => v 0) this
  obtain ⟨e, he⟩ : ∃ e : E3, cross e w ≠ 0 := by
    by_contra h
    push Not at h
    refine hw0 (coord_ext fun k => ?_)
    have h0 := congrArg (fun v : E3 => v) (h (EuclideanSpace.single 0 1))
    have h1 := congrArg (fun v : E3 => v) (h (EuclideanSpace.single 1 1))
    have a1 := congrArg (fun v : E3 => v 1) h0
    have a2 := congrArg (fun v : E3 => v 2) h0
    have a0 := congrArg (fun v : E3 => v 2) h1
    fin_cases k <;> simp [cross] at a0 a1 a2 ⊢ <;> linarith
  have hd : ∀ x ∈ φ.source, ContinuousAt
      (fun x => cross e (fderiv ℝ φ.symm (φ x) (EuclideanSpace.single 0 1))) x := fun x hx =>
    (contDiffAt_cross (n := ∞) contDiffAt_const
      ((((hs'.fderiv_of_isOpen φ.open_target (by simp)).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))).comp x
        (hs.contDiffAt (φ.open_source.mem_nhds hx))).clm_apply contDiffAt_const)).continuousAt
  let W := φ.source ∩ (fun x => cross e (fderiv ℝ φ.symm (φ x) (EuclideanSpace.single 0 1))) ⁻¹'
    {0}ᶜ ∩ K.verticesᶜ
  have hW : IsOpen W :=
    ((continuousOn_of_forall_continuousAt hd).isOpen_inter_preimage
      φ.open_source isOpen_compl_singleton).inter K.finite_vertices.isClosed.isOpen_compl
  exact ⟨{ chart := φ.restrOpen W hW
           ref := e
           smooth := hs.mono inter_subset_left
           smooth_symm := hs'.mono inter_subset_left
           mem_iff := fun x hx => hK x hx.1
           not_vertex := fun x hx => hx.2.2
           ref_ne := fun x hx => hx.2.1.2 }, hpφ, ⟨hpφ, he⟩, hp.2⟩

/-- A nearest point of the web, or the point itself for the empty web. -/
def nearest (K : Web) (x : E3) : E3 :=
  open Classical in
  if h : K.carrier.Nonempty then (K.isCompact_carrier.exists_infDist_eq_dist h x).choose else x

variable {K : Web}

theorem nearest_spec (h : K.carrier.Nonempty) (x : E3) :
    nearest K x ∈ K.carrier ∧ Metric.infDist x K.carrier = dist x (nearest K x) := by
  rw [nearest, dif_pos h]
  exact (K.isCompact_carrier.exists_infDist_eq_dist h x).choose_spec

theorem dist_nearest_le {y : E3} (hy : y ∈ K.carrier) (x : E3) :
    dist x (nearest K x) ≤ dist x y :=
  (nearest_spec ⟨y, hy⟩ x).2 ▸ Metric.infDist_le_dist_of_mem hy

theorem nearest_eq_self {a : E3} (ha : a ∈ K.carrier) : nearest K a = a := by
  have := dist_nearest_le ha a
  rw [dist_self] at this
  exact (dist_le_zero.1 this).symm

theorem tendsto_nearest {a : E3} (ha : a ∈ K.carrier) :
    Tendsto (nearest K) (𝓝 a) (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_)
    (g := fun x => 2 * dist x a) (by simpa using
      ((continuous_id.dist continuous_const).tendsto (f := fun x : E3 => dist x a) a).const_mul 2)
  calc dist (nearest K x) a ≤ dist (nearest K x) x + dist x a := dist_triangle _ _ _
    _ ≤ 2 * dist x a := by rw [dist_comm _ x]; linarith [dist_nearest_le ha x]

namespace EdgeFrame

variable (F : EdgeFrame K) {a : E3}

/-- The join of a point to its nearest point is normal to the edge. -/
theorem inner_sub_nearest_tangent (hK : K.carrier.Nonempty) {x : E3}
    (hx : nearest K x ∈ F.chart.source) :
    ⟪x - nearest K x, F.tangent (nearest K x)⟫ = 0 := by
  have hb := (nearest_spec hK x).1
  set s := F.chart (nearest K x) 0
  have hcurve : F.curve s = nearest K x := F.curve_chart hx hb
  have hderiv := ((hasDerivAt_const s x).sub
    (F.hasDerivAt_curve (F.axis_mem_target hx hb))).norm_sq
  have hmin : IsLocalMin (fun t => ‖x - F.curve t‖ ^ 2) s := by
    filter_upwards [F.eventually_axis_mem hx hb] with t ht
    simp only [hcurve]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_eq_norm] using dist_nearest_le (F.curve_mem ht).2.1 x) 2
  have h0 := hmin.hasDerivAt_eq_zero hderiv
  simp only [Pi.sub_apply, hcurve, zero_sub, inner_neg_right] at h0
  rw [tangent, unit, inner_smul_right]
  rw [show ⟪x - nearest K x, F.direction (nearest K x)⟫ = 0 by linarith, mul_zero]

/-- The map from coordinates along the edge and in the normal planes to space. -/
def normalMap (v : E3) : E3 :=
  F.curve (v 0) + v 1 • F.normal₁ (F.curve (v 0)) + v 2 • F.normal₂ (F.curve (v 0))

theorem normalMap_axisPoint (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    F.normalMap (axisPoint (F.chart a 0)) = a := by
  simp only [normalMap, axisPoint, pt_zero, pt_one, pt_two, zero_smul, add_zero]
  exact F.curve_chart ha haK

theorem smoothNear_normalMap (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    SmoothNear F.normalMap (axisPoint (F.chart a 0)) := by
  set t₀ := F.chart a 0 with ht₀
  set p₀ := axisPoint t₀ with hp₀
  have hc := fun k v => contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)
    (n := ∞) (i := k) |>.contDiffAt (x := v)
  have h0 : Tendsto (fun v : E3 => v 0) (𝓝 p₀) (𝓝 t₀) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).tendsto p₀
  have hev : ∀ᶠ v : E3 in 𝓝 p₀, axisPoint (v 0) ∈ F.chart.target :=
    h0.eventually (F.eventually_axis_mem ha haK)
  filter_upwards [hev] with v hv
  have hcv : ContDiffAt ℝ ∞ (fun w : E3 => F.curve (w 0)) v :=
    ContDiffAt.comp (f := fun w : E3 => w 0) (g := F.curve) v (F.contDiffAt_curve hv) (hc 0 v)
  have h1 : ContDiffAt ℝ ∞ (fun w : E3 => F.normal₁ (F.curve (w 0))) v :=
    ContDiffAt.comp (f := fun w : E3 => F.curve (w 0)) (g := F.normal₁) v
      (F.contDiffAt_normal₁ (F.curve_mem hv).1) hcv
  have h2 : ContDiffAt ℝ ∞ (fun w : E3 => F.normal₂ (F.curve (w 0))) v :=
    ContDiffAt.comp (f := fun w : E3 => F.curve (w 0)) (g := F.normal₂) v
      (F.contDiffAt_normal₂ (F.curve_mem hv).1) hcv
  have s1 : ContDiffAt ℝ ∞ (fun w : E3 => w 1 • F.normal₁ (F.curve (w 0))) v := (hc 1 v).smul h1
  have s2 : ContDiffAt ℝ ∞ (fun w : E3 => w 2 • F.normal₂ (F.curve (w 0))) v := (hc 2 v).smul h2
  exact (hcv.add s1).add s2

theorem isDiffeoAt_normalMap (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    IsDiffeoAt F.normalMap (axisPoint (F.chart a 0)) := by
  set t₀ := F.chart a 0 with ht₀
  set p₀ := axisPoint t₀ with hp₀
  have htgt := F.axis_mem_target ha haK
  have hGs := F.smoothNear_normalMap ha haK
  have hv0 : p₀ 0 = t₀ := rfl
  refine ⟨hGs, bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩
  have hpj : ∀ k : Fin 3, HasFDerivAt (fun w : E3 => w k)
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) p₀ := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hcu := (F.hasDerivAt_curve (t := p₀ 0) htgt).hasFDerivAt.comp p₀ (hpj 0)
  have d1 := HasFDerivAt.comp (f := fun w : E3 => F.curve (w 0)) p₀
    ((F.contDiffAt_normal₁ (F.curve_mem htgt).1).differentiableAt (by simp)).hasFDerivAt hcu
  have d2 := HasFDerivAt.comp (f := fun w : E3 => F.curve (w 0)) p₀
    ((F.contDiffAt_normal₂ (F.curve_mem htgt).1).differentiableAt (by simp)).hasFDerivAt hcu
  have hG : HasFDerivAt F.normalMap _ p₀ := (hcu.add ((hpj 1).smul d1)).add ((hpj 2).smul d2)
  rw [hG.fderiv] at hv
  have e1 : p₀ 1 = 0 := rfl
  have e2 : p₀ 2 = 0 := rfl
  simp [e1, e2, hv0] at hv
  have hh : F.curve t₀ = a := F.curve_chart ha haK
  rw [hh] at hv
  rw [show F.direction a = ‖F.direction a‖ • F.tangent a by
    simp [tangent, unit, smul_smul, norm_ne_zero_iff.2 (F.direction_ne ha)]] at hv
  have r0 := congrArg (fun w => ⟪w, F.tangent a⟫) hv
  have r1 := congrArg (fun w => ⟪w, F.normal₁ a⟫) hv
  have r2 := congrArg (fun w => ⟪w, F.normal₂ a⟫) hv
  simp [inner_add_left, inner_smul_left, real_inner_comm (F.normal₁ a) (F.tangent a),
    real_inner_comm (F.normal₂ a) (F.tangent a), real_inner_comm (F.normal₂ a) (F.normal₁ a),
    F.inner_normal₁_tangent, F.inner_normal₂_tangent, F.inner_normal₂_normal₁,
    F.norm_tangent ha, F.direction_ne ha] at r0 r1 r2
  have n1 : F.normal₁ a ≠ 0 := fun h => by simpa [h] using F.inner_normal₁_self ha
  have n2 : F.normal₂ a ≠ 0 := fun h => by simpa [h] using F.inner_normal₂_self ha
  refine coord_ext fun k => ?_
  fin_cases k
  · exact r0
  · exact r1.resolve_right n1
  · exact r2.resolve_right n2

/-- Near a point of an edge the nearest point is smooth and the join to it is normal. -/
theorem eventually_nearest (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    SmoothNear (nearest K) a ∧ ∀ᶠ x in 𝓝 a, nearest K x ∈ F.chart.source ∧
      nearest K x ∈ K.carrier ∧ ⟪x - nearest K x, F.tangent (nearest K x)⟫ = 0 := by
  set t₀ := F.chart a 0 with ht₀
  set p₀ := axisPoint t₀ with hp₀
  have htgt := F.axis_mem_target ha haK
  have hspec : ∀ x, nearest K x ∈ K.carrier := fun x => (nearest_spec ⟨a, haK⟩ x).1
  have hperp := fun x hx => F.inner_sub_nearest_tangent ⟨a, haK⟩ (x := x) hx
  have hsrc : ∀ᶠ x in 𝓝 a, nearest K x ∈ F.chart.source :=
    tendsto_nearest haK (F.chart.open_source.mem_nhds ha)
  refine ⟨?_, hsrc.mono fun x hx => ⟨hx, hspec x, hperp x hx⟩⟩
  have hc := fun k v => contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)
    (n := ∞) (i := k) |>.contDiffAt (x := v)
  obtain ⟨e, he, hp, -, hes⟩ := (F.isDiffeoAt_normalMap ha haK).exists_chart
  have hea : e p₀ = a := by rw [he, F.normalMap_axisPoint ha haK]
  have hes' : SmoothNear e.symm a := hea ▸ (hes _ (e.map_source hp)).smooth
  -- the nearest point is the foot in these coordinates
  let κ : E3 → E3 := fun x => pt (F.chart (nearest K x) 0)
    ⟪x - nearest K x, F.normal₁ (nearest K x)⟫ ⟪x - nearest K x, F.normal₂ (nearest K x)⟫
  have hκG : ∀ x, nearest K x ∈ F.chart.source → F.normalMap (κ x) = x := by
    intro x hx
    simp only [normalMap, κ, pt_zero, pt_one, pt_two, F.curve_chart hx (hspec x)]
    have := F.eq_frame hx (x - nearest K x)
    rw [hperp x hx, zero_smul, zero_add] at this
    rw [add_assoc, ← this]
    abel
  have hκt : Tendsto κ (𝓝 a) (𝓝 p₀) := by
    have hn := tendsto_nearest haK
    have hs : Tendsto (fun x => x - nearest K x) (𝓝 a) (𝓝 0) := by
      simpa using tendsto_id.sub hn
    have hch : Tendsto (fun x => F.chart (nearest K x) 0) (𝓝 a) (𝓝 t₀) :=
      (((PiLp.continuous_apply 2 _ 0).tendsto _).comp (F.chart.continuousAt ha)).comp hn
    have g1 := hs.inner (𝕜 := ℝ) ((F.contDiffAt_normal₁ ha).continuousAt.tendsto.comp hn)
    have g2 := hs.inner (𝕜 := ℝ) ((F.contDiffAt_normal₂ ha).continuousAt.tendsto.comp hn)
    simp only [inner_zero_left] at g1 g2
    have hg : ∀ k, Tendsto (fun x => ![F.chart (nearest K x) 0,
        ⟪x - nearest K x, F.normal₁ (nearest K x)⟫,
        ⟪x - nearest K x, F.normal₂ (nearest K x)⟫] k) (𝓝 a) (𝓝 (![t₀, 0, 0] k)) := by
      intro k
      fin_cases k
      · exact hch
      · exact g1
      · exact g2
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 hg)
  have hfoot : nearest K =ᶠ[𝓝 a] fun x => F.curve (e.symm x 0) := by
    filter_upwards [hsrc, hκt (e.open_source.mem_nhds hp)] with x hx hκx
    have : e.symm x = κ x := by rw [← e.left_inv hκx, he, hκG x hx]
    rw [this]
    exact (F.curve_chart hx (hspec x)).symm
  refine SmoothNear.congr ?_ hfoot
  have hev : ∀ᶠ x in 𝓝 a, axisPoint (e.symm x 0) ∈ F.chart.target := by
    have hca : ContinuousAt (fun x => axisPoint (e.symm x 0)) a :=
      contDiff_axisPoint.continuous.continuousAt.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp
          hes'.contDiffAt.continuousAt)
    refine hca.preimage_mem_nhds (F.chart.open_target.mem_nhds ?_)
    rw [← hea, e.left_inv hp]
    exact htgt
  filter_upwards [hes', hev] with x hx hxt
  exact ContDiffAt.comp (f := fun y => e.symm y 0) (g := F.curve) x (F.contDiffAt_curve hxt)
    ((hc 0 _).comp x hx)

/-- The differential of the projection at a point of an edge takes values in the tangent line,
where it is the identity. -/
theorem fderiv_nearest (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    fderiv ℝ (nearest K) a (F.tangent a) = F.tangent a ∧
      ∀ v, fderiv ℝ (nearest K) a v = ⟪fderiv ℝ (nearest K) a v, F.tangent a⟫ • F.tangent a := by
  obtain ⟨hs, -⟩ := F.eventually_nearest ha haK
  have hd := hs.differentiableAt.hasFDerivAt
  have htgt := F.axis_mem_target ha haK
  have hcu := F.hasDerivAt_curve htgt
  have hh := F.curve_chart ha haK
  constructor
  · have e : (fun t => nearest K (F.curve t)) =ᶠ[𝓝 (F.chart a 0)] F.curve := by
      filter_upwards [F.eventually_axis_mem ha haK] with t ht
        using nearest_eq_self (F.curve_mem ht).2.1
    have h1 := ((show HasFDerivAt (nearest K) _ (F.curve (F.chart a 0)) from hh.symm ▸ hd)
      |>.comp_hasDerivAt _ hcu).unique (hcu.congr_of_eventuallyEq e)
    rw [hh] at h1
    rw [tangent, unit, map_smul, h1]
  · intro v
    have hl : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have h0 : a + (0 : ℝ) • v = a := by simp
    have hc := (show HasFDerivAt (nearest K) _ (a + (0 : ℝ) • v) from h0.symm ▸ hd).comp_hasDerivAt
      (0 : ℝ) hl
    have hz : nearest K (a + (0 : ℝ) • v) = a := by rw [h0, nearest_eq_self haK]
    have hv := F.velocity_eq hc (Eventually.of_forall fun t => (nearest_spec ⟨a, haK⟩ _).1)
      (by rw [Function.comp_apply, hz]; exact ha)
    rw [Function.comp_apply, hz, h0] at hv
    rw [hv, inner_smul_left, F.inner_tangent_self ha]
    simp

end EdgeFrame

end GaugeAnalysis.WebAtlas

end
