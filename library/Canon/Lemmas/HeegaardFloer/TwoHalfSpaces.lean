/-
A source and a sink on two half spaces.
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A source and a sink on two half spaces

On the open set `x₀ ≠ 0` of `ℝ³` the field is linear about `-e₀` on the side `x₀ < 0`, with a
source there, and about `e₀` on the other side, with a sink there.  The two zeros lie in different
components.

## Main definitions

* `HeegaardFloer.TwoHalfSpaces.space`, `HeegaardFloer.TwoHalfSpaces.field`: the space and the
  field.
* `HeegaardFloer.TwoHalfSpaces.level`: a function increasing along the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

namespace HeegaardFloer

namespace TwoHalfSpaces

/-- The space `ℝ³`. -/
abbrev V : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The two half spaces. -/
def space : Opens V :=
  ⟨{x | x 0 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩

/-- The sign of the side of a point. -/
def side (x : V) : ℝ :=
  if x 0 < 0 then -1 else 1

/-- The zero on the side of sign `s`. -/
def centre (s : ℝ) : V :=
  EuclideanSpace.single 0 s

/-- The field on the two half spaces: `x + e₀` below, `-(x - e₀)` above. -/
def field (q : space) : TangentSpace (𝓡 3) q :=
  (-side q.1) • (q.1 - centre (side q.1))

/-- A function increasing along the field: negative at the source and positive at the sink. -/
def level (q : space) : ℝ :=
  side q.1 - side q.1 * ‖q.1 - centre (side q.1)‖ ^ 2

/-- The source. -/
def source : space :=
  ⟨centre (-1), by simp [space, centre]⟩

/-- The sink. -/
def sink : space :=
  ⟨centre 1, by simp [space, centre]⟩

/-- The side of the source is negative. -/
theorem side_source : side source.1 = -1 := by simp [side, source, centre]

/-- The side of the sink is positive. -/
theorem side_sink : side sink.1 = 1 := by simp [side, sink, centre]

/-- The side is constant near a point of the space. -/
theorem eventually_side_eq (q : space) : ∀ᶠ x in 𝓝 q.1, side x = side q.1 := by
  rcases lt_or_gt_of_ne (show q.1 0 ≠ 0 from q.2) with h | h
  · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : V => x 0) continuous_const
      ).mem_nhds h] with x hx
    simp [side, show x 0 < 0 from hx, h]
  · filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 0)
      ).mem_nhds h] with x hx
    simp [side, not_lt.2 (le_of_lt (show 0 < x 0 from hx)), not_lt.2 h.le]

/-- The side squares to one. -/
theorem side_mul_side (x : V) : side x * side x = 1 := by
  unfold side
  split_ifs <;> norm_num

/-- The field vanishes at the source and at the sink only. -/
theorem field_eq_zero_iff (q : space) : field q = 0 ↔ q = source ∨ q = sink := by
  constructor
  · intro h
    have h' : q.1 = centre (side q.1) := by
      rcases smul_eq_zero.1 (show (-side q.1) • (q.1 - centre (side q.1)) = (0 : V) from h) with
        e | e
      · have := side_mul_side q.1
        rw [neg_eq_zero.1 e] at this
        norm_num at this
      · exact sub_eq_zero.1 e
    by_cases hlt : q.1 0 < 0
    · exact Or.inl (Subtype.ext (by rw [h']; simp [side, hlt, source]))
    · exact Or.inr (Subtype.ext (by rw [h']; simp [side, hlt, sink]))
  · rintro (rfl | rfl)
    · show (-side source.1) • (source.1 - centre (side source.1)) = (0 : V)
      rw [side_source]
      simp [source]
    · show (-side sink.1) • (sink.1 - centre (side sink.1)) = (0 : V)
      rw [side_sink]
      simp [sink]

/-- The inclusion has derivative the identity. -/
theorem hasMFDerivAt_val (q : space) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (ContinuousLinearMap.id ℝ V) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt V q).open_target.mem_nhds (mem_chart_target V q)] with x hx
  have h : ((chartAt V q) ((chartAt V q).symm x) : V) = x := (chartAt V q).right_inv hx
  exact h

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, field q⟩ : TangentBundle (𝓡 3) space)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun q : space => (-side p.1) • (q.1 - centre (side p.1))) p :=
    ((contDiff_id.sub contDiff_const).const_smul (-side p.1)).contMDiff.comp
      contMDiff_subtype_val p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_side_eq p),
    (chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hq hqs
  have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
    TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs]
  show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (field q)) = _
  rw [(hasMFDerivAt_val q).mfderiv]
  show (-side q.1) • (q.1 - centre (side q.1)) = (-side p.1) • (q.1 - centre (side p.1))
  rw [hq]

/-- The level is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ level := by
  intro p
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun q : space => side p.1 - side p.1 * ‖q.1 - centre (side p.1)‖ ^ 2) p :=
    (contDiff_const.sub (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contMDiff.comp contMDiff_subtype_val p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_side_eq p)] with q hq
  rw [level, hq]

/-- The level increases along the field away from its zeros. -/
theorem level_increases (q : space) (hq : field q ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) level q (field q)) := by
  set s := side q.1 with hs
  set d : V := q.1 - centre s with hd
  have hG : HasFDerivAt (fun x : V => s - s * ‖x - centre s‖ ^ 2)
      (-(s • (2 • innerSL ℝ d))) q.1 := by
    simpa [hd, map_sub] using ((((hasFDerivAt_id q.1).sub_const (centre s)).norm_sq).const_mul s).const_sub s
  have he : level =ᶠ[𝓝 q] (fun x : V => s - s * ‖x - centre s‖ ^ 2) ∘ Subtype.val := by
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (eventually_side_eq q)] with x hx
    simp only [level, hx, Function.comp_apply, hs]
  rw [((hG.hasMFDerivAt.comp q (hasMFDerivAt_val q)).congr_of_eventuallyEq
    he).mfderiv]
  have hd0 : d ≠ 0 := fun h0 => hq (show (-s) • d = (0 : V) by rw [h0, smul_zero])
  show 0 < (-(s • (2 • innerSL ℝ d))) ((-s) • d)
  have key : (-(s • (2 • innerSL ℝ d))) ((-s) • d) = 2 * (s * s) * inner ℝ d d := by
    simp [inner_smul_right]
    ring
  rw [key, hs, side_mul_side]
  have := real_inner_self_pos.2 hd0
  linarith

/-- A chart centred at a zero, on its side, in which the field is linear. -/
theorem exists_chart {p : space} {s : ℝ} (hp : p.1 = centre s) (hside : side p.1 = s) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ space, p ∈ e.source ∧ e p = 0 ∧
      (∀ q ∈ e.source, (show V from mfderiv (𝓡 3) (𝓡 3) e q (field q)) = (-s) • e q) ∧
      (∀ q : space, q ∈ e.source ↔ side q.1 = s) ∧
      Metric.closedBall 0 (1 / 2) ⊆ e.target := by
  have hne : Nonempty space := ⟨p⟩
  set t : Set space := {q | side q.1 = s} with ht
  have hto : IsOpen t := isOpen_iff_mem_nhds.2 fun q (hq : side q.1 = s) => by
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (eventually_side_eq q)] with x hx
    exact hx.trans hq
  set e := ((space.openPartialHomeomorphSubtypeCoe hne).trans
    (Homeomorph.addRight (-centre s)).toOpenPartialHomeomorph).restr t with he
  have hsrc : e.source = t := by simp [he, hto.interior_eq]
  have hfun : ∀ q : space, e q = q.1 + -centre s := fun _ => rfl
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.add contDiff_const).contMDiff.comp
      contMDiff_subtype_val).contMDiffOn.congr fun q _ => hfun q
  · intro x hx
    have hz : ∀ y ∈ e.target, ((e.symm y : space) : V) = y + centre s := fun y hy => by
      have h := e.right_inv hy
      rw [hfun, ← eq_sub_iff_add_eq] at h
      rw [h, sub_neg_eq_add]
    rw [contMDiffWithinAt_iff_target]
    refine ⟨(e.continuousAt_symm hx).continuousWithinAt, ?_⟩
    exact (((contDiff_id.add contDiff_const).contMDiff (x := x)).contMDiffWithinAt).congr hz
      (hz x hx)
  · rw [hsrc]
    exact hside
  · rw [hfun, hp, add_neg_cancel]
  · intro q hq
    rw [hsrc] at hq
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun q : space => q.1 + -centre s) q
        (ContinuousLinearMap.id ℝ V) :=
      ((hasFDerivAt_id q.1).add_const (-centre s)).hasMFDerivAt.comp q
        (hasMFDerivAt_val q)
    rw [show (e : space → V) = fun q => q.1 + -centre s from funext hfun, h1.mfderiv]
    show (-side q.1) • (q.1 - centre (side q.1)) = (-s) • (q.1 + -centre s)
    rw [show side q.1 = s from hq, sub_eq_add_neg]
  · intro q
    rw [hsrc]
    rfl
  · intro y hy
    have hy0 : |y 0| ≤ 1 / 2 := by
      have h := PiLp.norm_apply_le (x := y) 0
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (Real.norm_eq_abs _ ▸ h).trans hy
    have hyabs := abs_le.1 hy0
    have hc : (y + centre s) 0 = y 0 + s := by simp [centre]
    have hs' : s = -1 ∨ s = 1 := by
      rw [← hside, side]
      split_ifs <;> simp
    have hmem : y + centre s ∈ space ∧ side (y + centre s) = s := by
      rcases hs' with rfl | rfl
      · exact ⟨by show _ ≠ _; rw [hc]; linarith,
          by unfold side; rw [hc, if_pos (by linarith)]⟩
      · exact ⟨by show _ ≠ _; rw [hc]; linarith,
          by unfold side; rw [hc, if_neg (by linarith)]⟩
    have := e.map_source (x := (⟨y + centre s, hmem.1⟩ : space)) (by rw [hsrc]; exact hmem.2)
    rwa [hfun, add_neg_cancel_right] at this

/-- The constant curve at the source is a trajectory. -/
theorem isMIntegralCurve_source : IsMIntegralCurve (fun _ : ℝ => source) field := fun t => by
  have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) source t
  refine h.congr_mfderiv ?_
  rw [show field ((fun _ : ℝ => source) t) = 0 from (field_eq_zero_iff source).2 (Or.inl rfl)]
  exact (ContinuousLinearMap.smulRight_zero _).symm

/-- A constant field without zeros, a relative field of the space. -/
def axisField (q : space) : TangentSpace (𝓡 3) q :=
  (EuclideanSpace.single 0 1 : V)

/-- The constant field is a relative field. -/
theorem isRelativeVectorField_axisField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) axisField := by
  refine ⟨?_, fun q h => ?_, fun q hq => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    refine (continuousAt_const (y := (EuclideanSpace.single 0 1 : V))).congr ?_
    filter_upwards [(chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hqs
    have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
      TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs]
    show _ = (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (axisField q))
    rw [(hasMFDerivAt_val q).mfderiv]
    rfl
  · have h' := congrArg (fun v : V => v 0) (show (EuclideanSpace.single 0 1 : V) = 0 from h)
    simp at h'
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

end TwoHalfSpaces

end HeegaardFloer
