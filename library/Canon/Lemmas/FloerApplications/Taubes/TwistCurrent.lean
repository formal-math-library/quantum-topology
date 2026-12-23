/-
The trivial cylinder over the axis of the twist tube is a holomorphic current.
-/
import Canon.Lemmas.FloerApplications.Taubes.TwistAxis
import Canon.Lemmas.FloerApplications.Taubes.TwistCylinderFields
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.AreaTube

/-!
# The trivial cylinder in the twist tube

The cylinder over the axis is a holomorphic curve for every twist form, with one end of each sign
at the axis, and it parametrises a current from the axis to itself.

## Main results

* `FarFloer.Taubes.TwistCylinder.isCurve_cylinder`: the cylinder is a curve.
* `FarFloer.Taubes.TwistCylinder.parametrises_cylinder`: the current that it parametrises.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open SaddleCylinder (cylinder mem_interior_iff deriv_apply)
open AreaTube (origin far endPoint_origin endPoint_far)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The axis is a closed orbit of the twist forms, of period one. -/
theorem isReebOrbit_axis (c : ℝ) : IsReebOrbit (form c) SaddleTube.axis 1 := by
  refine ⟨one_pos, ?_, SaddleTube.axis_periodic, SaddleTube.axis_injOn⟩
  rw [show SaddleTube.axis = fun t => TwistTube.flow c t (SaddleTube.axis 0) from
    funext fun t => by rw [TwistModel.flow_axis, zero_add]]
  exact (TwistModel.isReebFlow_flow c).2.2 _

/-- The cylinder at small circles round its punctures. -/
theorem map_endPoint {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cylinder.map (cylinder.endPoint origin (-1) (r, t)) =
        (1 / (2 * Real.pi) * Real.log r, SaddleTube.axis t) ∧
      cylinder.map (cylinder.endPoint far 1 (r, t)) =
        (-(1 / (2 * Real.pi) * Real.log r), SaddleTube.axis t) := by
  rw [endPoint_origin, endPoint_far hr]
  constructor
  · refine (map_polar 1 hr t).trans ?_
    simp
  · refine (map_polar 1 (inv_pos.2 hr) t).trans ?_
    simp [Real.log_inv]

/-- The cylinder has a negative end at the origin and a positive one at infinity. -/
theorem isEnd_cylinder (c : ℝ) :
    cylinder.IsEnd (form c) origin (-1) (range SaddleTube.axis) 1 ∧
      cylinder.IsEnd (form c) far 1 (range SaddleTube.axis) 1 := by
  have ht := tendsto_height (k := 1) one_pos
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ ⊤, 0 < q.1 :=
    tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  refine ⟨⟨one_pos, SaddleTube.axis, 1, 0, isReebOrbit_axis c, rfl, ht.congr' ?_, fun W hW => ?_⟩,
    one_pos, SaddleTube.axis, 1, 0, isReebOrbit_axis c, rfl, ht.congr' ?_, fun W hW => ?_⟩
  · filter_upwards [hev] with q hq
    rw [show q = (q.1, q.2) from rfl, (map_endPoint hq q.2).1]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [(map_endPoint hr t).1]
    simp
  · filter_upwards [hev] with q hq
    rw [show q = (q.1, q.2) from rfl, (map_endPoint hq q.2).2]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [(map_endPoint hr t).2]
    simp

/-- The cylinder is holomorphic off its punctures. -/
theorem isHolomorphicAt_cylinder (c : ℝ) {w : ℂ} (hw : w ≠ 0) :
    cylinder.IsHolomorphicAt (form c) (str c) (w : OnePoint ℂ) := fun h => by
  obtain ⟨a, ha⟩ := SaddleCylinder.map_axis (w : OnePoint ℂ)
  rw [ha, (deriv_apply hw _).1, (deriv_apply hw _).2, (deriv_apply hw _).2]
  refine ⟨?_, fun v => ?_⟩
  · rw [(pairing_axis c a 0 _).2.2]
    simp [basisVec, mul_div_assoc]
  · erw [(pairing_axis c a 0 _).2.1, TwistTube.extDeriv_twistForm]
    simp [basisVec, SaddleTube.axis]

/-- The cylinder is immersed. -/
theorem injective_curveDeriv {x : cylinder.Domain} (hx : x ∈ cylinder.interior) :
    Function.Injective (curveDeriv cylinder x) := by
  obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  have h1 := (deriv_apply hw h).1.symm.trans (congrArg Prod.fst hh)
  have h2 := (deriv_apply hw h).2.symm.trans (congrArg Prod.snd hh)
  have h3 : h / w = 0 := Complex.ext (by simpa [Real.pi_ne_zero] using h1)
    (by simpa [basisVec, Real.pi_ne_zero] using h2)
  exact (div_eq_zero_iff.1 h3).resolve_right hw

/-- **The cylinder over the axis is a holomorphic curve.** -/
theorem isCurve_cylinder (c : ℝ) : cylinder.IsCurve (form c) (str c) := by
  refine ⟨inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, ((1 : ℂ) : OnePoint ℂ), mem_interior_iff.2 ⟨1, one_ne_zero, rfl⟩,
    fun x hx he => ?_, fun h h1 h2 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    exact (contMDiffAt_cylinderMap 1 hw).contMDiffWithinAt
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    exact isHolomorphicAt_cylinder c hw
  · induction x using OnePoint.rec with
    | infty => exact ⟨1, _, 1, (isEnd_cylinder c).2⟩
    | coe w =>
      rw [eq_zero_of_mem_punctures hx]
      exact ⟨-1, _, 1, (isEnd_cylinder c).1⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    have key : ∀ z : ℂ, cylinder.map (z : OnePoint ℂ) =
        (Real.log ‖z‖ / (2 * Real.pi), SaddleTube.axis (z.arg / (2 * Real.pi))) := fun z => by
      refine Prod.ext (SaddleCylinder.height z) (congrArg SaddleTube.axis ?_)
      rw [Nat.cast_one, one_div_mul_eq_div]
    rw [key, key] at he
    have h1 : Real.log ‖w‖ / (2 * Real.pi) = Real.log ‖(1 : ℂ)‖ / (2 * Real.pi) :=
      congrArg Prod.fst he
    have h2 : ((w.arg / (2 * Real.pi) : ℝ) : UnitAddCircle) =
        (((1 : ℂ).arg / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
      congrArg (fun q : ℝ × SolidTube => q.2.2) he
    have hp : Function.Periodic (expPoint (Real.log ‖w‖ / (2 * Real.pi))) 1 := expPoint_add_one _
    refine congrArg _ ?_
    rw [← expPoint_log hw, ← hp.lift_coe, h2, hp.lift_coe, h1, expPoint_log one_ne_zero]
  · exact (injective_iff_map_eq_zero _).1 (injective_curveDeriv
      (mem_interior_iff.2 ⟨1, one_ne_zero, rfl⟩)) h (Prod.ext h1 h2)

open Classical in
/-- The sign of an end of the cylinder. -/
def endSign (x : cylinder.Domain) : ℤˣ :=
  if x = far then 1 else -1

/-- The positive end is at infinity. -/
theorem endSign_far : endSign far = 1 :=
  if_pos rfl

/-- The negative end is at the origin. -/
theorem endSign_origin : endSign origin = -1 :=
  if_neg (OnePoint.coe_ne_infty (0 : ℂ))

/-- The punctures are the two ends. -/
theorem mem_punctures_iff {x : cylinder.Domain} :
    x ∈ cylinder.punctures ↔ x = origin ∨ x = far := by
  refine ⟨fun hx => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w => exact Or.inl (congrArg _ (eq_zero_of_mem_punctures hx))
  · rintro (rfl | rfl)
    exacts [zero_mem_punctures, infty_mem_punctures]

/-- The ends of each sign. -/
theorem mem_punctures_and_endSign_iff {x : cylinder.Domain} :
    (x ∈ cylinder.punctures ∧ endSign x = 1 ↔ x = far) ∧
      (x ∈ cylinder.punctures ∧ endSign x = -1 ↔ x = origin) := by
  have h1 : ¬ ((-1 : ℤˣ) = 1) := by decide
  have h2 : ¬ ((1 : ℤˣ) = -1) := by decide
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨hx, hs⟩
    rcases mem_punctures_iff.1 hx with rfl | rfl
    · exact absurd (endSign_origin.symm.trans hs) h1
    · rfl
  · rintro rfl
    exact ⟨infty_mem_punctures, endSign_far⟩
  · rintro ⟨hx, hs⟩
    rcases mem_punctures_iff.1 hx with rfl | rfl
    · rfl
    · exact absurd (endSign_far.symm.trans hs) h2
  · rintro rfl
    exact ⟨zero_mem_punctures, endSign_origin⟩

/-- The cylinder runs from the axis to itself. -/
theorem hasEnds_cylinder (c : ℝ) : cylinder.HasEnds (form c)
    (Finsupp.single (range SaddleTube.axis) 1) (Finsupp.single (range SaddleTube.axis) 1) := by
  refine ⟨endSign, fun _ => range SaddleTube.axis, fun _ => 1, fun x hx => ?_, ?_, ?_⟩
  · rcases mem_punctures_iff.1 hx with rfl | rfl
    · exact endSign_origin ▸ (isEnd_cylinder c).1
    · exact endSign_far ▸ (isEnd_cylinder c).2
  · rw [show ({z ∈ cylinder.punctures | endSign z = 1} : Finset _) = {far} from
      Finset.ext fun x => by
        rw [Finset.mem_filter, Finset.mem_singleton, mem_punctures_and_endSign_iff.1],
      Finset.sum_singleton]
  · rw [show ({z ∈ cylinder.punctures | endSign z = -1} : Finset _) = {origin} from
      Finset.ext fun x => by
        rw [Finset.mem_filter, Finset.mem_singleton, mem_punctures_and_endSign_iff.2],
      Finset.sum_singleton]

/-- The image of the cylinder is the line times the axis. -/
theorem image_cylinder : cylinder.image = univ ×ˢ range SaddleTube.axis := by
  ext ⟨a, y⟩
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨mem_univ _, (SaddleCylinder.map_axis x).imp fun t ht => by rw [← ht, h]⟩
  · rintro ⟨-, t, rfl⟩
    refine ⟨_, mem_interior_iff.2 ⟨polar (Real.exp (a * (2 * Real.pi))) t,
      polar_ne_zero (Real.exp_pos _), rfl⟩, ?_⟩
    refine (map_polar 1 (Real.exp_pos _) _).trans ?_
    rw [Real.log_exp]
    refine Prod.ext ?_ (congrArg SaddleTube.axis ?_) <;> simp
    field_simp

/-- The trivial cylinder over the axis, as a current. -/
abbrev cylinderCurrent : Set (ℝ × SolidTube) →₀ ℕ :=
  Finsupp.single (univ ×ˢ range SaddleTube.axis) 1

/-- **The trivial cylinder is a current** from the axis to itself. -/
theorem parametrises_cylinder (c : ℝ) : Parametrises (form c) (str c)
    (Finsupp.single (range SaddleTube.axis) 1) (Finsupp.single (range SaddleTube.axis) 1)
    cylinderCurrent fun _ => cylinder := by
  have hs : (cylinderCurrent).support = {univ ×ˢ range SaddleTube.axis} :=
    Finsupp.support_single _ one_ne_zero
  refine ⟨fun _ => isCurve_cylinder c, fun k => image_cylinder.trans
    (Finset.mem_singleton.1 (hs ▸ k.2)).symm, fun _ => Finsupp.single (range SaddleTube.axis) 1,
    fun _ => Finsupp.single (range SaddleTube.axis) 1, fun _ => hasEnds_cylinder c, ?_, ?_⟩
  all_goals
    refine ((Finset.sum_coe_sort cylinderCurrent.support fun S => cylinderCurrent S • _).trans
      ?_).symm
    rw [hs, Finset.sum_singleton, Finsupp.single_eq_same, one_smul]

end FarFloer.Taubes.TwistCylinder

end
