/-
The cylinder over a slice with its product metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimeShift
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TrajectoryLimits

/-!
# Product metrics on cylinders over orbifolds

Each cylinder is isomorphic to the product of the line with the slice.  This has a product metric,
for which the ends begin at the times `-1` and `1`.

## Main definitions

* `FurtherProofs.Orbifold.SliceType.line N hN`: the product as a bordism.
* `FurtherProofs.Orbifold.SliceType.lineModel N hN`: the product metric.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCylinder.exists_isIsomorphism`: cylinders are isomorphic to
  the product.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (deriv_pos_of_strictMonoOn exists_timeChange)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends (ofCobordism toBordism toModel)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

namespace SliceType

variable (N : 𝒮) (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice)

/-- The product of the line with the slice `N`.  The ends begin at the times `-1` and `1`. -/
def line : Bordism (fun _ : Unit => N) fun _ : Unit => N :=
  toBordism (ofCobordism (datum N).cylinder) hN.prod (datum N).exists_time_pos

/-- The product metric. -/
def lineModel : (line N hN).Model :=
  toModel (ofCobordism (datum N).cylinder) hN.prod (datum N).exists_time_pos

end SliceType

/-- **Cylinders are isomorphic** to the product of the line with the slice. -/
theorem Bordism.IsCylinder.exists_isIsomorphism {N : 𝒮}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (h : X.IsCylinder)
    (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice) :
    ∃ j, (line N hN).IsIsomorphism X j fun _ => .refl ℝ ℍ[ℝ] := by
  obtain ⟨j, hs, ht, hj, hi, ho⟩ := h
  obtain ⟨τ, hτs, hτt, hm, hτ, hτ', h1, h2⟩ := exists_timeChange
  have h3 := ((MetricBundle.AgreesAlong.refl (datum N).bundle.toMetricBundle).prod hτ.contDiffOn
    hτ'.contDiffOn fun t ht => deriv_pos_of_strictMonoOn (hm.strictMonoOn _) hτ.contDiffOn
      hτ'.contDiffOn ht).trans hj
  refine ⟨_, eq_univ_of_forall fun x => ?_, eq_univ_of_forall fun x => ?_, h3.isPositive,
    fun _ _ _ => rfl, h3.isCovered, fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩,
      fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩⟩
  · exact ⟨⟨hτs ▸ trivial, trivial⟩, hs ▸ trivial⟩
  · exact ⟨ht ▸ trivial, hτt ▸ trivial, trivial⟩
  · have h4 : τ (p.1 + -1) = p.1 := by
      rw [h1 _ (by linarith), neg_add_cancel_right]
    exact (congrArg (fun t => j (t, p.2)) h4).trans (hi p (by linarith)).symm
  · have h4 : τ (p.1 + 1) = p.1 := by
      rw [h2 _ (by linarith), add_sub_cancel_right]
    exact (congrArg (fun t => j (t, p.2)) h4).trans (ho p (by linarith)).symm

end FurtherProofs.Orbifold
