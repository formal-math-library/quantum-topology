/-
Forms on the late slices of an end as forms on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.WedgeForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge

/-!
# Forms on the late slices of an end

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  A form on the connections over the slice of the cylinder at the time zero is then one on
the connections over a late slice of the end.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eventually_comap_leftSection_endNeck`: forms
  which see a compact set.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.comap_sliceForm_endNeck`: forms on the
  slices.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_nonpos)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (k : κ)

/-- **Forms which see a compact set** are the same on the manifold as the left half of the neck. -/
theorem eventually_comap_leftSection_endNeck {i : ℕ} {Ω : SectionForm M FormSpace i} {K : Set M}
    (hK : IsCompact K) (hΩ : Ω.SeesOnly K) : ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r,
      Ω.comap ((W.endNeck k hr).leftSection FormSpace) = Ω := by
  obtain ⟨c, hc⟩ := hK.bddAbove_image
    (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous.continuousOn
  filter_upwards [eventually_ge_atTop c] with r hcr hr
  refine funext fun A => AlternatingMap.ext fun a => (W.endNeck k hr).comap_leftSection_eq hΩ
    (fun x hx => ?_) (fun x _ => rfl) fun m x _ => rfl
  exact (hc (mem_image_of_mem _ hx)).trans (by linarith)

/-- **Forms on the slice** of the cylinder at the time zero are those on a late slice of the end. -/
theorem comap_sliceForm_endNeck {r : ℝ} (hr : 0 < r) {i : ℕ}
    (Ψ : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) i) :
    (Ψ.comap (sliceForm (id : ℝ × (N k).Slice → _) 0)).comap
        ((W.endNeck k hr).swap.leftSection FormSpace) =
      Ψ.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3))) := by
  have h1 (A : M → FormSpace) :
      sliceForm id 0 ((W.endNeck k hr).swap.leftSection FormSpace A) =
        sliceForm (W.endAt k).map (ε k * (2 * r + 3)) A := funext fun y => by
    refine congrArg (tailForm 3 ℍ[ℝ]) (((W.endNeck k hr).swap.leftSection_apply A
      (x := (0, y)) ?_).trans (congrArg (fun t => A ((W.endAt k).map (t, y))) (zero_add _)))
    show lateTime (2 + -ε k * 0) ≤ r + 1
    exact (lateTime_nonpos (by simp)).trans (by linarith)
  refine funext fun A => AlternatingMap.ext fun a => ?_
  show Ψ (sliceForm id 0 ((W.endNeck k hr).swap.leftSection FormSpace A)) (fun m =>
    sliceForm id 0 ((W.endNeck k hr).swap.leftSection FormSpace (a m))) = _
  simp only [h1]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
