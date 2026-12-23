/-
The domain of a gauge as a framed manifold with the trivial group.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# The domain of a gauge and framed manifolds with symmetries

The results on framed manifolds with a free action of a finite group hold on the domain of a gauge,
with the trivial group.

## Main definition

* `FurtherProofs.InstantonKnot.TrivialGroup X`: the trivial group, which acts on `X`.

## Main results

* `FurtherProofs.InstantonKnot.isTwist_trivialGroup`: its action.
* `FurtherProofs.InstantonKnot.MetricFrame.map_frameVolume_gaugeFrame`: the volume of the domain
  of a gauge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The trivial group, which acts on `X`. -/
abbrev TrivialGroup (X : Type*) := (⊥ : Subgroup (Equiv.Perm X))

theorem smul_trivialGroup {X : Type*} (g : TrivialGroup X) (x : X) : g • x = x := by
  rw [Subsingleton.elim g 1, one_smul]

/-- All functions are sections of the bundle which is twisted by the trivial group. -/
theorem isTwisted_trivialGroup {X : Type*} (f : X → ℍ[ℝ]) :
    PropertyP.IsTwisted (1 : TrivialGroup X → ℍ[ℝ]) f := fun g x => by simp [smul_trivialGroup]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The trivial group acts on framed manifolds.** -/
theorem isTwist_trivialGroup {ι : Type*} (e : ι → (x : M) → TangentSpace I x) :
    PropertyP.IsTwist e (1 : TrivialGroup M → ℍ[ℝ]) where
  contMDiff_smul g := by
    obtain rfl := Subsingleton.elim g 1
    exact contMDiff_id
  eq_one_of_smul_eq g _ _ := Subsingleton.elim g 1
  mfderiv_smul g i x := by
    obtain rfl := Subsingleton.elim g 1
    change mfderiv I I id x (e i x) = e i x
    rw [mfderiv_id]
    rfl
  norm_eq_one _ := norm_one
  mul _ _ := .inl (mul_one 1).symm

namespace MetricFrame

variable [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n) (k : T.Index)

/-- The domain of a gauge is the union of countably many compact sets. -/
theorem sigmaCompactSpace_piece [FiniteDimensional ℝ E] [SigmaCompactSpace M] :
    SigmaCompactSpace (T.piece k) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace (T.piece k) := ChartedSpace.locallyCompactSpace H _
  infer_instance

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The volume of the domain of a gauge.** -/
theorem map_frameVolume_gaugeFrame :
    (frameVolume (T.gaugeFrame k)).map Subtype.val = T.volume.restrict (T.source k) := by
  have := T.sigmaCompactSpace_piece k
  have hs : MeasurableSet (T.source k) := (T.isOpen_source k).measurableSet
  rcases isEmpty_or_nonempty (T.piece k) with h | h
  · have h1 : T.source k = ∅ := isEmpty_coe_sort.1 h
    rw [h1, Measure.restrict_empty, Measure.eq_zero_of_isEmpty (frameVolume (T.gaugeFrame k)),
      Measure.map_zero]
  · obtain ⟨j, hj, hjs, hjt, h1⟩ := exists_identification_opens (e := T.gauge k)
      (e' := T.gaugeFrame k) (T.isOpen_source k) le_rfl fun _ _ _ => rfl
    have h2 := h1.map_restrict
    have h3 : j.source = univ := hjs.trans (Subtype.coe_preimage_self _)
    rwa [h3, Measure.restrict_univ, hj, hjt, frameVolume_gauge] at h2

end MetricFrame

end FurtherProofs.InstantonKnot
