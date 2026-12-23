/-
The records of a diagram over marked surfaces as choices for the diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.Proofs.MarkedRecord
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Reading

/-!
# Records as choices

Every marked surface of a diagram and path on its symmetric product are read by a pair, and the
record of the diagram over the marked surface is the choice that the pair describes.

## Main results

* `FurtherNotions.exists_reads`: the pair.
* `FurtherNotions.isChoice_record`: the choice.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **A marked surface and a path on it are read by a pair.** -/
theorem exists_reads (Y : MarkedSurface D.Surface)
    (L : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))) :
    ∃ p : StructurePair D, Reads p Y L := by
  let A (x : D.Surface) : ℂ ≃L[ℝ] ℂ := Y.map.mfderivToContinuousLinearEquiv (by simp) x
  let B (x : distinctTuples D) : (Fin (D.genus + 1 - 1) → ℂ) ≃L[ℝ] (Fin (D.genus + 1 - 1) → ℂ) :=
    (isLocalDiffeomorph_tupleMap Y x).mfderivToContinuousLinearEquiv (by simp)
  exact ⟨(fun x => (A x).symm.toContinuousLinearMap ∘L (Complex.I • ContinuousLinearMap.id ℝ ℂ) ∘L
    (A x).toContinuousLinearMap, fun r x => (B x).symm.toContinuousLinearMap ∘L
      (show (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D.genus + 1 - 1) → ℂ from L r (tupleMap Y x)) ∘L
        (B x).toContinuousLinearMap), fun x v => (A x).apply_symm_apply _,
    fun r x v => (B x).apply_symm_apply _⟩

variable (hd : 0 < D.genus + 1 - 1) {Y : MarkedSurface D.Surface}
  (hY : Y.IsSphereFree (crossingTuples D))

/-- The records agree with the diagram up to the complex structure. -/
theorem agreeUpToStructure_self_record :
    AgreeUpToStructure D (record D hd Y hY) Y.map.toHomeomorph
      (SymmetricProductSpace.map Y.map) := by
  obtain ⟨hm, hV, hg⟩ := ((AnalyticBridge.pointed D hd).exists_pushforward_data Y.map
    Y.isOrientationPreservingOn (AnalyticBridge.data D hd)).choose_spec
  have hc : ∀ c : Circle → D.Surface, (D.inclusion ∘ Y.map.symm) ∘ (Y.map ∘ c) = D.inclusion ∘ c :=
    fun c => funext fun s => congrArg D.inclusion (Y.map.symm_apply_apply _)
  refine ⟨⟨rfl, image_id _, image_id _, funext fun x => ?_, ?_, ?_, rfl⟩, fun x => ?_, hm.symm, ?_,
    hg⟩
  · exact congrArg D.inclusion (Y.map.symm_apply_apply _)
  · exact congrArg range (funext fun i => (image_id _).trans (congrArg range (hc _).symm))
  · exact congrArg range (funext fun i => (image_id _).trans (congrArg range (hc _).symm))
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  · exact (congrArg (preimage _) hV).trans
      (preimage_image_eq _ (symmetricHomeomorph (d := D.genus + 1 - 1) Y.map).injective)

/-- **The choice of a record** is described by the pair that reads the marked surface and the
path. -/
theorem isChoice_record {L : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))}
    (hL : (recordData D hd Y).IsPath L) {p : StructurePair D} (hp : Reads p Y L) :
    IsChoice D p (record D hd Y hY) L :=
  (isChoice_iff_reads (agreeUpToStructure_self_record hd hY) hL p).2 hp

end FurtherNotions
