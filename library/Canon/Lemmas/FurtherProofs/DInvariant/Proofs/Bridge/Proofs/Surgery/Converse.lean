import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.SurgeryIsotopy

/-!
# Surgery on framed links and surgery presentations

A manifold presented by a framed link `F` of period one is the result of surgery on the
integer-framed link `Knot.IntFramedLink.ofPeriodOne F e` in the sphere. Conversely, as every
framed link of the sphere is isotopic to one of these, every one has a result of surgery, and all
its results of surgery are orientation-preservingly homeomorphic to presented manifolds.

## Main results

* `FurtherProofs.DInvariant.Knot.IntFramedLink.IsotopicB.symm`.
* `FurtherProofs.DInvariant.Canon.SpatialFramedLink.IsSurgeryPresentation.isSurgery_ofPeriodOne`.
-/

noncomputable section

open scoped Manifold ContDiff

open Metric Real

namespace FurtherProofs.DInvariant.Knot.IntFramedLink

open _root_.Knot

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (IsSphereOrSpace I M)] {m n : ℕ}

/-- Isotopy of unordered unoriented framed links is symmetric. -/
theorem IsotopicB.symm {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨e, ε, hiso, hfr⟩ := h
  refine ⟨e.symm, fun k => ε (e.symm k), ?_,
    fun k => by rw [hfr (e.symm k), e.apply_symm_apply]⟩
  have h1 := (hiso.symm.sublink e.symm.toEmbedding).reorient fun k => ε (e.symm k)
  convert h1 using 1
  ext k t
  simp [Link.flip_flip]

end FurtherProofs.DInvariant.Knot.IntFramedLink

namespace FurtherProofs.DInvariant.Canon.SpatialFramedLink

open _root_.Canon

open FurtherProofs.DInvariant

/-- A manifold presented by a framed link is the result of surgery on its integer-framed link in
the sphere. -/
theorem IsSurgeryPresentation.isSurgery_ofPeriodOne {n : ℕ} {F : SpatialFramedLink} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {o : ManifoldOrientation (𝓡 3) M} (h : F.IsSurgeryPresentation o)
    (e : Fin n ≃ Fin F.numComponents) :
    Kirby.IsSurgery (Knot.IntFramedLink.ofPeriodOne F e).toSphere M
      (Manifold.Orientation.ofOther o) := by
  obtain ⟨G, hG, hI⟩ := h
  exact Kirby.IsSurgery.of_isotopicB (Kirby.isSurgery_of_isIntegralSurgery hI (Equiv.refl _))
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e (Equiv.refl _)).1 hG).symm

end FurtherProofs.DInvariant.Canon.SpatialFramedLink
