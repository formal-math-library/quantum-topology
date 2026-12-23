/-
The classes of the link without components in the two skein modules.
-/
import Canon.Lemmas.Links2.Proofs.BHMV.SpanSpace
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.LowCollar
import Canon.Published2.EmptySkein

/-!
# The empty skein

The isomorphism of the skein modules of the proofs and the official ones takes the class of the link
without components to the official empty skein.  For the handlebody of the proofs about the sphere
with four punctures this class is their vacuum.

## Main results

* `Published2.Links.SkeinModule.moduleEquiv_emptyLink`: any oriented three-manifold.
* `Published2.Links.SkeinModule.moduleEquiv_handlebodyVacuum`: the handlebody.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinModule

/-- The class of the link without components is the official empty skein. -/
theorem moduleEquiv_emptyLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (R : Type*) [CommRing R] (A : Rˣ) :
    moduleEquiv o hE R A (Canon.SkeinModule.mk o.toOther R A (Canon.FramedLink.emptyLink I M)) =
      emptySkein o R A := by
  refine moduleEquiv_mk o hE R A _ ∅ ((LinkClass.linkClassEquiv_mk o hE ?_).trans
    BHMV.thickens_empty.linkClass_eq)
  rintro _ ⟨p, hp, rfl⟩
  simp [Canon.FramedLink.support, Canon.FramedLink.emptyLink] at hp

/-- The vacuum of the handlebody is the official empty skein. -/
theorem moduleEquiv_handlebodyVacuum (R : Type*) [CommRing R] (A : Rˣ) :
    moduleEquiv (.ofOther Canon.PlatModel.upperOrientation) finrank_euclideanSpace_fin R A
        (Canon.PlatModel.handlebodyVacuum R A) =
      emptySkein (.ofOther Canon.PlatModel.upperOrientation) R A :=
  moduleEquiv_emptyLink _ _ R A

end Published2.Links.SkeinModule
