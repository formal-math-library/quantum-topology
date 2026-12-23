/-
The class of the chain maps of placed stabilisations.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.PlacedIn

/-!
# Isomorphisms of placed stabilisations

The chain maps of the stabilisations placed in a set of the manifold are carried along by based
diffeomorphisms.  So they are a class of isomorphisms for the bends, as soon as there is one for
every bend.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPlacedIso`: the isomorphisms of stabilisations placed in a set.

## Main results

* `FurtherProofs.FloerNaturality.IsPlacedIso.push`: they are carried along.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {B : Set X.carrier}

/-- Stabilisations placed in a set are carried to stabilisations placed in its image. -/
theorem IsPlacedIn.push {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {K : StabilisationDatum D J} {ε : ℝ} {J' : D'.StructurePath} (h : IsPlacedIn B K ε D' J')
    (d : BasedDiffeomorphism X X) :
    IsPlacedIn (d.toDiffeomorph '' B) (K.push d) ε (carriedDiagram d D') J' := by
  obtain ⟨hg, hε, h, hp, c, ⟨hc, hball, hmeet, hin, hlb, hub⟩, hB⟩ := h
  have hinj : Function.Injective (d.toDiffeomorph : X.carrier → X.carrier) :=
    d.toDiffeomorph.injective
  have himg : (Manifold.chartMap d.toDiffeomorph.toHomeomorph c).symm '' Metric.closedBall 0 1 =
      d.toDiffeomorph '' (c.symm '' Metric.closedBall 0 1) := by
    rw [image_image]
    rfl
  refine ⟨hg, hε, h, hp.push, Manifold.chartMap d.toDiffeomorph.toHomeomorph c,
    ⟨Manifold.chartMap_mem_maximalAtlas (I := 𝓡 3) d.toDiffeomorph le_rfl hc,
    (Manifold.chartMap_target d.toDiffeomorph.toHomeomorph c).symm ▸ hball, ?_,
    fun q hq => himg.symm ▸ mem_image_of_mem _ (hin q hq), ?_, ?_⟩, himg.symm ▸ image_mono hB⟩
  · rw [himg]
    show _ ∩ range (d.toDiffeomorph ∘ D.inclusion) = d.toDiffeomorph ∘ D.inclusion '' _
    rw [range_comp, ← image_inter hinj, hmeet, ← image_comp]
    rfl
  · rw [himg]
    show d.toDiffeomorph '' _ \ _ = d.toDiffeomorph '' _ \ _
    rw [← image_sdiff hinj, ← image_sdiff hinj, hlb]
  · rw [himg]
    show d.toDiffeomorph '' _ \ _ = d.toDiffeomorph '' _ \ _
    rw [← image_sdiff hinj, ← image_sdiff hinj, hub]

/-- The isomorphisms, up to homotopy, of the stabilisation edges placed in the set `B`. -/
def IsPlacedIso (B : Set X.carrier) (n n' : FloerVertex X f s)
    (m : vertexComplex n ≅ vertexComplex n') : Prop :=
  ∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (h : _), n.diagram.IsAdmissibleFor Flavour.minus s ∧
    K.IsGeneralPosition s ∧ IsLongNeck K ε s J' ∧ IsPlacedIn B K ε n'.diagram J' ∧
    IsStabilisationChainMap n n' K ε J' φ ∧
    m.hom = VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h

/-- **The isomorphisms of placed stabilisations are carried along** by based diffeomorphisms. -/
theorem IsPlacedIso.push {m : vertexComplex n ≅ vertexComplex n'} (hm : IsPlacedIso B n n' m)
    {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s) :
    IsPlacedIso (d.toDiffeomorph '' B) (n.push d hs) (n'.push d hs) (pushComplexIso hs m) := by
  obtain ⟨K, ε, J', φ, h, hsa, hgen, hlong, hp, hφ, e⟩ := hm
  refine ⟨K.push d, ε, J', FloerVertex.pushHom hs φ,
    (FloerVertex.AreHomotopic.push hs h.homotopic).1,
    isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs, hgen.push hs,
    hlong.push hs, hp.push d, IsStabilisationChainMap.push hs hφ, ?_⟩
  rw [pushComplexIso, Iso.trans_hom, Iso.trans_hom, e]
  rfl

end FurtherProofs.FloerNaturality

end
