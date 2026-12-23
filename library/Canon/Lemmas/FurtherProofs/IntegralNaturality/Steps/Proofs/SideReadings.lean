/-
Functors of steps whose objects are read through the diagrams of vertices.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.ReadBends

/-!
# Functors of steps read through vertices

Choose a vertex over each side of a based manifold. Let the objects of a functor of steps be read
through the diagrams of these vertices, so that diffeomorphisms act along themselves and bends
belong to stabilisations. Then the functor is read in the theory of bends.

## Main definitions

* `FurtherProofs.IntegralNaturality.sideReading`: the reading of the functor.
-/

noncomputable section

open CategoryTheory Set Metric Canon FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {M : ModelTheory bodyPairs C}

section Vertices

variable {a b : FloerVertex X f s} {δ : BasedDiffeomorphism X X}

/-- A diffeomorphism from one side to another carries the lower handlebodies along. -/
theorem image_lowerBody_of_side (h : δ.toDiffeomorph '' a.side.carrier = b.side.carrier) :
    δ.toDiffeomorph '' a.diagram.lowerBody = b.diagram.lowerBody := by
  rw [← closure_side, ← closure_side, ← h]
  exact δ.toDiffeomorph.toHomeomorph.image_closure _

/-- The basepoint of the vertices is fixed. -/
theorem inclusion_basepoint_eq (a b : FloerVertex X f s) (δ : BasedDiffeomorphism X X) :
    b.diagram.inclusion b.diagram.basepoint = δ (a.diagram.inclusion a.diagram.basepoint) := by
  rw [b.inclusion_basepoint, a.inclusion_basepoint]
  exact δ.map_basepoint.symm

end Vertices

/-- **A functor of steps** whose objects are read through vertices over the sides, read in the
theory of bends. -/
def sideReading {S : SideFunctor X C}
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    (a : BasedSide X → FloerVertex X f s) (ha : ∀ U, (a U).side = U) (r : ∀ U, VertexReading (a U))
    (R : ∀ U, DiagramReading M s (a U).diagram (S.obj U))
    (hc : ∀ {U V} (δ : BasedDiffeomorphism X X) (hδ : δ.IsIsotopicToId)
      (h : δ.toDiffeomorph '' U.carrier = V.carrier), (R U).IsAlong (R V) δ (S.carry δ hδ h).hom)
    (hb : ∀ {U V} {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V}, S.IsBend ψ φ →
      IsBendMap (R U) (R V) (ψ.symm '' closedBall 0 128) φ.hom) :
    SideReading S M.toBendTheory :=
  have hl : ∀ {U V : BasedSide X} {δ : BasedDiffeomorphism X X},
      δ.toDiffeomorph '' U.carrier = V.carrier →
        δ.toDiffeomorph '' (a U).diagram.lowerBody = (a V).diagram.lowerBody := fun {U V δ} h =>
    image_lowerBody_of_side (by rw [ha, ha, h])
  have hm : ∀ {U V : BasedSide X} (δ : BasedDiffeomorphism X X), δ.IsIsotopicToId →
      δ.toDiffeomorph '' U.carrier = V.carrier → ∀ g : Diffeo (r U).surface (r V).surface,
        (∀ x, (r V).incl (g x) = δ ((r U).incl x)) → BodyPair.move g (r U).pair = (r V).pair :=
    fun {U V} δ hδ h g hg => (r U).isDiagramPair.move_eq (r V).isDiagramPair (hne _) (hne _)
      (pushesForward_of_isIsotopicToId hδ s) (hl h) (inclusion_basepoint_eq _ _ δ) hg
  { surface := fun V => (r V).surface
    incl := fun V => (r V).incl
    isSmoothEmbedding := fun V =>
      have hc := (a V).diagram.isDiagram.complexStructure
      have := SmoothEmbedding.isManifold_real (a V).diagram.Surface
      have := (FloerTheory.GradingDefect.isOfType_surface (a V).diagram).compactSpace
      isSmoothEmbedding_comp_diffeomorph (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
        hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv) (r V).chart.symm
    range_incl := fun V => by
      refine ((r V).chart.symm.toHomeomorph.surjective.range_comp _).trans ?_
      rw [range_inclusion_eq_frontier, ha]
    incl_point := fun V => by
      rw [← (r V).isDiagramPair.isReadOn.map_point, VertexReading.incl_chart]
      exact (a V).inclusion_basepoint
    pair := fun V => (r V).pair
    lower_pair := fun V h => by
      have e : closure V.carrier = (a V).diagram.lowerBody := by rw [← closure_side, ha]
      exact ((r V).isDiagramPair.lower_eq (r V).incl_chart fun x => e ▸ h x).trans
        (dyingLoops_congr e.symm _ _)
    upper_pair := fun V h => by
      have e : V.carrierᶜ = (a V).diagram.upperBody := by rw [← compl_side, ha]
      exact ((r V).isDiagramPair.upper_eq (r V).incl_chart fun x => e ▸ h x).trans
        (dyingLoops_congr e.symm _ _)
    hom := fun V => (R V).homAll (r V).isDiagramPair
    mono_hom := fun V => (R V).mono_homAll _
    exists_diffeo := fun δ h => (r _).isDiagramPair.exists_diffeo (r _).isDiagramPair (hl h)
      (inclusion_basepoint_eq _ _ δ)
    move_pair := hm
    carry_hom := fun {U V} δ hδ h g hg => by
      have h2 := hm δ hδ h g hg ▸ (r U).isDiagramPair.map g
      refine ((hc δ hδ h).comp_homAll h2 (r V).isDiagramPair (funext fun y => ?_)).trans
        ((R U).homAll_map g _ (hm δ hδ h g hg) h2).symm
      have h3 := hg (g.symm y)
      rwa [show g (g.symm y) = y from g.toDiffeomorph.apply_symm_apply y] at h3
    exists_bend := fun {U V ψ φ} hψ _ hφ => by
      have h := (hb hφ).exists_bend hne (r U) (r V) (by rwa [ha, ha])
      rwa [ha] at h }

end FurtherProofs.IntegralNaturality

end
