/-
Graphs along the dual of a triangulation have the maps of coloured systems.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.MovedSystem
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.PartGraph
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Shape
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Main

/-!
# Graphs along the dual of a triangulation and coloured systems

The tetrahedra of a triangulated bordism with any colours of the triangles form a coloured system,
which has a map in every Reshetikhin–Turaev theory.  It is the map of every ribbon graph along the
lines and points dual to the triangulation with these colours.  The marked points of the ends of
the system have halved vectors; identity cylinders compare the spaces of the surfaces.

Route: the coordinates in which a graph along the dual shows the pieces of the model do not depend
on its colours, so those of the graph with the colours of any special orbifold datum will do.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.pointGraph`: the graph with the colours of a fixed datum.
* `FurtherTheorems.GeneralisedOrbifolds.AreIdentities`: the isomorphisms of identity cylinders.
* `FurtherTheorems.GeneralisedOrbifolds.ReadsGraphs`: graphs have the maps of systems.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isGraphMap_of_isDualShape`: the map of a graph of dual
  shape.
* `FurtherTheorems.GeneralisedOrbifolds.exists_map_eq_of_moved`,
  `FurtherTheorems.GeneralisedOrbifolds.readsGraphs`: the maps under isomorphisms of identity
  cylinders.
* `FurtherTheorems.GeneralisedOrbifolds.exists_readsGraphs`: such isomorphisms.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open Supplements (surfaceWithPunctures)
open DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open FurtherNotions.DualGraph FieldTheoryResults.Orbifold.Rigidity
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The marked points with halved vectors have the rays of the dual marked points. -/
theorem sameRays_halfMarked {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (M : τ.toTriangulation.Simplex 2 → C) :
    MappingCylinder.SameRays (halfMarked S τ M).marks (surfaceWithPunctures S τ M).marks := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨s, rfl⟩
  · exact ⟨_, ⟨s, rfl⟩, rfl, rfl, rfl, 2, two_pos, (smul_inv_smul₀ two_ne_zero _).symm⟩
  · exact ⟨_, ⟨s, rfl⟩, rfl, rfl, rfl, 2⁻¹, by norm_num, rfl⟩

open RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- A track that keeps the barycentres keeps them with any colours. -/
theorem isSmoothingTrack_halfMarked {C : Type u} {S : BordismB.ExtendedSurface}
    {τ : OrderedTriangulation S.surface} {q : ℝ → S.surface.carrier → S.surface.carrier}
    (hq : IsSmoothingTrack (halfDualSurface pointDatum S τ) q)
    (M : τ.toTriangulation.Simplex 2 → C) : IsSmoothingTrack (halfMarked S τ M) q where
  continuous := hq.continuous
  bijective := hq.bijective
  eq_id := hq.eq_id
  eq_one := hq.eq_one
  apply_pt := by
    rintro _ ⟨r, rfl⟩
    exact hq.apply_pt _ ⟨r, rfl⟩
  mfderiv_eq := by
    rintro _ ⟨r, rfl⟩
    exact hq.mfderiv_eq _ ⟨r, rfl⟩
  regular := by
    rintro _ ⟨r, rfl⟩
    exact hq.regular _ ⟨r, rfl⟩

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {M₀ : τ.toTriangulation.Simplex 2 → C} {M₁ : τ'.toTriangulation.Simplex 2 → C}

/-- A graph between surfaces with dual points, with the colours of the datum of two points. -/
def pointGraph (G : CobordismGraph (S := surfaceWithPunctures S τ M₀)
      (S' := surfaceWithPunctures S' τ' M₁) W) :
    CobordismGraph (S := pointDatum.dualSurface S τ) (S' := pointDatum.dualSurface S' τ') W :=
  partGraph G (Diagram.Restriction.whole G.diagram) (fun _ => pointDatum.T) (fun _ => 0)
    (hM₁ := (pointDatum.dualSurface S τ).finite_marks)
    (hM₁' := (pointDatum.dualSurface S τ).injOn_pt)
    (hN₁ := (pointDatum.dualSurface S' τ').finite_marks)
    (hN₁' := (pointDatum.dualSurface S' τ').injOn_pt)
    (fun _ => ⟨by
      rintro ⟨s, rfl⟩
      obtain ⟨ρ, hρ⟩ := exists_endsAt_in G (p := dualPuncture τ s (M₀ s)) ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩, by
      rintro ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨s, rfl⟩⟩)
    (fun _ => ⟨by
      rintro ⟨s, rfl⟩
      obtain ⟨ρ, hρ⟩ := exists_endsAt_out G (p := dualPuncture τ' s (M₁ s)) ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩, by
      rintro ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨s, rfl⟩⟩)

end Colours

section Read

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The isomorphisms `Θ` between the spaces of surfaces whose marked points have halved and whole
vectors are **given by identity cylinders**. -/
def AreIdentities (Z : RTTheory k θ r) (Θ : ∀ (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) (M : τ.toTriangulation.Simplex 2 → C),
      Z.obj (halfMarked S τ M) ≅ Z.obj (surfaceWithPunctures S τ M)) : Prop :=
  ∀ S τ M, ∀ A : DecoratedCobordism (halfMarked S τ M) (surfaceWithPunctures S τ M),
    DecoratedCobordism.IsMappingCylinder (S := halfMarked S τ M)
      (S' := surfaceWithPunctures S τ M) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A →
        Z.map A = (Θ S τ M).hom

/-- The isomorphisms `Θ` of the spaces of surfaces with halved vectors **read graphs as systems**: a
graph along the dual of a triangulation has the map of the coloured system. -/
def ReadsGraphs (Z : RTTheory k θ r) (Θ : ∀ (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) (M : τ.toTriangulation.Simplex 2 → C),
      Z.obj (halfMarked S τ M) ≅ Z.obj (surfaceWithPunctures S τ M)) : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
    (t : BordismTriangulation W τ τ') {M : t.toTriangulation.Simplex 2 → C}
    {M₀ : τ.toTriangulation.Simplex 2 → C} {M₁ : τ'.toTriangulation.Simplex 2 → C}
    (_ : ∀ F G, F.1 = G.1.image t.inVertex → M F = M₀ G)
    (_ : ∀ F G, F.1 = G.1.image t.outVertex → M F = M₁ G) (c : Coupons t M)
    (G : CobordismGraph (S := surfaceWithPunctures S τ M₀)
      (S' := surfaceWithPunctures S' τ' M₁) W)
    (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (n : ℤ),
    IsAlongDual (R := surfaceWithPunctures S τ M₀) (R' := surfaceWithPunctures S' τ' M₁)
      t G line point → (∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) →
    (∀ p a, point p = orbifoldTet t a →
      Arrow.mk (G.diagram.colouring.coupon p) = Arrow.mk (c a)) →
    ∃ g, (facesData t M c).IsGraphMap (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁)
        Z.map n g ∧
      Z.map (⟨W, G, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
        (surfaceWithPunctures S' τ' M₁)) = (Θ S τ M₀).inv ≫ g ≫ (Θ S' τ' M₁).hom

end Read

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {S S' : BordismB.ExtendedSurface}
  {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {t : BordismTriangulation W τ τ'}
  {M : t.toTriangulation.Simplex 2 → C} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C}
  {G : CobordismGraph (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **A graph of dual shape has the map of its coloured system**: a graph with the same figure
between surfaces with halved vectors does. -/
theorem exists_isGraphMap_of_isDualShape (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → M f = M₀ r)
    (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → M f = M₁ r) (c : Coupons t M)
    (hs : IsDualShape t (pointGraph G) line point)
    (hline : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ))
    (hpoint : ∀ p a, point p = orbifoldTet t a →
      Arrow.mk (G.diagram.colouring.coupon p) = Arrow.mk (c a)) (n : ℤ) :
    ∃ G₀ : CobordismGraph (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) W,
      G.figure = G₀.figure ∧ (facesData t M c).IsGraphMap (S := halfMarked S τ M₀)
        (S' := halfMarked S' τ' M₁) Z.map n
          (Z.map (⟨W, G₀, n⟩ : DecoratedCobordism (halfMarked S τ M₀) (halfMarked S' τ' M₁))) := by
  obtain ⟨e, hB, q, q', κ, γ, f, v, ⟨hq, hq', hin, hout, hleg⟩, hsew, hcol, hshown, hreg,
    hcross⟩ := hasRegularCoordinates hs
  have hd : HasDualLegs G line point := ⟨hs.hasDualLegs.annular_eq_false, hs.hasDualLegs.legs⟩
  have hG : IsShownBy G line point ((orbifoldSystem t).map e hB).chart κ γ f v :=
    { hshown with
      coupon := hshown.coupon
      shown := hshown.shown }
  exact exists_isGraphMap_of_isShownBy Z hθ hr hd (facesData t M c)
    (fun a => (hline _).trans (congrArg M (line.apply_symm_apply _)))
    (fun p => hpoint p _ ((orbifoldTet t).apply_symm_apply _).symm)
    (hfin := (halfMarked S τ M₀).finite_marks) (hinj := (halfMarked S τ M₀).injOn_pt)
    (sameRays_halfMarked S τ M₀).symm
    (hfin' := (halfMarked S' τ' M₁).finite_marks) (hinj' := (halfMarked S' τ' M₁).injOn_pt)
    (sameRays_halfMarked S' τ' M₁).symm (isSmoothingTrack_halfMarked hq M₀)
    (isSmoothingTrack_halfMarked hq' M₁) hin hout
    ((hasSmoothEnds_facesData t h₀ h₁ c).marksMatch.map_of_legFrame_eq e hB hleg) hsew hcol hG hreg
    hcross n

/-- **A graph of the shape dual to a moved triangulation** has the map of the coloured system of the
triangulation, under the isomorphisms of identity cylinders. -/
theorem exists_map_eq_of_moved (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {Θ} (hΘ : AreIdentities Z Θ) {φ} (hφ : IsMove t φ)
    (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → M f = M₀ r)
    (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → M f = M₁ r) (c : Coupons t M)
    (hs : IsDualShape (moved t hφ) (pointGraph G) line point)
    (hline : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ))
    (hpoint : ∀ p a, point p = orbifoldTet t a →
      Arrow.mk (G.diagram.colouring.coupon p) = Arrow.mk (c a)) (n : ℤ) :
    ∃ g, (facesData t M c).IsGraphMap (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁)
        Z.map n g ∧
      Z.map (⟨W, G, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
        (surfaceWithPunctures S' τ' M₁)) = (Θ S τ M₀).inv ≫ g ≫ (Θ S' τ' M₁).hom := by
  obtain ⟨c₁, hc₁⟩ := exists_movedCoupons hφ c
  obtain ⟨G₀, hfig, hmap⟩ := exists_isGraphMap_of_isDualShape (t := moved t hφ) Z hθ hr h₀ h₁ c₁ hs
    hline (fun p a hp => (hpoint p (movedTet hφ a)
      (hp.trans (orbifoldTet_movedTet hφ a).symm)).trans (hc₁ a).symm) n
  exact ⟨_, isGraphMap_of_moved Z.isGraphTQFT.1 hφ h₀ h₁ hc₁ hmap,
    map_eq_comp_of_figure_eq Z.isGraphTQFT.1 (R := halfMarked S τ M₀) (R' := halfMarked S' τ' M₁)
      (hfin := (surfaceWithPunctures S τ M₀).finite_marks)
      (hinj := (surfaceWithPunctures S τ M₀).injOn_pt)
      (hfin' := (surfaceWithPunctures S' τ' M₁).finite_marks)
      (hinj' := (surfaceWithPunctures S' τ' M₁).injOn_pt) (sameRays_halfMarked S τ M₀)
      (sameRays_halfMarked S' τ' M₁) (hΘ S τ M₀) (hΘ S' τ' M₁) hfig.symm n⟩

/-- **Graphs along the dual of a triangulation have the maps of coloured systems**, under the
isomorphisms of identity cylinders. -/
theorem readsGraphs (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {Θ} (hΘ : AreIdentities Z Θ) : ReadsGraphs Z Θ := by
  intro S S' τ τ' W t M M₀ M₁ h₀ h₁ c G line point n hG hline hpoint
  obtain ⟨φ, hφ, hs⟩ := exists_isDualShape (G := pointGraph G) line point (fun _ => rfl) hG
  exact exists_map_eq_of_moved Z hθ hr hΘ hφ h₀ h₁ c hs hline hpoint n

/-- **Isomorphisms that read graphs as systems** exist. -/
theorem exists_readsGraphs (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) : ∃ Θ, AreIdentities Z Θ ∧ ReadsGraphs Z Θ := by
  choose Θ hΘ using fun (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (M : τ.toTriangulation.Simplex 2 → C) => exists_rayEquiv Z.isGraphTQFT.1
      (S := halfMarked S τ M) (surfaceWithPunctures S τ M).finite_marks
      (surfaceWithPunctures S τ M).injOn_pt (sameRays_halfMarked S τ M)
  exact ⟨Θ, hΘ, readsGraphs Z hθ hr hΘ⟩

end Map

end FurtherTheorems.GeneralisedOrbifolds

end
