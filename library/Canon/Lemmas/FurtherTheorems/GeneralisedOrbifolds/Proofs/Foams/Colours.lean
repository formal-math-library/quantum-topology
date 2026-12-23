/-
Graphs along the dual of a triangulation with any colours.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.PartGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.LineEnd
import Canon.Lemmas.RibbonGraph.SmoothLegs

/-!
# Graphs along the dual of a triangulation with any colours

The lines and points dual to a triangulation of a bordism can have any colours in any category, if
the labels of the points fit and the marked points of the two ends have the colours of their lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isAlongDual_of_colours`.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isAlongDual_of_colours_hasSmoothCoupons`: legs that
  continue the coupons smoothly go on doing so.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
open Supplements (surfaceWithPunctures)
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {m₀ : τ.toTriangulation.Simplex 2 → C}
  {m₀' : τ'.toTriangulation.Simplex 2 → C}
  {G : CobordismGraph (S := surfaceWithPunctures S τ m₀) (S' := surfaceWithPunctures S' τ' m₀') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **The lines and points dual to a triangulation with any colours** `M` of the lines and any
fitting labels `f` of the points form a graph, whose legs continue the coupons smoothly if those of
`G` do. -/
theorem exists_isAlongDual_of_colours_hasSmoothCoupons
    (h : IsAlongDual (R := surfaceWithPunctures S τ m₀) (R' := surfaceWithPunctures S' τ' m₀') t G
      line point) (M : t.toTriangulation.Simplex 2 → V)
    (f : ∀ s, tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i)))
    {m : τ.toTriangulation.Simplex 2 → V} {m' : τ'.toTriangulation.Simplex 2 → V}
    (hm : ∀ s F, F.1 = s.1.image t.inVertex → m s = M F)
    (hm' : ∀ s F, F.1 = s.1.image t.outVertex → m' s = M F) :
    ∃ (R : CobordismGraph (S := surfaceWithPunctures S τ m)
        (S' := surfaceWithPunctures S' τ' m') W)
      (line : Fin R.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual (R := surfaceWithPunctures S τ m) (R' := surfaceWithPunctures S' τ' m') t R line
        point ∧ (∀ ρ, R.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      (∀ c, Arrow.mk (R.diagram.colouring.coupon c) = Arrow.mk (f (point c))) ∧
      (G.diagram.HasSmoothCoupons → R.diagram.HasSmoothCoupons) := by
  let K := Diagram.Restriction.whole G.diagram
  let X : Fin K.num → V := fun ρ => M (line ρ)
  have hbase : ∀ c top, K.graph.baseColour X c top =
      tensorList ((legFaces (t.sign (point c)) top).map fun i => M ((point c).face i)) := by
    obtain ⟨φ, r, -, -, -, hl, -⟩ := h
    intro c top
    obtain ⟨h1, h2⟩ := hl c top
    rw [List.filter_eq_self.2 fun _ _ => by simp] at h1
    have h3 := congrArg (List.map M) h1
    rw [List.map_map, List.map_map] at h3
    refine congrArg tensorList (Eq.trans (List.map_congr_left fun b hb => ?_) h3)
    exact if_pos (h2 b hb)
  let g (c) : K.graph.baseColour X c false ⟶ K.graph.baseColour X c true :=
    eqToHom (hbase c false) ≫ f (point c) ≫ eqToHom (hbase c true).symm
  have hin : ∀ s ρ, EndsAt G ρ W.inCollar false (dualPuncture τ s (m₀ s)) → m s = X ρ :=
    fun s ρ hρ => (hm s ⟨_, t.inVertex_mem _ s.2.1, (Finset.card_image_of_injective _
      t.strictMono_inVertex.injective).trans s.2.2⟩ rfl).trans
        (congrArg M (line_eq_of_endsAt_in h rfl hρ rfl).symm)
  have hout : ∀ s ρ, EndsAt G ρ W.outCollar true (dualPuncture τ' s (m₀' s)) → m' s = X ρ :=
    fun s ρ hρ => (hm' s ⟨_, t.outVertex_mem _ s.2.1, (Finset.card_image_of_injective _
      t.strictMono_outVertex.injective).trans s.2.2⟩ rfl).trans
        (congrArg M (line_eq_of_endsAt_out h rfl hρ rfl).symm)
  let R := partGraph G K X g (M₁ := range fun s => dualPuncture τ s (m s))
    (N₁ := range fun s => dualPuncture τ' s (m' s))
    (hM₁ := (surfaceWithPunctures S τ m).finite_marks)
    (hM₁' := (surfaceWithPunctures S τ m).injOn_pt)
    (hN₁ := (surfaceWithPunctures S' τ' m').finite_marks)
    (hN₁' := (surfaceWithPunctures S' τ' m').injOn_pt) (fun p => ⟨?_, ?_⟩) (fun p => ⟨?_, ?_⟩)
  · refine ⟨R, line, point, h, fun ρ => rfl, fun c =>
      (Arrow.mk_eq_mk_iff _ _).2 ⟨hbase c false, hbase c true, rfl⟩, fun hG c => ?_⟩
    obtain ⟨x, hx, hq⟩ := hG c
    exact ⟨x, ⟨hx.strictMono, hx.mem, hx.exists_extension⟩, hq⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨ρ, hρ⟩ := exists_endsAt_in G (p := dualPuncture τ s (m₀ s)) ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, ρ, hρ, congrArg (dualPuncture τ s) (hin s ρ hρ)⟩
  · rintro ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩
    exact ⟨s, congrArg (dualPuncture τ s) (hin s ρ hρ)⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨ρ, hρ⟩ := exists_endsAt_out G (p := dualPuncture τ' s (m₀' s)) ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, ρ, hρ, congrArg (dualPuncture τ' s) (hout s ρ hρ)⟩
  · rintro ⟨_, ⟨s, rfl⟩, ρ, hρ, rfl⟩
    exact ⟨s, congrArg (dualPuncture τ' s) (hout s ρ hρ)⟩

/-- **The lines and points dual to a triangulation with any colours** `M` of the lines and any
fitting labels `f` of the points form a graph. -/
theorem exists_isAlongDual_of_colours
    (h : IsAlongDual (R := surfaceWithPunctures S τ m₀) (R' := surfaceWithPunctures S' τ' m₀') t G
      line point) (M : t.toTriangulation.Simplex 2 → V)
    (f : ∀ s, tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i)))
    {m : τ.toTriangulation.Simplex 2 → V} {m' : τ'.toTriangulation.Simplex 2 → V}
    (hm : ∀ s F, F.1 = s.1.image t.inVertex → m s = M F)
    (hm' : ∀ s F, F.1 = s.1.image t.outVertex → m' s = M F) :
    ∃ (R : CobordismGraph (S := surfaceWithPunctures S τ m)
        (S' := surfaceWithPunctures S' τ' m') W)
      (line : Fin R.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual (R := surfaceWithPunctures S τ m) (R' := surfaceWithPunctures S' τ' m') t R line
        point ∧ (∀ ρ, R.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      ∀ c, Arrow.mk (R.diagram.colouring.coupon c) = Arrow.mk (f (point c)) :=
  let ⟨R, line, point, hR, hM, hf, _⟩ :=
    exists_isAlongDual_of_colours_hasSmoothCoupons h M f hm hm'
  ⟨R, line, point, hR, hM, hf⟩

end FurtherTheorems.GeneralisedOrbifolds

end
