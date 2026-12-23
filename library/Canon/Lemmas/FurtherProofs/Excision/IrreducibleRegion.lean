/-
Regions over which the flat connections of an excision are irreducible.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.FurtherProofs.Excision.OddSurfaces
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddSurface
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Flat connections off the tori of an excision

Each component of the manifold of an excision contains a closed oriented surface off the two tori
which meets the link, or the curve of the marking, in an odd number of points: a copy of a torus, or
the surface of the non-integral condition.  So the connections on marked bundles which are flat over
the component are irreducible there off the link, the curve and the tori.

## Main results

* `FarTopology.Excision.TorusExcision.exists_irreducible_part`: connections which are flat over one
  component.
* `FarTopology.Excision.TorusExcision.exists_irreducible_region`: flat connections.
-/

open scoped Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold (SliceTerm dense_of_isSlight isPreconnected_of_isSlight)
open FurtherProofs.Orbifold.Official (Bifold eq_zero_of_odd isSlight_of_isLinkLocus
  quaternionBundle)

noncomputable section

namespace FarTopology.Excision

/-- **Connections which are flat over a component** are irreducible over a region in it which misses
the link, the curve and the tori. -/
theorem TorusExcision.exists_irreducible_part {X X' : TwistedLink} {D : TorusExcision X X'}
    (h : D.IsNonIntegralAway) (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex ℝ (p.atlas.domain i)) (g : BifoldMetric p.atlas) [MeasurableSpace X.Y]
    [BorelSpace X.Y] : ∃ Ω, IsOpen Ω ∧ Disjoint Ω (X.link ∪ X.curve ∪ D.tori) ∧
      (∀ x, IsPreconnected (Ω ∩ connectedComponent x)) ∧
      (∀ x, (Ω ∩ connectedComponent x).Nonempty) ∧
      ∀ (c : MarkedConnection p.atlas univ X.curve) (a : X.Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
        (quaternionBundle g p.isOriented hp c.isConnection).IsConnection a → ∀ x : X.Y,
          (∀ y ∈ connectedComponent x, ∀ i j,
            (quaternionBundle g p.isOriented hp c.isConnection).curvature a i j y = 0) →
              (quaternionBundle g p.isOriented hp c.isConnection).IsIrreducibleOver
                (Ω ∩ connectedComponent x) a := by
  have hK : IsClosed X.link := by
    obtain ⟨n, e, he, -, h⟩ := X.isSmoothLink
    exact h ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  have hD := isSlight_of_isLinkLocus p.atlas X.isLinkLocus
  choose U hUD hU hUc S hSU hS using h.exists_surface
  -- one surface for each component
  let r (x : X.Y) : X.Y := (x : ConnectedComponents X.Y).out
  have hr (x : X.Y) : connectedComponent (r x) = connectedComponent x :=
    ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hr' {x y : X.Y} (hxy : y ∈ connectedComponent x) : r y = r x :=
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hxy).symm)
  have hx' {x y z : X.Y} (hy : y ∈ U (r z)) (hyx : y ∈ connectedComponent x) : r z = r x :=
    (hr' (hr z ▸ (hUD _ hy).1)).symm.trans (hr' hyx)
  let Ω : Set X.Y := (⋃ x, U (r x)) \ (X.link ∪ X.curve)
  have hΩ (x : X.Y) : Ω ∩ connectedComponent x = U (r x) ∩ (X.link ∪ X.curve)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ⟨⟨mem_iUnion.2 ⟨x, hy.1⟩, hy.2⟩, hr x ▸ (hUD _ hy.1).1⟩
    rintro y ⟨⟨hy, hyK⟩, hyx⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 hy
    exact ⟨hx' hz hyx ▸ hz, hyK⟩
  refine ⟨Ω, (isOpen_iUnion fun x => hU _).sdiff (hK.union X.isLinkLocus.1), ?_, fun x => ?_,
    fun x => ?_, fun c a ha x hc f hf y hy => ?_⟩
  · refine disjoint_union_right.2 ⟨disjoint_sdiff_left, disjoint_left.2 fun y hy => ?_⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 hy.1
    exact (hUD _ hz).2
  · rw [hΩ]
    exact isPreconnected_of_isSlight (X := Bifold p.atlas) hD (hU _) (hUc _).isPreconnected
  · rw [hΩ]
    exact (dense_of_isSlight (X := Bifold p.atlas) hD).inter_open_nonempty _ (hU _) (hUc _).nonempty
  · exact eq_zero_of_odd g p.isOriented hp hK hD (hU _) (hUc _).isPreconnected (hSU _)
      ha (fun y hy => hc y (hr x ▸ (hUD _ hy).1)) (hS _) (fun y hy => hf y ((hΩ x).superset hy))
        ((hΩ x).subset hy)

/-- **Flat connections are irreducible** over a region in each component which misses the link, the
curve and the tori. -/
theorem TorusExcision.exists_irreducible_region {X X' : TwistedLink} {D : TorusExcision X X'}
    (h : D.IsNonIntegralAway) (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex ℝ (p.atlas.domain i)) (g : BifoldMetric p.atlas) [MeasurableSpace X.Y]
    [BorelSpace X.Y] : ∃ Ω, IsOpen Ω ∧ Disjoint Ω (X.link ∪ X.curve ∪ D.tori) ∧
      (∀ x, IsPreconnected (Ω ∩ connectedComponent x)) ∧
      (∀ x, (Ω ∩ connectedComponent x).Nonempty) ∧
      ∀ c : MarkedConnection p.atlas univ X.curve,
        (0 : SliceTerm (quaternionBundle g p.isOriented hp c.isConnection)).IsCritical 0 →
          (quaternionBundle g p.isOriented hp c.isConnection).IsIrreducibleOver Ω 0 := by
  obtain ⟨Ω, h1, h2, h3, h4, h5⟩ := exists_irreducible_part h p hp g
  exact ⟨Ω, h1, h2, h3, h4, fun c hc f hf x hx => h5 c 0 hc.1 x (fun y _ i j =>
    hc.curvature_eq_zero i j y) f (fun y hy => hf y hy.1) x ⟨hx, mem_connectedComponent⟩⟩

end FarTopology.Excision
