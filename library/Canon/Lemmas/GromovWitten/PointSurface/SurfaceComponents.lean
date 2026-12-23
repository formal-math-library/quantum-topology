/-
The components of a curve with nodes and those of the surface of its points.
-/
import Canon.Lemmas.GromovWitten.PointSurface.ComponentField
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.NodalAutomorphisms
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.SpecPoints

/-!
# Components of a curve and of the surface of its points

Let a nodal Riemann surface be the surface of the complex points of a curve.  Over each component of
the curve lies exactly one connected component of the surface.  The branches on it are the places of
the component of the curve at its nodes and at its points on other components.

## Main results

* `GromovWitten.IsPointSurface.exists_irreducibleComponent`, `exists_connectedComponent` and
  `connectedComponent_eq_of_range`: the components.
* `GromovWitten.IsPointSurface.ncard_branchSet_inter`: the number of branches on a component.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicSet Checks.AlgebraicCurves TopologicalSpace
open StatementNotions.SchemePoints
open scoped Manifold Topology

noncomputable section

namespace GromovWitten

section Components

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A component of a Riemann surface is infinite. -/
theorem infinite_connectedComponent [RiemannSurface S] (x : S) : (connectedComponent x).Infinite :=
  fun hf => let ⟨_, h1, h2⟩ := exists_mem_connectedComponent_notMem hf x; h2 h1

/-- The connected component of a point as an open part of a surface. -/
def surfaceComponent (x : S) : Opens S :=
  ⟨connectedComponent x, haveI := ChartedSpace.locallyConnectedSpace ℂ S
    isOpen_connectedComponent⟩

instance (x : S) : ConnectedSpace (surfaceComponent x) :=
  isConnected_iff_connectedSpace.1 isConnected_connectedComponent

instance [CompactSpace S] (x : S) : CompactSpace (surfaceComponent x) :=
  isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact

end Components

namespace IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} (h : IsPointSurface N q) [IsProper X.hom]
  (hX : ∀ x, HasAxesChart X.hom x)

omit [IsProper X.hom] in
include h in
/-- The branches are the points that are not alone over their point of the curve. -/
theorem mem_branchSet_iff {x : N.carrier} : x ∈ N.branchSet ↔ ∃ y ≠ x, q y = q x := by
  refine ⟨?_, fun ⟨y, hne, hy⟩ => ?_⟩
  · rintro ⟨⟨k, b⟩, rfl⟩
    refine ⟨N.branch (k, !b), fun hb => ?_, h.apply_eq_iff.2 (.inr ⟨k, ?_⟩)⟩
    · have := congrArg Prod.snd (N.injective_branch hb)
      simp at this
    · cases b <;> simp [NodalCurve.branch, Sym2.eq_swap]
  · exact (mem_branchSet_of_mem_nodePairs ((h.apply_eq_iff.1 hy).resolve_left hne)).2

include h hX

/-- A closed set that contains infinitely many points of a component contains all of them. -/
theorem forall_basePoint_mem {x : N.carrier} {D : Set X.left} (hD : IsClosed D)
    (hinf : {y ∈ connectedComponent x | basePoint (q y) ∈ D}.Infinite) :
    ∀ y ∈ connectedComponent x, basePoint (q y) ∈ D := by
  intro y hy
  by_contra hyD
  refine hinf (((h.isOpen_preimage_and_finite hX ⟨Dᶜ, hD.isOpen_compl⟩).2 y
    (mem_pointsIn_iff.2 hyD)).subset fun z hz => ⟨connectedComponent_eq hy ▸ hz.1, fun hzD => ?_⟩)
  exact mem_pointsIn_iff.1 hzD hz.2

/-- Every component of the surface lies over a component of the curve. -/
theorem exists_irreducibleComponent (x : N.carrier) : ∃ Z ∈ irreducibleComponents X.left,
    ∀ y ∈ connectedComponent x, basePoint (q y) ∈ Z := by
  have := noetherianSpace_of_isProper X.hom
  by_contra! hno
  refine infinite_connectedComponent x ((NoetherianSpace.finite_irreducibleComponents.biUnion
    (t := fun Z => {y ∈ connectedComponent x | basePoint (q y) ∈ Z})
    fun Z hZ => not_infinite.1 fun hinf => ?_).subset fun y hy =>
      mem_biUnion (irreducibleComponent_mem_irreducibleComponents (basePoint (q y)))
        ⟨hy, mem_irreducibleComponent⟩)
  obtain ⟨y, hy, hyZ⟩ := hno Z hZ
  exact hyZ (h.forall_basePoint_mem hX (isClosed_of_mem_irreducibleComponents Z hZ) hinf y hy)

/-- Over every component of the curve lies a component of the surface. -/
theorem exists_connectedComponent {Z : Set X.left} (hZ : Z ∈ irreducibleComponents X.left) :
    ∃ x, ∀ y ∈ connectedComponent x, basePoint (q y) ∈ Z := by
  have := noetherianSpace_of_isProper X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨o, ho, hne, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZ
  obtain ⟨a, hao, ha⟩ := nonempty_inter_closedPoints hne ho.isLocallyClosed
  obtain ⟨p, rfl⟩ := FurtherNotions.exists_basePoint_eq ha
  obtain ⟨x, rfl⟩ := h.surjective p
  refine ⟨x, h.forall_basePoint_mem hX (isClosed_of_mem_irreducibleComponents Z hZ)
    (((infinite_connectedComponent x).sdiff ((h.isOpen_preimage_and_finite hX ⟨o, ho⟩).2 x
      (mem_pointsIn_iff.2 hao))).mono fun y hy => ⟨hy.1, hoZ ?_⟩)⟩
  exact (mem_pointsIn_iff (U := ⟨o, ho⟩)).1 (not_not.1 fun h' => hy.2 ⟨hy.1, h'⟩)

variable {E : Scheme.{0}} {i : E ⟶ X.left} [IsIntegral E] [IsClosedImmersion i]

/-- The points of a component of the surface are dense in the component of the curve below. -/
theorem range_subset {x : N.carrier} (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i)
    {D : Set X.left} (hD : IsClosed D) (hxD : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ D) :
    range i ⊆ D := by
  rintro _ ⟨e, rfl⟩
  by_contra he
  let U : X.left.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨e, he⟩⟩
  exact infinite_connectedComponent x ((h.finite_notMem hX (K := surfaceComponent x) hx U).subset
    fun y hy => ⟨hy, fun hyU => mem_pointsIn_iff.1 hyU (hxD y hy)⟩)

/-- Only one component of the surface lies over a component of the curve. -/
theorem connectedComponent_eq_of_range {x x' : N.carrier}
    (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i)
    (hx' : ∀ y ∈ connectedComponent x', basePoint (q y) ∈ range i) :
    connectedComponent x = connectedComponent x' := by
  by_contra hne
  have hd := connectedComponent_disjoint hne
  let _ := functionFieldAlgebra (i ≫ X.hom)
  obtain ⟨g, hg, hg0⟩ := exists_restrictMeromorphic_eq (K := surfaceComponent x)
    isClosed_connectedComponent 1
  obtain ⟨z, hz⟩ := h.exists_rational (i := i) (K := surfaceComponent x) hx g
  obtain ⟨e, he⟩ := h.exists_algEquiv hX (K := surfaceComponent x) hx
  obtain ⟨e', he'⟩ := h.exists_algEquiv hX (K := surfaceComponent x') hx'
  have h0 : restrictMeromorphic (surfaceComponent x') g = 0 :=
    Subtype.ext (funext fun y => hg0 y fun hy => disjoint_left.1 hd hy y.2)
  have h1 := he z _ (hz _)
  have h2 := he' z _ (hz _)
  rw [h0, map_zero, map_eq_zero_iff e' e'.injective] at h2
  rw [h2, map_zero, hg, map_one] at h1
  exact zero_ne_one h1

/-- The branches on a component of the surface are the places of the component of the curve at its
nodes and at its points on other components. -/
theorem mem_branchSet_iff_of_range (hi : range i ∈ irreducibleComponents X.left) {x : N.carrier}
    (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i) {y : N.carrier}
    (hy : y ∈ connectedComponent x) : y ∈ N.branchSet ↔
      ∃ z ∈ specialPoints i ∪ nodes (i ≫ X.hom), i z = basePoint (q y) := by
  let _ := functionFieldAlgebra (i ≫ X.hom)
  have hE := isNodalCurve_component i hX hi
  obtain ⟨v, hv, hvx, -⟩ := h.exists_bijective_place hX (K := surfaceComponent x) hx hi
  rw [h.mem_branchSet_iff]
  constructor
  · rintro ⟨y', hne, hyy'⟩
    obtain ⟨z, hz⟩ := hx y hy
    refine ⟨z, ?_, hz⟩
    by_cases hy' : y' ∈ connectedComponent x
    · have h1 : v ⟨y, hy⟩ ∈ placesAt (i ≫ X.hom) z := (hvx _ z).2 hz
      have h2 : v ⟨y', hy'⟩ ∈ placesAt (i ≫ X.hom) z := (hvx _ z).2 (by rw [hz, hyy'])
      refine .inr (le_antisymm (hE.isNodalAt z (hE.isClosed_singleton_of_mem _ h1)).encard_le
        (Order.add_one_le_of_lt (one_lt_encard_iff.2 ⟨_, _, h2, h1, fun h3 => hne ?_⟩)))
      exact congrArg Subtype.val (hv.1 h3)
    · obtain ⟨Z, hZ, hyZ⟩ := h.exists_irreducibleComponent hX y'
      refine .inl ⟨Z, hZ, ?_, hz ▸ hyy' ▸ hyZ y' mem_connectedComponent⟩
      rintro rfl
      exact hy' (h.connectedComponent_eq_of_range hX hx hyZ ▸ mem_connectedComponent)
  · rintro ⟨z, ⟨Z, hZ, hne, hz⟩ | hz, hzy⟩
    · obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
      obtain ⟨E', i', hi', hE', hr⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
      obtain rfl : range i' = Z := hr.trans hη
      obtain ⟨x', hx'⟩ := h.exists_connectedComponent hX hZ
      obtain ⟨z', hz'⟩ := hz
      let _ := functionFieldAlgebra (i' ≫ X.hom)
      obtain ⟨w, hw, hwx, -⟩ := h.exists_bijective_place hX (K := surfaceComponent x') hx' hZ
      have hcl : IsClosed {z'} := by
        have := (isClosed_singleton_basePoint (q y)).preimage i'.continuous
        rwa [← hzy, ← hz', ← image_singleton, preimage_image_eq _ i'.isClosedEmbedding.injective]
          at this
      obtain ⟨u, hu⟩ := (isNodalCurve_component i' hX hZ).nonempty_placesAt hcl
      obtain ⟨y', rfl⟩ := hw.2 u
      refine ⟨y', ?_, injective_basePoint (((hwx y' z').1 hu).symm.trans (hz'.trans hzy))⟩
      rintro rfl
      have h1 := (connectedComponent_eq hy).trans (connectedComponent_eq y'.2).symm
      have h2 := h.range_subset hX hx hi'.isClosedEmbedding.isClosed_range fun a ha =>
        hx' a (h1 ▸ ha)
      exact hne ((hi.2 hZ.1 h2).antisymm h2)
    · obtain ⟨w, hw, hne⟩ := exists_ne_of_one_lt_encard
        ((ENat.natCast_lt_natCast.2 one_lt_two).trans_eq (show _ = _ from hz).symm) (v ⟨y, hy⟩)
      obtain ⟨y', rfl⟩ := hv.2 w
      exact ⟨y', fun h' => hne (congrArg v (Subtype.ext h')),
        injective_basePoint (((hvx y' z).1 hw).symm.trans hzy)⟩

/-- The number of branches on a component of the surface. -/
theorem ncard_branchSet_inter (hi : range i ∈ irreducibleComponents X.left) {x : N.carrier}
    (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i) :
    (N.branchSet ∩ connectedComponent x).ncard =
      (specialPoints i).ncard + 2 * (nodes (i ≫ X.hom)).ncard := by
  let _ := functionFieldAlgebra (i ≫ X.hom)
  have hE := isNodalCurve_component i hX hi
  obtain ⟨v, hv, hvx, -⟩ := h.exists_bijective_place hX (K := surfaceComponent x) hx hi
  have hB := hE.encard_places (finite_specialPoints i hX hi)
    (fun _ => isClosed_of_mem_specialPoints i hX hi) (disjoint_specialPoints i hX hi)
  have h1 : N.branchSet ∩ connectedComponent x = Subtype.val '' (v ⁻¹'
      ⋃ z ∈ specialPoints i ∪ nodes (i ≫ X.hom), placesAt (i ≫ X.hom) z) := by
    ext y
    rw [mem_image]
    refine ⟨fun hy => ⟨⟨y, hy.2⟩, ?_, rfl⟩, ?_⟩
    · obtain ⟨z, hz, hzy⟩ := (h.mem_branchSet_iff_of_range hX hi hx hy.2).1 hy.1
      exact mem_biUnion hz ((hvx _ z).2 hzy)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.1 hy
      exact ⟨(h.mem_branchSet_iff_of_range hX hi hx y.2).2 ⟨z, hz, (hvx y z).1 hzy⟩, y.2⟩
  rw [h1, ncard_image_of_injective _ Subtype.val_injective, ncard, ← hv.1.encard_image,
    image_preimage_eq _ hv.2, hB, ENat.toNat_natCast]

end IsPointSurface

end GromovWitten
