import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.Topology.TopDimensionalComponents

/-!
# The points of `S_l ∩ Gr^{≤m}` inside a lattice ambient

The classes of level `N` form a subspace of the ambient of level `N`, so `S_l ∩ Gr^{≤m}` is the
set of closed points of a locally closed subset and has finitely many irreducible components, and
the cell of `m` has dimension at least `⟨2ρ, m⟩`.

This does not use the six operations.

## Main results

* `LanglandsSatake.exists_isEmbedding_semiInfiniteOrbit_inter`: the embedding.
* `LanglandsSatake.finite_irreducibleComponents_semiInfiniteOrbit_inter`: finitely many.
* `LanglandsSatake.exists_le_topologicalKrullDim_schubertCell`: the dimension of the cell.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands TopologicalSpace Topology
  LanglandsStatement

universe u

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}
include hG P

/-- Classes of level `N` form a subspace of the ambient of level `N`. -/
theorem exists_isEmbedding_levelPoints {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : ∀ y ∈ s, ∃ g, ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g = y) :
    ∃ f : s → (ρ.latticeAmbient N k).left, IsEmbedding f ∧ Set.range f = ρ.levelPoints N s := by
  choose g hg hgy using fun y : s => hs y y.2
  refine ⟨fun y => ρ.loopClosedPoint N (g y), ⟨(isInducing_iff _).2
    (ext_iff_isClosed.2 fun C => ?_), fun y y' h => ?_⟩, ?_⟩
  · rw [isClosed_induced_iff, isClosed_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨closure (ρ.levelPoints N t), isClosed_closure, Set.ext fun y => ?_⟩
      refine ⟨fun hy => ?_,
        fun hy => subset_closure ⟨g y, ⟨hg y, (hgy y).symm ▸ hy⟩, rfl⟩⟩
      rw [Set.mem_preimage, ← hgy y]
      refine (ρ.loopClosedPoint_mem_levelPoints hG P (hg y)).1 ?_
      exact (ρ.closure_levelPoints_inter_closedPoints_eq hG P ht).subset
        ⟨hy, ρ.isClosed_loopClosedPoint _⟩
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hG P hZ, Set.ext fun y => ?_⟩
      refine ⟨fun ⟨g', ⟨hg', hmem⟩, he⟩ => ?_, fun hy => ⟨g y, ⟨hg y, hy⟩, hgy y⟩⟩
      rw [Set.mem_preimage, ← (ρ.loopClosedPoint_eq_iff_class hG P hg' (hg y)).2
        (he.trans (hgy y).symm)]
      exact hmem
  · exact Subtype.ext ((hgy y).symm.trans
      (((ρ.loopClosedPoint_eq_iff_class hG P (hg y) (hg y')).1 h).trans (hgy y')))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨g y, ⟨hg y, (hgy y).symm ▸ y.2⟩, rfl⟩
    · rintro ⟨g', ⟨hg', hs'⟩, rfl⟩
      exact ⟨⟨_, hs'⟩, (ρ.loopClosedPoint_eq_iff_class hG P (hg _) hg').2 (hgy _)⟩

variable (hne : (ρ.schubertPoints P N m).Nonempty)
include hne

/-- The points of `S_l ∩ Gr^{≤m}` are the closed points of their part of the ambient. -/
theorem exists_isEmbedding_semiInfiniteOrbit_inter (l : X →+ ℤ) :
    ∃ f : ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)) → (ρ.latticeAmbient N k).left,
      IsEmbedding f ∧ Set.range f = ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N m ∩
        closedPoints (ρ.latticeAmbient N k).left := by
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_levelPoints hG P ρ
    (s := P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))
    fun y hy => ρ.exists_isBounded_of_mem_closure hG P hne hy.2
  refine ⟨f, hf, ?_⟩
  rw [hr, Set.inter_inter_distrib_right, ρ.semiInfiniteCell_inter_closedPoints hG P,
    ρ.schubertVariety_inter_closedPoints hG P hne]
  ext x
  constructor
  · rintro ⟨g, ⟨hg, h₁, h₂⟩, rfl⟩
    exact ⟨⟨g, ⟨hg, h₁⟩, rfl⟩, g, ⟨hg, h₂⟩, rfl⟩
  · rintro ⟨⟨g, ⟨hg, h₁⟩, rfl⟩, h₂⟩
    exact ⟨g, ⟨hg, h₁, (ρ.loopClosedPoint_mem_levelPoints hG P hg).1 h₂⟩, rfl⟩

/-- **The intersection of `S_l` with `Gr^{≤m}` has finitely many irreducible components.** -/
theorem finite_irreducibleComponents_semiInfiniteOrbit_inter (l : X →+ ℤ) :
    Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) := by
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  obtain ⟨f, hf, -⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  have := hf.isInducing.noetherianSpace
  exact NoetherianSpace.finite_irreducibleComponents

/-- A Schubert cell with a point of level `N` has dimension at least `⟨2ρ, m⟩`. -/
theorem exists_le_topologicalKrullDim_schubertCell (hm : P.IsDominant m) :
    ∃ d : ℕ, (d : ℤ) = m P.twoRho ∧
      (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(ρ.schubertCell P N m) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨d, hd, hdim⟩ := V.exists_pointsDimension_image_arcCell b hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hm) hgen hμ
  refine ⟨d, by rw [hd, RootPairing.Base.posRootPairing, hev,
    HopfAlgebra.BorelTorus.twoRho_eq hpos], ?_⟩
  rw [← HopfAlgebra.BorelTorus.arcOrbit_eq_image_arcCell hev htor, pointsDimension] at hdim
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_levelPoints hG P ρ (s := P.arcOrbit m)
    fun y hy => ρ.exists_isBounded_of_mem_closure hG P hne (subset_closure hy)
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  rw [← JacobsonSpace.topologicalKrullDim_inter_closedPoints
    (ρ.isLocallyClosed_schubertCell P m), ρ.schubertCell_inter_closedPoints hG P hm, ← hr, ← hdim]
  exact (hf.isInducing.codRestrict fun y => Set.mem_range_self y).topologicalKrullDim_le

end LanglandsSatake

end
