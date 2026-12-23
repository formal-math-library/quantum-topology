import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Semipurity.IntermediateCount
import Canon.Lemmas.LanglandsStatement.Semipurity.LocallyClosedCover
import Canon.Lemmas.Topology.TopDimensionalComponents

/-!
# Weight spaces of intersection cohomology and components of intersections of orbits

The points of `S_l ∩ Gr^{≤m}` are the closed points of a locally closed subset of the lattice
ambient, so they have finitely many irreducible components, and all of them have dimension
`⟨ρ, l + m⟩`. On the open stratum `IC_m` is a delta module, so in the critical degree it
contributes at most one class for each component; the smaller strata contribute nothing by the
strict bound, so the weight space of `IC_m` has dimension at most the number of components.

## Main results

* `MatrixRealisation.finite_irreducibleComponents_semiInfiniteOrbit_inter`: finitely many.
* `MatrixRealisation.finite_and_finrank_weightFunctor_le`: the bound.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  TopologicalSpace Topology

universe u

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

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
  obtain ⟨f, hf, hr⟩ := ρ.exists_isEmbedding_levelPoints hG P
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
  obtain ⟨f, hf, -⟩ := ρ.exists_isEmbedding_semiInfiniteOrbit_inter hG P hne l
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
  obtain ⟨f, hf, hr⟩ := ρ.exists_isEmbedding_levelPoints hG P (s := P.arcOrbit m)
    fun y hy => ρ.exists_isBounded_of_mem_closure hG P hne (subset_closure hy)
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  rw [← JacobsonSpace.topologicalKrullDim_inter_closedPoints
    (ρ.isLocallyClosed_schubertCell P m), ρ.schubertCell_inter_closedPoints hG P hm, ← hr, ← hdim]
  exact (hf.isInducing.codRestrict fun y => Set.mem_range_self y).topologicalKrullDim_le

omit hne in
/-- **The weight spaces of intersection cohomology are at most as large as the number of
components.** -/
theorem finite_and_finrank_weightFunctor_le
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ) :
    Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) ≤
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  let C := ρ.schubertVariety P N m
  let Y := ρ.schubertCell P N m
  have hC : IsClosed C := isClosed_closure
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  have hYC : Y ⊆ C := Set.sdiff_subset
  have hcl : closure Y = C := ρ.closure_schubertCell hG P hm
  have hCY : IsClosed (C \ Y) := by
    simp only [C, Y, schubertCell, Set.sdiff_sdiff_right_self]
    exact hC.inter isClosed_closure
  have hMC : IsZeroOn A ⟨Cᶜ, hC.isOpen_compl⟩ := fun W hW =>
    hA.2.2.1 W (hW.trans (fun x hx h => hx (hcl ▸ h)))
  have hYi := ρ.isIrreducible_schubertCell hG P hm hA.1
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, C ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀ := by
    obtain ⟨x, hx⟩ := hYi.nonempty
    obtain ⟨n₀, hxn⟩ := Opens.mem_iSup.1
      ((iSup_dimensionLocus (ρ.latticeAmbient N k)).ge (Opens.mem_top x))
    refine ⟨n₀, hcl ▸ closure_minimal ?_ (isClosed_dimensionLocus n₀)⟩
    exact hYi.isConnected.isPreconnected.subset_isClopen
      ⟨isClosed_dimensionLocus n₀, (dimensionLocus _ n₀).isOpen⟩ ⟨x, hx, hxn⟩
  obtain ⟨d, hd, hdY⟩ := ρ.exists_le_topologicalKrullDim_schubertCell hG P hne hm
  obtain ⟨f, hf, hr⟩ := ρ.exists_isEmbedding_semiInfiniteOrbit_inter hG P hne l
  by_cases hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)
  swap
  · have hempty : ρ.semiInfiniteCell P N l ∩ C = ∅ := by
      refine Set.not_nonempty_iff_eq_empty.1 fun h => ?_
      obtain ⟨x, hx⟩ := nonempty_inter_closedPoints h (hS.inter hC.isLocallyClosed)
      obtain ⟨y, -⟩ := hr.superset hx
      exact hl ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨y.1, y.2⟩)
    have : Subsingleton ((ρ.weightFunctor P N l).obj A) :=
      subsingleton_compactDeRham_of_disjoint hC hMC hS hempty _
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  obtain ⟨e, he, hcomp⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 hl
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hm hne
  classical
  obtain ⟨t, ht, hfin, hle⟩ := exists_finrank_compactDeRham_le_card hC hMC hS
    (isHolonomicDModule_iff.1 hA.2.1).1 hYC hCY hn₀
    (fun x hx => exists_hasDeltaChart_of_isIntermediateExtensionOfStructure hA.2
      (ρ.isLocallyClosed_schubertCell P m) hYi (hYC.trans hn₀) hdY hx)
    (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hm he.ge)
    (j := l P.twoRho) (by rw [hd, he, AddMonoidHom.add_apply]) fun q hq => by
      refine VanishBelow.of_subset_biUnion (s.erase m)
        (fun ν _ => ρ.isLocallyClosed_schubertCell P ν) (hS.inter hCY.isLocallyClosed)
        (fun x hx => ?_) fun ν hν Y' hY' hsub => ?_
      · obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 (hcov.subset hx.2.1)
        refine Set.mem_biUnion (Finset.mem_erase.2 ⟨fun h => hx.2.2 ?_, hν⟩) hxν
        subst h
        exact hxν
      · obtain ⟨hνm, hνs⟩ := Finset.mem_erase.1 hν
        exact ρ.vanishBelow_boundary_stratum hG P hm hA ((hs ν).1 hνs).1 ((hs ν).1 hνs).2 hνm hq hY'
          fun x hx => ⟨hn₀ (hsub hx).1.2.1, (hsub hx).1.1, (hsub hx).2⟩
  refine ⟨hfin, hle.trans (hf.card_le_card_irreducibleComponents
    (hS.inter hC.isLocallyClosed) hr (fun D hD => ?_) t ht)⟩
  rw [← hcomp D hD, pointsDimension]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (IsEmbedding.subtypeVal.homeomorphImage D).isHomeomorph).le

end LanglandsStatement.MatrixRealisation
