import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.EquivalenceTransfer
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusTransfer
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses
import Canon.Lemmas.LanglandsSpectral.LS.SmoothChartExistence

/-!
# A chart of local systems through the points over fields

On a fibre product by paths the pair of two charts is a chart reaching each point whose two
images the charts reach.  Local systems are such a fibre product over the bundles met by a chart
of bundles; so when that chart reaches the bundles of local systems over fields, the pair of it
and its pullback to connections with poles is a one-element atlas of local systems reaching all
of their points over fields, and smooth charts pass through those points.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.exists_atlas_of_isEquivalence_fibreProduct`
* `LanglandsSpectral.proj_app_fst_eq_constantVertex`
* `LanglandsSpectral.PoleChart.exists_atlas_localSystems_through_fields`
* `LanglandsSpectral.PoleChart.exists_isSmoothAtlas_localSystems_and_chartAt`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open SSet (hoObj edgeClass)
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k]

/-- **Atlases of fibre products reach what the atlases of the factors reach.** -/
theorem exists_atlas_of_isEquivalence_fibreProduct {Y X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
    (e : Y ⟶ fibreProduct f g) (he : InfinityCat.IsEquivalence (Hom.points e))
    {x : X.points _⦋0⦌} {a : U.points _⦋0⦌}
    (hx : IsSmoothAtlas X fun _ : PUnit.{u + 2} => x)
    (ha : IsSmoothAtlas U fun _ : PUnit.{u + 2} => a) (hV : HasAffineDiagonal V.proj) :
    ∃ w : Y.points _⦋0⦌, IsSmoothAtlas Y (fun _ : PUnit.{u + 2} => w) ∧
      ∀ z, Nonempty (SSet.Edge x ((Hom.points (e ≫ fibreProduct.fst f g)).app _ z)) →
        Nonempty (SSet.Edge a ((Hom.points (e ≫ fibreProduct.snd f g)).app _ z)) →
          Nonempty (SSet.Edge w z) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (fibreProduct f g).points :=
    quasicategory_of_leftFibrations (fibreProduct f g).property
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  obtain ⟨w, hw, hwz⟩ := DerivedGeometry.exists_point_pathFibreProduct
    (S := {e | animatedAlgebras.IsSmooth e})
    (fun t h₀ h₁ => by
      obtain ⟨_, _, _, _, _, _, s, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
      rw [Set.mem_ofPred_eq, s.d₂] at h₀
      rw [Set.mem_ofPred_eq, s.d₀] at h₁
      rw [Set.mem_ofPred_eq, s.d₁]
      exact animatedAlgebras.IsSmooth.comp s h₀ h₁)
    (fun e he => animatedAlgebras.isSmooth_of_isInvertibleEdge e he)
    animatedAlgebras.exists_isStronglyInitial_slices f.hom g.hom X.property U.property
    V.property hV x a (hx.1 ⟨⟩) (ha.1 ⟨⟩)
  have hW : IsSmoothAtlas (fibreProduct f g) fun _ : PUnit.{u + 2} => w := by
    refine ⟨fun _ => hw, fun y P => ?_⟩
    obtain ⟨_, y₁, e₁, ⟨d₁⟩, P₁, hP₁⟩ := exists_lift_of_isJointlySurjective _
      (fibreProduct.leftFibrations_fst f g) (Over.w (fibreProduct.fst f g).hom) hx.2 y P
    obtain ⟨_, y₂, e₂, ⟨d₂⟩, hP₂⟩ := exists_lift_of_isJointlySurjective _
      (fibreProduct.leftFibrations_snd f g) (Over.w (fibreProduct.snd f g).hom) ha.2 y₁ P₁
    obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct e₁ e₂
    obtain ⟨c₁, -⟩ := InfinityCat.exists_compStruct d₁ (e₂.map (Hom.points (fibreProduct.fst f g)))
    obtain ⟨d⟩ := hwz y₂ ⟨c₁⟩ ⟨d₂⟩
    exact ⟨⟨⟩, y₂, c, d, mem_range_pointMap_comp _ _ t hP₁ hP₂⟩
  obtain ⟨-, e', he', h₁, h₂⟩ := he.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration Y.property)
    (SSet.leftFibrations.isCoCartesianFibration (fibreProduct f g).property) (Over.w e.hom)
  let g' : fibreProduct f g ⟶ Y := ObjectProperty.homMk (Over.homMk e' he')
  have hg' : InfinityCat.IsEquivalence (Hom.points g') :=
    ⟨inferInstance, inferInstance, Hom.points e,
      (AreNaturallyEquivalentOver.areNaturallyEquivalent h₂).symm,
      (AreNaturallyEquivalentOver.areNaturallyEquivalent h₁).symm⟩
  refine ⟨(Hom.points g').app _ w, isSmoothAtlas_of_equivalence g' hg' hW, fun z hzx hza => ?_⟩
  obtain ⟨d⟩ := hwz ((Hom.points e).app _ z) hzx hza
  obtain ⟨i, -⟩ :=
    (AreNaturallyEquivalentOver.areNaturallyEquivalent h₁).symm.exists_edge z
  obtain ⟨c, -⟩ := InfinityCat.exists_compStruct (d.map (Hom.points g')) i
  exact ⟨c⟩

/-- The points of a family over algebras with a property lie over their constant simplicial
algebras. -/
theorem proj_app_fst_eq_constantVertex {Y : Prestack k} {P : ObjectProperty (CommAlgCat.{u} k)}
    {J : Type (u + 1)} [Category.{u} J] (Φ : J ⥤ P.FullSubcategory)
    (e : (nerve J : SSet.{u + 1}) ⟶ pullback Y.proj (nerveMap
      (P.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k))
    (he : e ≫ pullback.snd _ _ = nerveMap Φ) (j : J) :
    Y.proj.app _ ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ j)) =
      constantVertex (Φ.obj j).obj := by
  refine (congrArg (fun m => m.app (op ⦋0⦌) (ComposableArrows.mk₀ j))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he))))).trans ?_
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
    (ComposableArrows.ext₀ rfl)

end

namespace PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

omit [CharZero k] in
/-- **An atlas of local systems through their points over fields**, from a chart of bundles
reaching their bundles and its pullback to connections with poles. -/
theorem exists_atlas_localSystems_through_fields (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    {x : (P.openBundles Z u).points _⦋0⦌} {y : (P.openPole Z u).points _⦋0⦌}
    (hx : IsSmoothAtlas (P.openBundles Z u) fun _ : PUnit.{u + 2} => x)
    (hy : IsSmoothAtlas (P.openPole Z u) fun _ : PUnit.{u + 2} => y)
    (hV : HasAffineDiagonal (P.openPolar Z u).proj)
    (hxy : ∀ z : (P.openPole Z u).points _⦋0⦌,
      Nonempty (SSet.Edge x ((Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)).app _ z)) →
        Nonempty (SSet.Edge y z))
    (hfields : ∀ w : DiscretePoint
        ((restrictToDiagram P.bundleDiagram Z).left ≫ (P.bundleStack Z).proj), IsField w.R →
      Nonempty (SSet.Edge
        ((coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u).left.app _ x)
        ((restrictToDiagram P.bundleDiagram Z).left.app _ w.pt))) :
    ∃ v : (localSystems X Z).points _⦋0⦌,
      IsSmoothAtlas (localSystems X Z) (fun _ : PUnit.{u + 2} => v) ∧
      ∀ (t : (localSystems X Z).points _⦋0⦌) (K : CommAlgCat.{u} k), IsField K →
        (localSystems X Z).proj.app _ t = constantVertex K → Nonempty (SSet.Edge v t) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X Z).points :=
    quasicategory_of_leftFibrations (localSystems X Z).property
  obtain ⟨v, hv, hvz⟩ := exists_atlas_of_isEquivalence_fibreProduct (P.openZero Z u)
    (P.openPolarPart Z u) (openToZeroLocus h) (isEquivalence_openToZeroLocus h hG) hx hy hV
  refine ⟨v, hv, fun t K hK ht => ?_⟩
  -- the point is equivalent to one over the field itself
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ ht
  obtain ⟨t', l, ht', hl⟩ := (localSystems X Z).property.exists_edge_lift t j
  have hl' : InfinityCat.IsInvertibleEdge l := (isInvertibleEdge_iff_edge l).2
    ((localSystems X Z).property.isInvertibleEdge_of_map
      (hl ▸ (isInvertibleEdge_iff_edge j).1 hj))
  obtain ⟨I⟩ := hl'.nonempty_invStruct
  obtain ⟨d₀⟩ := hfields ⟨t', K, (congrArg (fun q => q.app (op ⦋0⦌) t')
    (Over.w (restrictToDiagram P.bundleDiagram Z))).trans ht'⟩ hK
  have hp := pathFibreProduct.lift_projections (f := (P.openZero Z u).hom)
    (g := (P.openPolarPart Z u).hom) (openRestrictBundle h) (openRestrictPole h)
    (openRestrict_comm h)
  let b : SSet.Edge x ((openRestrictBundle h).left.app _ t') :=
    SSet.Edge.mk ⟨d₀.edge, edge_mem_fullSubcomplex_of_mem d₀
        ((vertex_mem_fullSubcomplex_iff _).1 x.2) (h t')⟩
      (Subtype.ext d₀.src_eq) (Subtype.ext d₀.tgt_eq)
  have hpole : openRestrictPole h ≫ (P.openPolarPart Z u).hom ≫ (P.openForget Z u).hom =
      openRestrictBundle h := by
    rw [← Category.assoc, ← openRestrict_comm h, Category.assoc]
    exact (congrArg (openRestrictBundle h ≫ ·)
      (congrArg InducedCategory.Hom.hom (P.openZero_openForget Z u))).trans (Category.comp_id _)
  obtain ⟨c⟩ := hvz t'
    ⟨b.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hp.1 (op ⦋0⦌)) t').symm⟩
    ((hxy ((openRestrictPole h).left.app _ t')
      ⟨b.ofEq rfl (congrArg (fun m => m.left.app (op ⦋0⦌) t') hpole).symm⟩).map
      (·.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hp.2.1 (op ⦋0⦌)) t').symm))
  obtain ⟨d, -⟩ := InfinityCat.exists_compStruct c I.inv
  exact ⟨d⟩

/-- **Local systems have a one-element smooth atlas and smooth charts at their points over
fields**: at every dg point equivalent to one over a field. -/
theorem exists_isSmoothAtlas_localSystems_and_chartAt (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    {x : (P.openBundles Z u).points _⦋0⦌} {y : (P.openPole Z u).points _⦋0⦌}
    (hx : IsSmoothAtlas (P.openBundles Z u) fun _ : PUnit.{u + 2} => x)
    (hy : IsSmoothAtlas (P.openPole Z u) fun _ : PUnit.{u + 2} => y)
    (hV : HasAffineDiagonal (P.openPolar Z u).proj)
    (hxy : ∀ z : (P.openPole Z u).points _⦋0⦌,
      Nonempty (SSet.Edge x ((Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)).app _ z)) →
        Nonempty (SSet.Edge y z))
    (hfields : ∀ w : DiscretePoint
        ((restrictToDiagram P.bundleDiagram Z).left ≫ (P.bundleStack Z).proj), IsField w.R →
      Nonempty (SSet.Edge
        ((coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u).left.app _ x)
        ((restrictToDiagram P.bundleDiagram Z).left.app _ w.pt))) :
    (∃ v : PUnit.{u + 2} → (localSystems X Z).points _⦋0⦌,
        IsSmoothAtlas (localSystems X Z) v) ∧
      ∀ (t : (localSystems X Z).points _⦋0⦌) (K : CommAlgCat.{u} k), IsField K →
        (localSystems X Z).proj.app _ t = constantVertex K →
        ∀ w : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌,
          Nonempty (hoObj w.1.1 ≅ hoObj t) → Nonempty (SmoothChartAt (localSystems X Z) w) := by
  obtain ⟨v, hv, hvt⟩ := exists_atlas_localSystems_through_fields h hG hx hy hV hxy hfields
  refine ⟨⟨_, hv⟩, fun t K hK ht w hw => ?_⟩
  obtain ⟨d⟩ := hvt t K hK ht
  obtain ⟨i⟩ := hw
  exact nonempty_smoothChartAt (isEquivalence_toAnimated k) (hv.1 ⟨⟩) (edgeClass d ≫ i.inv)

end PoleChart

end LanglandsSpectral

end
