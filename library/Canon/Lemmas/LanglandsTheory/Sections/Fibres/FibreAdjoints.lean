import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.ModuleScalars
import Canon.Lemmas.LanglandsTheory.Sections.Frame
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback

/-!
# Right adjoints on all fibres over tuples without points

Pullback of sheaves from the point has a right adjoint.  Read on the fibre over the module without
labels, then on sections at its one position and then at the module position of any tuple without
points, it gives the right adjoints on all the fibres over these tuples, with counits invertible on
scalars.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.hasFibreRightAdjoints_of_pullback`: the right adjoints.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

attribute [local instance] TwoCells.homCategoryQCat

/-- A functor to which a functor with a right adjoint corresponds under equivalences has a right
adjoint. -/
theorem exists_rightAdjoint_of_model {C D C' D' : SSet.QCat.{w}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (F' : C' ⟶ D') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : InfinityCat.IsEquivalence ΦC.hom) (hD : InfinityCat.IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ G', Nonempty (InfinityCat.Adjunction F' G') := by
  obtain ⟨ΨC, -, ⟨aC⟩, -, ⟨εC⟩⟩ := exists_adjoints_of_isEquivalence hC
  obtain ⟨ΨD, ⟨aD⟩, -, -, -⟩ := exists_adjoints_of_isEquivalence hD
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory F G).1 ⟨adj⟩
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent (f := F ≫ ΦD) (g := ΦC ≫ F') e
  let i : ΨC ≫ F ≫ ΦD ≅ F' := Bicategory.whiskerLeftIso ΨC j ≪≫
    (Bicategory.associator ΨC ΦC F').symm ≪≫ Bicategory.whiskerRightIso εC F' ≪≫
      Bicategory.leftUnitor F'
  obtain ⟨b⟩ := (aC.comp (a.comp aD)).nonempty_of_isoLeft i
  exact ⟨_, (InfinityCat.Adjunction.nonempty_iff_bicategory F' _).2 ⟨b⟩⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (σ₀ : ComposableArrows O 0) (g : W' ⟶ W) (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β')

/-- Sections over a tuple go to the fibre naturally in the points. -/
theorem toFibre_fibreMap :
    toFibre ω β p σ₀ ≫ fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌) =
      pullbackSections p σ₀ g hω hβ ≫ toFibre ω' β' p σ₀ := by
  ext ⟨⟨n⟩⟩ y
  refine Subtype.ext (CorrespondenceSimplex.mk_congr ?_ _ _)
  change partPoints.map g hω _ ≫ toLevel ω σ₀ n ≫
      _ ◁ SSet.yonedaEquiv.symm y ≫ vertexFamily ω β p σ₀ =
    toLevel ω' σ₀ n ≫ _ ◁ SSet.yonedaEquiv.symm ((pullbackSections p σ₀ g hω hβ).app _ y) ≫
      vertexFamily ω' β' p σ₀
  rw [← toPair_middleLevels, ← toPair_middleLevels, ← SSet.yonedaEquiv_symm_comp,
    MarkedPair.whiskerLeft_restrict_sectionFamily (MarkedPair.restriction_family _ _),
    Category.assoc, Category.assoc, reassoc_of% (map_toPair σ₀ g hω n),
    ← whisker_exchange_assoc]

include hβ in
/-- **A right adjoint of pullback on the fibre over a tuple of one colour gives one at its
position.** -/
theorem exists_rightAdjoint_restriction_position [Quasicategory (B ⊗ NFin.{w})]
    [InnerFibration p] (hp : IsCoCartesianFibration p)
    [hP : Quasicategory (tupleFibre ω β p σ₀)] [hQ : Quasicategory (tupleFibre ω' β' p σ₀)]
    {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, s = r)
    {G : (⟨tupleFibre ω' β' p σ₀, hQ⟩ : SSet.QCat.{w}) ⟶ ⟨tupleFibre ω β p σ₀, hP⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌))) G) :
    ∃ G', Nonempty (InfinityCat.Adjunction
      (restrictionFunctor (q := p) (mapPosition σ₀ g hω r)
        (mapPosition_base σ₀ g hω hβ r)) G') := by
  have hiso : ∀ {W : SSet.{w}} (ω : W ⟶ nerve (Operation π)), IsIso (toParts ω σ₀ r) := by
    intro W ω
    have := fun d => (isIso_iff_bijective ((toParts ω σ₀ r).app d)).2 ⟨fun x y h => ?_, fun z => ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · exact eq_of_heq (Sigma.mk.inj ((toParts_bijective ω σ₀ d).1
        (a₁ := ⟨⟨r⟩, x⟩) (a₂ := ⟨⟨r⟩, y⟩) h)).2
    · obtain ⟨⟨⟨s⟩, x⟩, rfl⟩ := (toParts_bijective ω σ₀ d).2 z
      obtain rfl := hr s
      exact ⟨x, rfl⟩
  have := hiso ω
  have := hiso ω'
  obtain ⟨G₁, ⟨adj₁⟩⟩ := exists_rightAdjoint_of_equivalence
    (restrictionFunctor (q := p) (u := vertexBase ω β σ₀) (partPoints.map g hω (constantChain σ₀ 0))
      (partPoints.map_base g hω hβ _)) adj
    (ΦC := ObjectProperty.homMk (toFibre ω β p σ₀))
    (ΦD := ObjectProperty.homMk (toFibre ω' β' p σ₀))
    (LevelFibre.isEquivalence_toFibre ω β p σ₀ hp) (LevelFibre.isEquivalence_toFibre ω' β' p σ₀ hp)
    ((congrArg (AreNaturallyEquivalent · _) (toFibre_fibreMap p σ₀ g hω hβ).symm).mpr
      (areNaturallyEquivalent_refl _))
  refine exists_rightAdjoint_of_model adj₁ _
    (ΦC := restrictionFunctor (toParts ω σ₀ r) rfl) (ΦD := restrictionFunctor (toParts ω' σ₀ r) rfl)
    ((MarkedPair.descends_iff_isEquivalence rfl).1 (MarkedPair.descends_of_isIso hp.1 _))
    ((MarkedPair.descends_iff_isEquivalence rfl).1 (MarkedPair.descends_of_isIso hp.1 _)) ?_
  refine (congrArg (AreNaturallyEquivalent · _) ?_).mpr (areNaturallyEquivalent_refl _)
  simp only [ObjectProperty.homMk_hom]
  rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
  congr 1
  exact (mapPosition_toParts σ₀ g hω r).symm

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The right adjoints on the fibres over tuples without points**, from a right adjoint of
pullback of sheaves from the point. -/
theorem hasFibreRightAdjoints_of_pullback
    (heP : InfinityCat.IsEquivalence (pointFamily.fromComplexes k))
    (heB : InfinityCat.IsEquivalence (spectralFamily.fromSheaves X W))
    {right : (⟨Prestack.QCoh (localSystems X W), heB.1⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨Prestack.QCoh (Prestack.point k), heP.1⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)))) right) :
    HasFibreRightAdjoints X W := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin _
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hp.1
  have := heP.2.1
  have := heB.2.1
  let σ₁ : ComposableArrows HeckeActionOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (moduleObject.{u + 1} 0)
  obtain ⟨G₁, ⟨adj₁⟩⟩ := exists_rightAdjoint_of_model adj
    (ObjectProperty.homMk (fibreMap (pointFamily.toLocalSystems X W)
      (pointFamily.toLocalSystems_proj X W) moduleVertex) :
      (⟨(fibre (pointFamily.proj k) moduleVertex : SSet.{u + 1}), heP.2.1⟩ :
        SSet.QCat.{u + 1}) ⟶ ⟨(fibre (spectralFamily.proj X W) moduleVertex : SSet.{u + 1}),
          heB.2.1⟩)
    (ΦC := ObjectProperty.homMk (pointFamily.fromComplexes k))
    (ΦD := ObjectProperty.homMk (spectralFamily.fromSheaves X W)) heP heB
    ((congrArg (AreNaturallyEquivalent · _) (fromComplexes_toLocalSystems X W).symm).mpr
      (areNaturallyEquivalent_refl _))
  have hmod := exists_rightAdjoint_restriction_position (moduleFamilyProj k) σ₁ (toPointMap X W)
    (toPointMap_operations X W) (toPointMap_algebras X W) hp (r := modulePosition (σ₁.obj 0))
    (hP := heP.2.1) (hQ := heB.2.1) (fun s => Subsingleton.elim (α := Fin 1) _ _) adj₁
  exact fun s hs => exists_fibreRightAdjoint_of_module X W s hs
    (exists_rightAdjoint_positionPullback_of_moduleObject X W s hs.1 hs.2 hmod)

end LanglandsTheory.Sections

end
