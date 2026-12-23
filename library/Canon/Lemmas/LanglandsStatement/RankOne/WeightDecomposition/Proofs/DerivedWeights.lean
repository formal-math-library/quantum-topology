import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitProduct
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.DerivedColimits
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.WeightFunctor

/-!
# The derived category of representations of a diagonalisable group splits into weights

If exact functors from split comodules to split comodules over the ground field have exact right
adjoints and are jointly an equivalence, then the functors that they induce on derived
infinity-categories are jointly an equivalence with the product. In particular the derived
category of comodules over `k[X]` is the product over `X` of derived categories of vector spaces.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isEquivalence_pi_lift`
* `DerivedGeometry.IsDerivedRepresentationCategory.exists_weight_decomposition`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

open ComoduleTuple CobordismGeneral.Localisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- Quasi-isomorphisms of complexes come from quasi-isomorphisms of tuples of one complex. -/
private theorem pointQuasiIsos_inv_map {H : Type u} [CommRing H] [Bialgebra k H]
    {K K' : CochainComplex (Comod.{u, u, u} k H) ℤ} (f : K ⟶ K') (hf : QuasiIso f) :
    pointQuasiIsos k H ((toCochainFunctor k H).inv.map f) :=
  ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (toCochainFunctor k H).asEquivalence.counitIso).app
      (Arrow.mk f))).2 hf

/-- Complexes of comodules, seen in the derived category, are a localisation. -/
theorem isLocalization_toCochainFunctor_comp_Q {H : Type u} [CommRing H]
    [Bialgebra k H] [HasDerivedCategory.{u + 1} (Comod.{u, u, u} k H)] :
    (toCochainFunctor k H ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k H) :=
  let W := HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)
  let E := (toCochainFunctor k H).asEquivalence
  Functor.IsLocalization.of_equivalence_source DerivedCategory.Q W _ _ E.symm
    (fun _ _ f hf => MorphismProperty.le_isoClosure _ _ (pointQuasiIsos_inv_map f hf))
    (fun _ _ _ hf => Localization.inverts DerivedCategory.Q W _ hf)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _)

/-- Exact functors with exact right adjoints that are jointly an equivalence of comodule
categories give jointly an equivalence of derived infinity-categories. -/
theorem exists_isEquivalence_pi_lift (h : IsDerivedRepresentationCategory k H p l)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀) {I : Type}
    (w : I → (Comod.{u, u, u} k H ⥤ Comod.{u, u, u} k k)) [∀ χ, (w χ).Additive]
    [∀ χ, PreservesFiniteLimits (w χ)] [∀ χ, PreservesFiniteColimits (w χ)]
    [SplitMonoCategory (Comod.{u, u, u} k H)] [SplitMonoCategory (Comod.{u, u, u} k k)]
    (hw : (Functor.pi' w).IsEquivalence)
    (hadj : ∀ χ, ∃ r, Nonempty (w χ ⊣ r) ∧ PreservesFiniteLimits r ∧ PreservesFiniteColimits r) :
    ∃ (a : nerve (Point k H) ⟶ (underlying p : SSet.{u + 1}))
      (b : nerve (Point k k) ⟶ (underlying p₀ : SSet.{u + 1}))
      (Φ : I → ((underlying p : SSet.{u + 1}) ⟶ (underlying p₀ : SSet.{u + 1}))),
      a ≫ (underlying p).ι =
          nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫ l ∧
      b ≫ (underlying p₀).ι =
          nerveMap (Functor.Fiber.fiberInclusion : Point k k ⥤ ComoduleTuple k k) ≫ l₀ ∧
      IsEquivalence (Pi.lift Φ) ∧
      ∀ χ, AreNaturallyEquivalent (a ≫ Φ χ)
        (nerveMap (toCochainFunctor k H ⋙ (w χ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (toCochainFunctor k k).inv) ≫ b) := by
  obtain ⟨m, hm, hl⟩ := id h
  obtain ⟨m₀, hm₀, hl₀⟩ := id h₀
  have : Quasicategory (underlying p : SSet.{u + 1}) := hl.1
  have : Quasicategory (underlying p₀ : SSet.{u + 1}) := hl₀.1
  have : Quasicategory (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  have : Quasicategory (underlying (ComoduleTuple.proj k k) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k k)
  let a := (underlyingIso k H).hom ≫ m
  let b := (underlyingIso k k).hom ≫ m₀
  have ha : IsLocalizationAt (nerveEdges (pointQuasiIsos k H)) a :=
    isLocalizationAt_iso_comp (underlyingIso k H) (fun e => mem_quasiIsoEdges_iff e)
      (isLocalizationAt_mem_of_isLocalization hl)
  have hb : IsLocalizationAt (nerveEdges (pointQuasiIsos k k)) b :=
    isLocalizationAt_iso_comp (underlyingIso k k) (fun e => mem_quasiIsoEdges_iff e)
      (isLocalizationAt_mem_of_isLocalization hl₀)
  let E := (toCochainFunctor k H).asEquivalence
  let E₀ := (toCochainFunctor k k).asEquivalence
  let wP := fun χ => toCochainFunctor k H ⋙
    (w χ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ (toCochainFunctor k k).inv
  have hwP : ∀ χ ⦃X Y : Point k H⦄ (f : X ⟶ Y), pointQuasiIsos k H f →
      pointQuasiIsos k k ((wP χ).map f) := fun χ X Y f (hf : QuasiIso _) =>
    pointQuasiIsos_inv_map
      (((w χ).mapHomologicalComplex _).map ((toCochainFunctor k H).map f))
      (HomologicalComplex.quasiIso_map_of_preservesHomology _ (w χ))
  have hext : ∀ χ, ∃ Φ : (underlying p : SSet.{u + 1}) ⟶ (underlying p₀ : SSet.{u + 1}),
      AreNaturallyEquivalent (a ≫ Φ) (nerveMap (wP χ) ≫ b) := fun χ => by
    obtain ⟨Φ, hΦ⟩ := exists_extension ha ‹Quasicategory (underlying p₀ : SSet.{u + 1})›
      (nerveMap (wP χ) ≫ b) fun e he => hb.1 _ (hwP χ _ he)
    exact ⟨Φ, areNaturallyEquivalent_of_natEquiv hΦ⟩
  choose Φ hΦ using hext
  refine ⟨a, b, Φ, ?_, ?_, ?_, hΦ⟩
  · rw [Category.assoc, hm, ← Category.assoc, underlyingIso_hom_ι]
  · rw [Category.assoc, hm₀, ← Category.assoc, underlyingIso_hom_ι]
  have hpres : ∀ χ (K : SSet.{u + 1}), InfinityCat.PreservesColimitsOfShape K (Φ χ) := by
    intro χ K
    obtain ⟨r, ⟨adj⟩, hrl, hrr⟩ := hadj χ
    have := adj.right_adjoint_additive
    let LA : SSet.QCat.{u + 1} := ⟨_, ‹Quasicategory (underlying p : SSet.{u + 1})›⟩
    let LB : SSet.QCat.{u + 1} := ⟨_, ‹Quasicategory (underlying p₀ : SSet.{u + 1})›⟩
    let a' : nerveQCat (Point k H) ⟶ LA := ObjectProperty.homMk a
    let b' : nerveQCat (Point k k) ⟶ LB := ObjectProperty.homMk b
    exact preservesColimitsOfShape_of_localization (i := a') (j := b') ha hb
      (E.toAdjunction.comp (adj.mapComplexes.comp E₀.symm.toAdjunction)) (hwP χ)
      (fun X Y f (hf : QuasiIso _) =>
        pointQuasiIsos_inv_map
          ((r.mapHomologicalComplex _).map ((toCochainFunctor k k).map f))
          (HomologicalComplex.quasiIso_map_of_preservesHomology _ r))
      (Φ := (ObjectProperty.homMk (Φ χ) : LA ⟶ LB)) (hΦ χ) K
  let LA : SSet.QCat.{u + 1} := ⟨_, ‹Quasicategory (underlying p : SSet.{u + 1})›⟩
  have hPi : Quasicategory (∏ᶜ fun _ : I => (underlying p₀ : SSet.{u + 1})) := inferInstance
  let LP : SSet.QCat.{u + 1} := ⟨_, hPi⟩
  refine isEquivalence_of_homotopyCategory (ObjectProperty.homMk (Pi.lift Φ) : LA ⟶ LP)
    h.hasColimitsOfShape_boundary
    (fun n => preservesColimitsOfShape_pi_lift Φ fun χ => hpres χ _)
    (isEquivalence_mapHomotopyCategory_pi_lift Φ ?_)
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (Comod.{u, u, u} k k)
  let G := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map a)
  let G₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map b)
  have : G.IsLocalization (pointQuasiIsos k H) := isLocalization_nerveToHo_comp ha
  have : G₀.IsLocalization (pointQuasiIsos k k) := isLocalization_nerveToHo_comp hb
  have : (toCochainFunctor k H ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k H) :=
    isLocalization_toCochainFunctor_comp_Q
  have : (toCochainFunctor k k ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k k) :=
    isLocalization_toCochainFunctor_comp_Q
  let e := Localization.uniq G (toCochainFunctor k H ⋙ DerivedCategory.Q) (pointQuasiIsos k H)
  let e₀ := Localization.uniq G₀ (toCochainFunctor k k ⋙ DerivedCategory.Q) (pointQuasiIsos k k)
  let σ : G ⋙ e.functor ≅ toCochainFunctor k H ⋙ DerivedCategory.Q :=
    Localization.compUniqFunctor _ _ _
  let σ₀ : G₀ ⋙ e₀.functor ≅ toCochainFunctor k k ⋙ DerivedCategory.Q :=
    Localization.compUniqFunctor _ _ _
  let M := fun χ => mapHomotopyCategory ((truncation 2).map (Φ χ))
  let T := fun χ => e.functor ⋙ (w χ).mapDerivedCategory ⋙ e₀.inverse
  have hMT : ∀ χ, Nonempty (T χ ≅ M χ) := fun χ => by
    obtain ⟨θ⟩ := (hΦ χ).nonempty_iso_hoFunctor
    let θ' : G ⋙ M χ ≅ wP χ ⋙ G₀ :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft nerveToHo
          (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a (Φ χ))).symm ≪≫ θ ≪≫
            eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (nerveMap (wP χ)) b))) ≪≫
        eqToIso (congrArg (fun Z => Z ⋙ mapHomotopyCategory ((truncation 2).map b))
          (nerveToHo_comp_nerveMap (wP χ))) ≪≫ Functor.associator _ _ _
    let τ : G ⋙ T χ ≅ G ⋙ M χ :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (toCochainFunctor k H)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (w χ).mapDerivedCategoryFactors e₀.inverse ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
            ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E₀.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft E₀.inverse
                ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ₀.symm e₀.inverse ≪≫
                  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G₀ e₀.unitIso.symm ≪≫
                  Functor.rightUnitor G₀))) ≪≫
      Functor.isoWhiskerLeft (toCochainFunctor k H) (Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ θ'.symm
    let : Localization.Lifting G (pointQuasiIsos k H) (G ⋙ M χ) (T χ) := ⟨τ⟩
    let : Localization.Lifting G (pointQuasiIsos k H) (G ⋙ M χ) (M χ) := ⟨Iso.refl _⟩
    exact ⟨Localization.liftNatIso G (pointQuasiIsos k H) (G ⋙ M χ) (G ⋙ M χ) _ _ (Iso.refl _)⟩
  have := DerivedCategory.isEquivalence_pi'_mapDerivedCategory w hw
  let P : (I → DerivedCategory (Comod.{u, u, u} k k)) ⥤
      (I → ((truncation 2).obj (underlying p₀ : SSet.{u + 1})).HomotopyCategory) :=
    Functor.pi fun _ : I => e₀.inverse
  have : P.IsEquivalence :=
    { faithful := ⟨fun h => funext fun χ => e₀.inverse.map_injective (congrFun h χ)⟩
      full := ⟨fun g => ⟨fun χ => e₀.inverse.preimage (g χ),
        funext fun χ => e₀.inverse.map_preimage (g χ)⟩⟩
      essSurj := ⟨fun Y => ⟨fun χ => e₀.functor.obj (Y χ),
        ⟨Pi.isoMk fun χ => (e₀.unitIso.app (Y χ)).symm⟩⟩⟩ }
  have : (Functor.pi' T).IsEquivalence := inferInstanceAs
    (e.functor ⋙ Functor.pi' (fun χ => (w χ).mapDerivedCategory) ⋙ P).IsEquivalence
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents
    (fun X => Pi.isoMk fun χ => (hMT χ).some.app X)
    (fun f => funext fun χ => (hMT χ).some.hom.naturality f) : Functor.pi' T ≅ Functor.pi' M)

/-- **The derived category of comodules over `k[X]` is the product over the weights of derived
categories of vector spaces.** -/
theorem exists_weight_decomposition {X : Type} [AddCommMonoid X]
    {l' : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l')
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀) :
    ∃ Φ : X → ((underlying p : SSet.{u + 1}) ⟶ (underlying p₀ : SSet.{u + 1})),
      IsEquivalence (Pi.lift Φ) := by
  obtain ⟨w, hw, hw'⟩ := Comod.exists_weightFunctor k X
  have := fun χ => (hw' χ).2.1
  have := fun χ => (hw' χ).2.2.1
  have := fun χ => (hw' χ).2.2.2.1
  have := Comod.splitMonoCategory_monoidAlgebra k X
  have := Comod.splitMonoCategory_ground k
  obtain ⟨-, -, Φ, -, -, hΦ, -⟩ :=
    exists_isEquivalence_pi_lift h h₀ w hw fun χ => (hw' χ).2.2.2.2
  exact ⟨Φ, hΦ⟩

end DerivedGeometry.IsDerivedRepresentationCategory

end
