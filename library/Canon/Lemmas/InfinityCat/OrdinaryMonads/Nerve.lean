import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Maps between quasicategories and nerves of categories

A map from a simplicial set to the nerve of a category is a functor from the homotopy category of
the simplicial set to the category.  An adjunction of functors gives one between the nerves; an
adjunction between a quasicategory and the nerve of a category gives one between its homotopy
category and the category.

## Main definitions and results

* `InfinityCat.OrdinaryMonads.nerveQCatAdjunction`: the adjunction of nerves of an adjunction.
* `InfinityCat.OrdinaryMonads.rightIndexAdjunction`,
  `InfinityCat.OrdinaryMonads.leftIndexAdjunction`: the adjunctions with the homotopy category.
* `InfinityCat.OrdinaryMonads.exists_map_of_functor`: the map to a nerve of a functor.
* `InfinityCat.OrdinaryMonads.bijective_comp_indexFunctor`: universal arrows.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat.OrdinaryMonads

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-! ### Adjunctions -/

/-- The adjunction between nerves given by an adjunction of functors. -/
def nerveQCatAdjunction {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) :
    InfinityCat.Adjunction (nerveQCatMap F) (nerveQCatMap G) where
  unit := nerveHomotopy a.unit
  counit := nerveHomotopy a.counit
  ι₀_unit := ι₀_nerveHomotopy _
  ι₁_unit := ι₁_nerveHomotopy _
  ι₀_counit := ι₀_nerveHomotopy _
  ι₁_counit := ι₁_nerveHomotopy _
  left_triangle := (exists_prisms_of_adjunction a).1
  right_triangle := (exists_prisms_of_adjunction a).2

/-- The functor of the nerve of a functor is that functor. -/
theorem nerveToHo_comp_indexFunctor_nerveMap (F : C ⥤ D) :
    nerveToHo ⋙ indexFunctor (nerveMap F) = F :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (indexFunctor_map (nerveMap F) (nerve.edgeMk f)).trans
      (nerve.homEquiv_edgeMk_map_nerveMap f F)

/-- A category is the homotopy category of its nerve. -/
instance isEquivalence_nerveToHo : (nerveToHo (C := C)).IsEquivalence where
  faithful := Functor.Faithful.of_comp_eq (nerveToHo_comp_indexFunctor_nerveMap (𝟭 C))
  full := ⟨fun f => by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨x, rfl⟩ := (nerveEquiv (C := C)).symm.surjective x
    exact ⟨x, ⟨Iso.refl _⟩⟩⟩

/-- The functor of the identity of a nerve is inverse to the one to the homotopy category. -/
def invNerveToHo : (nerveToHo (C := C)).inv ≅ indexFunctor (𝟙 (nerve C)) :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
      (eqToIso (nerveToHo_comp_indexFunctor_nerveMap (𝟭 C)).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (nerveToHo (C := C)).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _

variable {X : SSet.QCat.{max u v}}

/-- A right adjoint map to the nerve of a category is a right adjoint functor on the homotopy
category. -/
def rightIndexAdjunction {F : nerveQCat C ⟶ X} {G : X ⟶ nerveQCat C}
    (a : InfinityCat.Adjunction F G) : nerveToHo ⋙ HoCat.functor F ⊣ indexFunctor G.hom :=
  ((nerveToHo (C := C)).asEquivalence.toAdjunction.comp
    a.homotopyCategoryAdjunction).ofNatIsoRight
      (Functor.isoWhiskerLeft (HoCat.functor G) invNerveToHo ≪≫
        eqToIso (mapHomotopyCategory_comp_indexFunctor (𝟙 (nerve C)) G.hom))

/-- A left adjoint map to the nerve of a category is a left adjoint functor on the homotopy
category. -/
def leftIndexAdjunction {F : X ⟶ nerveQCat C} {G : nerveQCat C ⟶ X}
    (a : InfinityCat.Adjunction F G) : indexFunctor F.hom ⊣ nerveToHo ⋙ HoCat.functor G :=
  (a.homotopyCategoryAdjunction.comp
    (nerveToHo (C := C)).asEquivalence.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerLeft (HoCat.functor F) invNerveToHo ≪≫
        eqToIso (mapHomotopyCategory_comp_indexFunctor (𝟙 (nerve C)) F.hom))

/-! ### Maps to nerves -/

variable {Y : SSet.{max u v}}

/-- Naturally equivalent maps of nerves are the nerves of isomorphic functors. -/
theorem exists_iso_of_areNaturallyEquivalent {f g : nerve C ⟶ nerve D}
    (h : AreNaturallyEquivalent f g) :
    ∃ (F G : C ⥤ D) (_ : F ≅ G), f = nerveMap F ∧ g = nerveMap G := by
  obtain ⟨h, h₀, h₁, hi⟩ := h
  let F := functorOfNerveMap f
  let G := functorOfNerveMap g
  have hF : nerveMap F = f := nerveMap_functorOfNerveMap f
  have hG : nerveMap G = g := nerveMap_functorOfNerveMap g
  obtain ⟨α, rfl⟩ : ∃ α : F ⟶ G, h = nerveHomotopy α :=
    ⟨_, eq_nerveHomotopy h (h₀.trans hF.symm) (h₁.trans hG.symm)⟩
  have hα : IsIso α :=
    (NatTrans.isIso_iff_isIso_app α).2 ((isInvertibleTransformation_nerveHomotopy_iff α).1 hi)
  exact ⟨F, G, asIso α, hF.symm, hG.symm⟩

/-- A universal arrow to a map to a nerve is one to the functor on the homotopy category. -/
theorem bijective_comp_indexFunctor [Quasicategory Y] {U : Y ⟶ nerve C} {c : (nerve C) _⦋0⦌}
    {d : Y _⦋0⦌} {e : Edge c (U.app _ d)} (he : IsUniversalArrow U e)
    (y : ((truncation 2).obj Y).HomotopyCategory) :
    Function.Bijective fun g : HomotopyCategory.mk d ⟶ y =>
      nerve.homEquiv e ≫ (indexFunctor U).map g := by
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  have key : ∀ g : Edge d y, nerve.homEquiv e ≫
      (indexFunctor U).map (HomotopyCategory.homMk g.toTruncated) =
        nerve.homEquiv e ≫ nerve.homEquiv (g.map U) :=
    fun g => congrArg (nerve.homEquiv e ≫ ·) (indexFunctor_map U g)
  refine ⟨fun g₁ g₂ h => ?_, fun f => ?_⟩
  · obtain ⟨g₁, rfl⟩ := TwoCells.exists_homMk_eq g₁
    obtain ⟨g₂, rfl⟩ := TwoCells.exists_homMk_eq g₂
    have h' := (key g₁).symm.trans (h.trans (key g₂))
    obtain ⟨f, hf⟩ := nerve.homEquiv.surjective (nerve.homEquiv e ≫ nerve.homEquiv (g₂.map U))
    exact he.homotopic ((nonempty_compStruct_iff_homEquiv _ _ _).2 (h'.trans hf.symm))
      ((nonempty_compStruct_iff_homEquiv _ _ _).2 hf.symm)
  · obtain ⟨f, rfl⟩ := nerve.homEquiv.surjective f
    obtain ⟨g, hg⟩ := he.exists_compStruct f
    exact ⟨HomotopyCategory.homMk g.toTruncated,
      (key g).trans ((nonempty_compStruct_iff_homEquiv _ _ _).1 hg)⟩

/-- The arrow of an edge moved along an equality of its target. -/
theorem homEquiv_eq_comp_eqToHom {a b b' : (nerve C) _⦋0⦌} (h : b = b') (e : Edge a b)
    (e' : Edge a b') (he : e'.edge = e.edge) :
    nerve.homEquiv e' = nerve.homEquiv e ≫ eqToHom (congrArg nerveEquiv h) := by
  subst h
  obtain rfl : e' = e := Edge.ext he
  exact (Category.comp_id _).symm

/-- A functor out of the homotopy category of a simplicial set is a map to the nerve, which lies
over the maps that the functor lies over. -/
theorem exists_map_of_functor (Φ : ((truncation 2).obj Y).HomotopyCategory ⥤ D) :
    ∃ L : Y ⟶ nerve D,
      (∀ {x y : Y _⦋0⦌} (e : Edge x y), L.app (op ⦋1⦌) e.edge =
        ComposableArrows.mk₁ (Φ.map (HomotopyCategory.homMk e.toTruncated))) ∧
      ∀ (G : D ⥤ C) (U : Y ⟶ nerve C), Φ ⋙ G = indexFunctor U → L ≫ nerveMap G = U := by
  obtain ⟨η, hη⟩ := exists_toNerve_homotopyCategory Y
  let N : nerve ((truncation 2).obj Y).HomotopyCategory ⟶ nerve D :=
    { app := fun _ => ↾fun s => s ⋙ Φ
      naturality := fun _ _ _ => rfl }
  have hL : ∀ {x y : Y _⦋0⦌} (e : Edge x y), (η ≫ N).app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (Φ.map (HomotopyCategory.homMk e.toTruncated)) := fun e => by
    have h : η.app (op ⦋1⦌) e.edge =
        ComposableArrows.mk₁ (HomotopyCategory.homMk e.toTruncated) := by
      refine Eq.trans ?_ (congrArg ComposableArrows.arrowEquiv.symm (hη e))
      exact ((nerve.mk₁_homEquiv_apply (e.map η)).trans (ComposableArrows.mk₁_hom _)).symm
    refine (congrArg (N.app (op ⦋1⦌)) h).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨η ≫ N, hL, fun G U h => hom_ext_of_app_one fun s => ?_⟩
  refine (congrArg ((nerveMap G).app (op ⦋1⦌)) (hL (Edge.mk' s))).trans ?_
  refine (nerveMap_app_mk₁ G _).trans (Eq.trans ?_ (mk₁_arrowBelow U (Edge.mk' s)))
  refine Eq.trans ?_ (congrArg ComposableArrows.mk₁ (indexFunctor_map U (Edge.mk' s)))
  exact congrArg (fun F : ((truncation 2).obj Y).HomotopyCategory ⥤ C =>
    ComposableArrows.mk₁ (F.map (HomotopyCategory.homMk (Edge.mk' s).toTruncated))) h

end InfinityCat.OrdinaryMonads
