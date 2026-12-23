import Canon.InfinityCat.FamilyColimit
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.ColimitFamilyTwoCells
import Canon.Lemmas.InfinityCat.FamilyCocone
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.ColimitSections
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The universal property of a colimit of a family

Let `p : R ⟶ S` and `j : R ⟶ C` be maps such that `(p, j)` has a right adjoint and every object
of `C` is, by the counit, the colimit over `S` of the images of its values.  For an infinity-
category `E` with colimits of shape `S` composition with `j`, from `Fun(C, E)` to `Fun(R, E)`,
has a left adjoint, and it is fully faithful on the maps that preserve those colimits.  So `j`
has the universal property of a colimit in `Pr^L` as soon as every cocone extends to a colimit
preserving map (Lurie, *Higher topos theory*, Corollary 3.3.4.3 and Proposition 4.3.2.17).

## Main results

* `InfinityCat.exists_adjunction_funQCatPre`: the left adjoint of composition with `j`.
* `InfinityCat.bijective_funQCatPre`: full faithfulness at colimit preserving maps.
* `InfinityCat.exists_isEquivalence_familyCocones`: the universal property.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

section Shape

/-- Maps out of a product are families of maps indexed by the first factor. -/
def curryShapeIso (S X E : SSet.{u}) :
    (ihom (S ⊗ X)).obj E ≅ (ihom S).obj ((ihom X).obj E) where
  hom := MonoidalClosed.curry (MonoidalClosed.curry
    (parameterToShape S X _ ≫ (ihom.ev (S ⊗ X)).app E))
  inv := MonoidalClosed.curry
    (parameterLast S X _ ≫ MonoidalClosed.uncurry ((ihom.ev S).app ((ihom X).obj E)))
  hom_inv_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_parameterLast_uncurry, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev]
    rfl
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_curry_parameterToShape, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry]
    rfl

/-- A constant family of maps is a map that ignores the first factor. -/
theorem constFunctor_curryShapeIso_inv (S X E : SSet.{u}) :
    constFunctor S ((ihom X).obj E) ≫ (curryShapeIso S X E).inv =
      (MonoidalClosed.pre (snd S X)).app E := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, curryShapeIso, MonoidalClosed.uncurry_curry,
    whiskerLeft_parameterLast_uncurry, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq ((MonoidalClosed.pre (snd S X)).app E), whiskerLeft_pre_ev]
  ext d ⟨⟨s, x⟩, f⟩
  rfl

/-- The component at a map of a transformation of precompositions is the transformation followed
by the map. -/
theorem lift_const_mapVertex_precompTransformation {X Y Z : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y)
    (f : Y ⟶ Z) :
    SSet.yonedaEquiv (lift (SSet.const (MapEdge.mapVertex f)) (𝟙 Δ[1]) ≫
      precompTransformation Z h) = TwoCells.funSimplex (h ≫ f) := by
  refine SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_)
  rw [Equiv.symm_apply_apply, uncurry_yonedaEquiv_symm_funSimplex]
  refine (MonoidalClosed.uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_)
  ext d ⟨x, t⟩
  rfl

end Shape

/-- A bijection of morphisms along a functor only depends on the functor. -/
private theorem bijective_map_of_eq {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    (h : F = G) {a b : A} (hF : Function.Bijective (F.map : (a ⟶ b) → _)) :
    Function.Bijective (G.map : (a ⟶ b) → _) := by
  subst h
  exact hF

/-- An arrow to a value of a right adjoint whose transpose is invertible is universal. -/
private theorem bijective_comp_map {A B : Type*} [Category A] [Category B] {F : A ⥤ B}
    {G : B ⥤ A} (a : F ⊣ G) {X : A} {x : B} (e : X ⟶ G.obj x)
    (he : IsIso ((a.homEquiv X x).symm e)) (z : B) :
    Function.Bijective fun w : x ⟶ z => e ≫ G.map w := by
  let f := (a.homEquiv X x).symm e
  have h : Function.Bijective fun w : x ⟶ z => f ≫ w :=
    ⟨fun _ _ h => (cancel_epi f).1 h, fun v => ⟨inv f ≫ v, IsIso.hom_inv_id_assoc _ _⟩⟩
  refine (congrArg Function.Bijective (show (fun w : x ⟶ z => e ≫ G.map w) =
    (a.homEquiv X z) ∘ (fun w => f ≫ w) from ?_)).mpr ((a.homEquiv X z).bijective.comp h)
  funext w
  exact ((a.homEquiv_naturality_right f w).trans
    (congrArg (· ≫ G.map w) ((a.homEquiv X x).apply_symm_apply e))).symm

/-- A composite with a right adjoint is bijective on morphisms out of an object whose counit is,
up to a fully faithful functor and an isomorphism, a universal arrow. -/
private theorem bijective_map_of_counit {A AS B P : Type*} [Category A] [Category AS]
    [Category B] [Category P] {c : A ⥤ AS} {I : AS ⥤ B} {F : P ⥤ B} {G : B ⥤ P} (a : F ⊣ G)
    [I.Full] [I.Faithful] {x z : A} {m : AS} (e : m ⟶ c.obj x)
    (he : Function.Bijective fun w : x ⟶ z => e ≫ c.map w)
    (i : F.obj (G.obj (I.obj (c.obj x))) ⟶ I.obj m) (hiso : IsIso i)
    (hi : i ≫ I.map e = a.counit.app (I.obj (c.obj x))) :
    Function.Bijective ((c ⋙ I ⋙ G).map : (x ⟶ z) → _) := by
  have h : Function.Bijective fun w : x ⟶ z => i ≫ I.map (e ≫ c.map w) :=
    Function.Bijective.comp (g := fun v => i ≫ v)
      ⟨fun _ _ h => (cancel_epi i).1 h, fun v => ⟨inv i ≫ v, IsIso.hom_inv_id_assoc _ _⟩⟩
      (((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _).comp he)
  refine (congrArg Function.Bijective (show ((c ⋙ I ⋙ G).map : (x ⟶ z) → _) =
    (a.homEquiv _ _) ∘ fun w : x ⟶ z => i ≫ I.map (e ≫ c.map w) from ?_)).mpr
      ((a.homEquiv _ _).bijective.comp h)
  funext w
  refine (Equiv.symm_apply_eq (a.homEquiv _ _)).1 ?_
  dsimp only [Functor.comp_map, Function.comp_apply]
  rw [Functor.map_comp, reassoc_of% hi, a.homEquiv_counit]
  exact a.counit_naturality _

/-- Induced functors of homotopy categories compose. -/
private theorem functor_comp {A B D : SSet.QCat.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    HoCat.functor (f ≫ g) = HoCat.functor f ⋙ HoCat.functor g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f.hom g.hom)

/-- Inverse maps induce equivalences of homotopy categories. -/
private theorem isEquivalence_functor_of_inverse {A B : SSet.QCat.{u}} (f : A ⟶ B) (g : B ⟶ A)
    (hfg : f ≫ g = 𝟙 A) (hgf : g ≫ f = 𝟙 B) : (HoCat.functor f).IsEquivalence :=
  have hid : ∀ X : SSet.QCat.{u}, HoCat.functor (𝟙 X) = 𝟭 _ := fun X =>
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id X.obj)
  CategoryTheory.Functor.IsEquivalence.mk' (HoCat.functor g)
    (eqToIso (by rw [← functor_comp, hfg, hid]))
    (eqToIso (by rw [← functor_comp, hgf, hid]))

section Colimit

variable {K : SSet.{u}} {E : SSet.QCat.{u}}

/-- Maps out of a colimit are arrows out of its diagram to constant diagrams. -/
theorem IsColimitCocone.bijective_homMk_comp (hE : HasColimitsOfShape K E.obj)
    {m : (funQCat K E).obj _⦋0⦌} {x z : E.obj _⦋0⦌}
    (e : Edge m ((constFunctor K E.obj).app _ x))
    (hh : IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)) x) :
    Function.Bijective fun w : Truncated.HomotopyCategory.mk (V := (truncation 2).obj E.obj) x ⟶
        Truncated.HomotopyCategory.mk z =>
      Truncated.HomotopyCategory.homMk e.toTruncated ≫
        (HoCat.functor (constQCatMap K E)).map w := by
  have := E.property
  obtain ⟨colim, ⟨b⟩⟩ := exists_adjunction_constFunctor hE
  let b' := b.homotopyCategoryAdjunction
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq (E := E.obj) (x := colim.hom.app _ m) (y := x)
    ((b'.homEquiv (Truncated.HomotopyCategory.mk m) (Truncated.HomotopyCategory.mk x)).symm
      (Truncated.HomotopyCategory.homMk e.toTruncated))
  have hi : IsInvertibleEdge u :=
    (IsColimitCocone.iff_isInvertibleEdge_of_homMk_comp _ e u
      ((congrArg (fun v => _ ≫ (HoCat.functor (constQCatMap K E)).map v) hu).trans
        ((b'.homEquiv_unit _ _ _).symm.trans ((b'.homEquiv _ _).apply_symm_apply _)))
      (b.isColimitCocone_unitEdge m)).1 hh
  exact bijective_comp_map b' _ (hu ▸ (isInvertibleEdge_iff_isIso_class u).1 hi) _

end Colimit

section Precomposition

variable {S R C E : SSet.QCat.{u}} {p : R.obj ⟶ S.obj} {j : R ⟶ C} {G : timesQCat S C ⟶ R}

/-- Composition with `j` is composition with `(p, j)` on families that are constant along the
base. -/
private theorem constQCatMap_comp_pre :
    constQCatMap S.obj (funQCat C.obj E) ≫
        ((ObjectProperty.homMk (curryShapeIso S.obj C.obj E.obj).inv :
            funQCat S.obj (funQCat C.obj E) ⟶ funQCat (timesQCat S C).obj E) ≫
          funQCatPre E (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C)) =
      funQCatPre E j := by
  refine InducedCategory.hom_ext ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (constFunctor_curryShapeIso_inv S.obj C.obj E.obj)).trans ?_)
  refine (NatTrans.congr_app (MonoidalClosed.pre_map (lift p j.hom) (snd S.obj C.obj)).symm
    E.obj).trans ?_
  exact congrArg (fun a => (MonoidalClosed.pre a).app E.obj) (lift_snd _ _)

/-- **The left adjoint of composition with `j`.** -/
theorem exists_adjunction_funQCatPre
    (adj : Adjunction (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C) G)
    (hE : HasColimitsOfShape S.obj (funQCat C.obj E).obj) :
    ∃ Ψ : funQCat R.obj E ⟶ funQCat C.obj E, Nonempty (Adjunction Ψ (funQCatPre E j)) := by
  obtain ⟨colim, ⟨b⟩⟩ := exists_adjunction_constFunctor hE
  let φ := curryShapeIso S.obj C.obj E.obj
  obtain ⟨a⟩ := Adjunction.nonempty_comp (adj.precomposition E)
    (Adjunction.ofIso (C := funQCat (timesQCat S C).obj E) (D := funQCat S.obj (funQCat C.obj E))
      (ObjectProperty.homMk φ.hom) (ObjectProperty.homMk φ.inv) φ.hom_inv_id φ.inv_hom_id)
  obtain ⟨c⟩ := Adjunction.nonempty_comp a b
  exact ⟨_, ⟨constQCatMap_comp_pre (E := E) (p := p) (j := j) ▸ c⟩⟩

/-- **A right adjoint on constant diagrams.**  Let `φ` identify the target of an adjunction
`F ⊣ G'` with the diagrams in `A`.  Composition of constant diagrams with `G'` is bijective on
morphisms out of an object whose counit arrow is a colimit cocone. -/
private theorem bijective_map_constQCatMap_comp {K : SSet.{u}} {A B P : SSet.QCat.{u}}
    (hA : HasColimitsOfShape K A.obj) (H : B ⟶ funQCat K A) (Hi : funQCat K A ⟶ B)
    (hH : H ≫ Hi = 𝟙 B) (hH' : Hi ≫ H = 𝟙 _) {F : P ⟶ B} {G' : B ⟶ P} (a : Adjunction F G')
    (x z : A.obj _⦋0⦌)
    (hcol : IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (H.hom.app _ (TwoCells.componentEdge (f := G' ≫ F) (g := 𝟙 B) a.counit a.ι₀_counit
        a.ι₁_counit (Hi.hom.app _ ((constFunctor K A.obj).app _ x))).edge))) x) :
    Function.Bijective ((HoCat.functor (constQCatMap K A ≫ Hi ≫ G')).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj A.obj) x ⟶
        Truncated.HomotopyCategory.mk z) → _) := by
  have := A.property
  have := B.property
  have := isEquivalence_functor_of_inverse Hi H hH' hH
  let y := (constFunctor K A.obj).app _ x
  let ε := TwoCells.componentEdge (f := G' ≫ F) (g := 𝟙 B) a.counit a.ι₀_counit a.ι₁_counit
    (Hi.hom.app _ y)
  let n := (G' ≫ F).hom.app _ (Hi.hom.app _ y)
  let e₁ : Edge (X := (funQCat K A).obj) (H.hom.app _ n) y := (ε.map H.hom).ofEq rfl
    (congrArg (fun f : funQCat K A ⟶ funQCat K A => f.hom.app _ y) hH')
  let a' := a.homotopyCategoryAdjunction
  have hsrc : Hi.hom.app _ (H.hom.app _ n) = n :=
    congrArg (fun f : B ⟶ B => f.hom.app _ n) hH
  have h₀ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B.obj) n =
      Truncated.HomotopyCategory.mk (Hi.hom.app _ (H.hom.app _ n)) :=
    congrArg Truncated.HomotopyCategory.mk hsrc.symm
  have key : eqToHom h₀ ≫ Truncated.HomotopyCategory.homMk (e₁.map Hi.hom).toTruncated =
      Truncated.HomotopyCategory.homMk ε.toTruncated :=
    ((congrArg (eqToHom h₀ ≫ ·) (Category.comp_id _)).symm.trans
      (TwoCells.eqToHom_homMk_eqToHom (E := B.obj) (e₁.map Hi.hom).toTruncated
        ε.toTruncated (congrArg (fun f : B ⟶ B => f.hom.app _ ε.edge) hH) h₀ rfl))
  exact bijective_map_of_eq
    ((functor_comp _ _).trans (congrArg (_ ⋙ ·) (functor_comp Hi G'))).symm
    (bijective_map_of_counit (c := HoCat.functor (constQCatMap K A)) (I := HoCat.functor Hi) a'
      _ (IsColimitCocone.bijective_homMk_comp hA e₁ hcol) (eqToHom h₀)
      (eqToIso h₀).isIso_hom key)

/-- The counit arrow at a map that ignores the base is the counit followed by the map. -/
private theorem uncurry_curryShapeIso_counit
    (adj : Adjunction (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C) G) (L : C ⟶ E) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((curryShapeIso S.obj C.obj E.obj).hom.app _
      (TwoCells.componentEdge
        (f := funQCatPre E (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C) ≫
          funQCatPre E G) (g := 𝟙 _) (adj.precomposition E).counit
        (adj.precomposition E).ι₀_counit (adj.precomposition E).ι₁_counit
        ((curryShapeIso S.obj C.obj E.obj).inv.app _ ((constFunctor S.obj (funQCat C.obj E).obj).app
          _ (MapEdge.mapVertex L.hom)))).edge)) =
      curryFamily (adj.counit ≫ snd S.obj C.obj ≫ L.hom) := by
  let φ := curryShapeIso S.obj C.obj E.obj
  have hy : φ.inv.app _ ((constFunctor S.obj ((ihom C.obj).obj E.obj)).app _
      (MapEdge.mapVertex L.hom)) = MapEdge.mapVertex (snd S.obj C.obj ≫ L.hom) := by
    refine (congrArg (fun f => f.app _ (MapEdge.mapVertex L.hom))
      (constFunctor_curryShapeIso_inv S.obj C.obj E.obj)).trans ?_
    exact SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective (by
      ext d ⟨⟨s, c⟩, t⟩
      rfl))
  have hε := (congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫
      precompTransformation E.obj adj.counit)) hy).trans
    (lift_const_mapVertex_precompTransformation adj.counit (snd S.obj C.obj ≫ L.hom))
  refine (congrArg MonoidalClosed.uncurry ((congrArg (fun e => SSet.yonedaEquiv.symm
    (φ.hom.app _ e)) hε).trans (SSet.yonedaEquiv_symm_comp _ φ.hom).symm)).trans ?_
  refine (MonoidalClosed.uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_)
  refine (whiskerLeft_curry_parameterToShape _ _).trans (congrArg MonoidalClosed.curry
    (congrArg (parameterToShape S.obj C.obj Δ[1] ≫ ·) ?_))
  exact (MonoidalClosed.uncurry_eq _).symm.trans (uncurry_yonedaEquiv_symm_funSimplex _)

/-- **Composition with `j` is fully faithful at a map that carries the counit cocones to colimit
cocones.** -/
theorem bijective_funQCatPre
    (adj : Adjunction (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C) G)
    (hE : HasColimitsOfShape S.obj (funQCat C.obj E).obj) (L M : C ⟶ E)
    (hL : ∀ x : C.obj _⦋0⦌, IsColimitCocone
      (lift (𝟙 S.obj) (SSet.const x) ▷ Δ[1] ≫ adj.counit ≫ snd S.obj C.obj ≫ L.hom)
      (L.hom.app _ x)) :
    Function.Bijective ((HoCat.functor (funQCatPre E j)).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (funQCat C.obj E).obj)
          (MapEdge.mapVertex L.hom) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex M.hom)) → _) := by
  have := E.property
  let φ := curryShapeIso S.obj C.obj E.obj
  refine bijective_map_of_eq (congrArg HoCat.functor
    (constQCatMap_comp_pre (E := E) (p := p) (j := j))) (bijective_map_constQCatMap_comp hE
      (B := funQCat (timesQCat S C).obj E) (ObjectProperty.homMk φ.hom)
      (ObjectProperty.homMk φ.inv) (InducedCategory.hom_ext φ.hom_inv_id)
      (InducedCategory.hom_ext φ.inv_hom_id) (adj.precomposition E) (MapEdge.mapVertex L.hom)
      (MapEdge.mapVertex M.hom) ?_)
  have h₁ : ι₁ ≫ adj.counit ≫ snd S.obj C.obj ≫ L.hom = snd S.obj C.obj ≫ L.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) adj.ι₁_counit).trans
      (Category.id_comp _))
  exact (congrArg (fun a => IsColimitCocone a (MapEdge.mapVertex L.hom))
    (uncurry_curryShapeIso_counit adj L)).mpr (isColimitCocone_curryFamily h₁ hL)

end Precomposition

section Universal

/-- **Equivalences of full subcategories.**  The restriction of a right adjoint is an equivalence
when it is bijective on morphisms out of the first subcategory and reaches every object of the
second up to isomorphism, the first being closed under isomorphism. -/
private theorem isEquivalence_fullQCatMap_of_rightAdjoint {A P : SSet.QCat.{u}} {Φ : A ⟶ P}
    {Ψ : P ⟶ A} (tot : Adjunction Ψ Φ) (PA : Set (A.obj _⦋0⦌)) (PP : Set (P.obj _⦋0⦌))
    (hG : ∀ g ∈ PA, Φ.hom.app _ g ∈ PP)
    (hclosed : ∀ g ∈ PA, ∀ g', Nonempty (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj A.obj) g ≅ Truncated.HomotopyCategory.mk g') → g' ∈ PA)
    (hbij : ∀ g ∈ PA, ∀ g', Function.Bijective ((HoCat.functor Φ).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj A.obj) g ⟶
        Truncated.HomotopyCategory.mk g') → _))
    (hsurj : ∀ f ∈ PP, ∃ g ∈ PA, Nonempty (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj P.obj) (Φ.hom.app _ g) ≅ Truncated.HomotopyCategory.mk f)) :
    IsEquivalence (fullQCatMap (P := PA) (Q := PP) Φ hG).hom := by
  have := A.property
  have := P.property
  let t := tot.homotopyCategoryAdjunction
  have hiso : ∀ g ∈ PA, IsIso (t.counit.app (Truncated.HomotopyCategory.mk g)) := by
    intro g hg
    let X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj A.obj) g
    have hb : ∀ Y, Function.Bijective fun w : X ⟶ Y => t.counit.app X ≫ w := fun Y => by
      obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
      refine (congrArg Function.Bijective
        (show (fun w : X ⟶ Truncated.HomotopyCategory.mk y => t.counit.app X ≫ w) =
          (t.homEquiv _ _).symm ∘ (HoCat.functor Φ).map from ?_)).mpr
            ((t.homEquiv _ _).symm.bijective.comp (hbij g hg y))
      funext w
      exact ((t.homEquiv_counit _ _ _).trans (t.counit_naturality w)).symm
    obtain ⟨v, hv⟩ := (hb _).2 (𝟙 _)
    refine ⟨v, hv, (hb X).1 ?_⟩
    change t.counit.app X ≫ v ≫ t.counit.app X = t.counit.app X ≫ 𝟙 _
    rw [reassoc_of% hv, Category.comp_id]
  have hF : ∀ f ∈ PP, Ψ.hom.app _ f ∈ PA := fun f hf => by
    obtain ⟨g, hg, ⟨i⟩⟩ := hsurj f hf
    have := hiso g hg
    exact hclosed g hg _
      ⟨(asIso (t.counit.app (Truncated.HomotopyCategory.mk g))).symm ≪≫
        (HoCat.functor Ψ).mapIso i⟩
  let adjR := tot.restrict (P := PP) (Q := PA) hF hG
  let Gr := fullQCatMap (P := PA) (Q := PP) Φ hG
  have hsq : HoCat.functor Gr ⋙ HoCat.functor (fullQCatι P PP) =
      HoCat.functor (fullQCatι A PA) ⋙ HoCat.functor Φ :=
    (functor_comp _ _).symm.trans ((congrArg HoCat.functor
      (InducedCategory.hom_ext (fullQCatMap_ι Φ hG))).trans (functor_comp _ _))
  obtain ⟨ffA⟩ := fullyFaithful_functor_fullQCatι (C := A) (P := PA)
  obtain ⟨ffP⟩ := fullyFaithful_functor_fullQCatι (C := P) (P := PP)
  have hff : ∀ X Y, Function.Bijective ((HoCat.functor Gr).map : (X ⟶ Y) → _) := by
    intro X Y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    have h' := bijective_map_of_eq hsq.symm
      (a := Truncated.HomotopyCategory.mk x) (b := Truncated.HomotopyCategory.mk y)
      ((hbij x.1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2) y.1).comp (ffA.map_bijective _ _))
    exact (Function.Bijective.of_comp_iff' (ffP.map_bijective _ _) _).1 h'
  have : (HoCat.functor Gr).Full := ⟨fun m => (hff _ _).2 m⟩
  have : (HoCat.functor Gr).Faithful := ⟨fun h => (hff _ _).1 h⟩
  have : (HoCat.functor Gr).EssSurj := ⟨fun Z => by
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    obtain ⟨g, hg, ⟨i⟩⟩ := hsurj z.1 ((vertex_mem_fullSubcomplex_iff z.1).1 z.2)
    let x : (fullQCat A PA).obj _⦋0⦌ := ⟨g, (vertex_mem_fullSubcomplex_iff _).2 hg⟩
    exact ⟨Truncated.HomotopyCategory.mk x, ⟨ffP.preimageIso i⟩⟩⟩
  have : (HoCat.functor Gr).IsEquivalence := { }
  have := adjR.homotopyCategoryAdjunction.isEquivalence_left_of_isEquivalence_right
  obtain ⟨hu, hc⟩ := adjR.isAdjointEquivalence_of_isEquivalence_functor
  have := (fullQCat A PA).property
  have := (fullQCat P PP).property
  exact ⟨(fullQCat A PA).property, (fullQCat P PP).property, (fullQCatMap Ψ hF).hom,
    AreNaturallyEquivalent.symm ⟨adjR.counit, adjR.ι₀_counit, adjR.ι₁_counit, hc⟩,
    AreNaturallyEquivalent.symm ⟨adjR.unit, adjR.ι₀_unit, adjR.ι₁_unit, hu⟩⟩

variable {S R C E : SSet.QCat.{u}} {p : R.obj ⟶ S.obj} {j : R ⟶ C} {G : timesQCat S C ⟶ R}

/-- Precomposition of a map. -/
private theorem funQCatPre_app_mapVertex (j : R ⟶ C) (L : C.obj ⟶ E.obj) :
    (funQCatPre E j).hom.app _ (MapEdge.mapVertex L) = MapEdge.mapVertex (j.hom ≫ L) :=
  SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective (by
    ext d ⟨r, t⟩
    rfl))

/-- The map named by the vertex of a map. -/
private theorem symm_mapVertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    (homVertexEquiv X Y).symm (MapEdge.mapVertex f) = f :=
  (homVertexEquiv X Y).symm_apply_apply f

/-- Every vertex of maps is named by a map. -/
private theorem exists_mapVertex_eq {X Y : SSet.QCat.{u}} (g : (funQCat X.obj Y).obj _⦋0⦌) :
    ∃ L : X ⟶ Y, MapEdge.mapVertex L.hom = g :=
  ⟨ObjectProperty.homMk ((homVertexEquiv X.obj Y.obj).symm g),
    (homVertexEquiv X.obj Y.obj).apply_symm_apply g⟩

/-- Composition with `j` sends colimit preserving maps to cocones. -/
private theorem funQCatPre_mem_familyCocones (hj : IsFamilyCocone.{w} p j.hom)
    (g : (funQCat C.obj E).obj _⦋0⦌)
    (hg : SSet.PreservesSmallColimits.{w} ((homVertexEquiv C.obj E.obj).symm g)) :
    IsFamilyCocone.{w} p
      ((homVertexEquiv R.obj E.obj).symm ((funQCatPre E j).hom.app _ g)) := by
  obtain ⟨L, rfl⟩ := exists_mapVertex_eq g
  rw [symm_mapVertex] at hg
  refine (congrArg (fun v => IsFamilyCocone.{w} p ((homVertexEquiv R.obj E.obj).symm v))
    (funQCatPre_app_mapVertex j L.hom)).mpr ?_
  rw [symm_mapVertex]
  exact hj.comp hg

/-- A map naturally equivalent to a colimit preserving one preserves colimits. -/
private theorem preservesSmallColimits_of_iso
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E.obj)
    {L M : C.obj ⟶ E.obj} (hL : SSet.PreservesSmallColimits.{w} L)
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom C.obj
      E.obj)) (MapEdge.mapVertex L) ≅ Truncated.HomotopyCategory.mk (MapEdge.mapVertex M)) :
    SSet.PreservesSmallColimits.{w} M := by
  have := C.property
  have := E.property
  obtain ⟨W, W₀, W₁, hW⟩ := areNaturallyEquivalent_of_iso i
  rw [preservesSmallColimits_iff] at hL ⊢
  intro K hK c x hc
  obtain ⟨h, z, hp, hh⟩ := hEK K hK (ι₀ ≫ c ≫ ι₁ ≫ W)
  rw [← W₁]
  exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
    (by rw [W₀]; exact hL K hK c x hc) hh hp

/-- **The universal property.**  If `(p, j)` has a right adjoint with counit cocones that are
colimit cocones, and every cocone into `E` extends to a colimit preserving map, composition with
`j` is an equivalence from those maps to the cocones. -/
theorem exists_isEquivalence_familyCocones (hj : IsFamilyCocone.{w} p j.hom)
    (adj : Adjunction (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S C) G)
    (hcol : ∀ x : C.obj _⦋0⦌, IsColimitCocone
      (lift (𝟙 S.obj) (SSet.const x) ▷ Δ[1] ≫ adj.counit ≫ snd S.obj C.obj) x)
    (hES : HasColimitsOfShape S.obj E.obj)
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E.obj)
    (hpres : ∀ L : C ⟶ E, SSet.PreservesSmallColimits.{w} L.hom →
      PreservesColimitsOfShape S.obj L.hom)
    (hext : ∀ F : R ⟶ E, IsFamilyCocone.{w} p F.hom →
      ∃ L : C ⟶ E, SSet.PreservesSmallColimits.{w} L.hom ∧
        AreNaturallyEquivalent (j.hom ≫ L.hom) F.hom) :
    ∃ Φ : (colimitPreservingMaps.{w} C.obj E.obj : SSet.{u}) ⟶ familyCocones.{w} p E.obj,
      Φ ≫ (familyCocones.{w} p E.obj).ι =
          (colimitPreservingMaps.{w} C.obj E.obj).ι ≫ (MonoidalClosed.pre j.hom).app E.obj ∧
        IsEquivalence Φ := by
  have := E.property
  have := R.property
  let PA : Set ((funQCat C.obj E).obj _⦋0⦌) :=
    {g | SSet.PreservesSmallColimits.{w} ((homVertexEquiv C.obj E.obj).symm g)}
  let PP : Set ((funQCat R.obj E).obj _⦋0⦌) :=
    {f | IsFamilyCocone.{w} p ((homVertexEquiv R.obj E.obj).symm f)}
  have hA : HasColimitsOfShape S.obj (funQCat C.obj E).obj := fun q => by
    obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_evalAt q fun k => by
      obtain ⟨c, y, hc₀, hc⟩ := hES (q ≫ SSet.evalAt E.obj k)
      exact ⟨c, y, hc₀, hc⟩
    exact ⟨h, x, h₀, hh⟩
  obtain ⟨Ψ, ⟨tot⟩⟩ := exists_adjunction_funQCatPre (E := E) adj hA
  have hC := exists_mapVertex_eq (X := C) (Y := E)
  have hG : ∀ g ∈ PA, (funQCatPre E j).hom.app _ g ∈ PP := funQCatPre_mem_familyCocones hj
  refine ⟨(fullQCatMap (P := PA) (Q := PP) (funQCatPre E j) hG).hom,
    fullQCatMap_ι (funQCatPre E j) hG,
    isEquivalence_fullQCatMap_of_rightAdjoint tot PA PP hG ?_ ?_ ?_⟩
  · intro g hg g' ⟨i⟩
    obtain ⟨L, rfl⟩ := hC g
    obtain ⟨M, rfl⟩ := hC g'
    show SSet.PreservesSmallColimits.{w} _
    rw [symm_mapVertex]
    exact preservesSmallColimits_of_iso hEK (symm_mapVertex L.hom ▸ hg) i
  · intro g hg g'
    obtain ⟨L, rfl⟩ := hC g
    obtain ⟨M, rfl⟩ := hC g'
    refine bijective_funQCatPre adj hA L M fun x => ?_
    have h := hpres L (symm_mapVertex L.hom ▸ hg) _ _ (hcol x)
    exact (congrArg (fun a => IsColimitCocone (lift (𝟙 S.obj) (SSet.const x) ▷ Δ[1] ≫ a) _)
      (Category.assoc adj.counit (snd S.obj C.obj) L.hom)).mp
        ((congrArg (fun a => IsColimitCocone a _) (Category.assoc _ _ _)).mp h)
  · intro f hf
    obtain ⟨L, hL, hLf⟩ :=
      hext (ObjectProperty.homMk ((homVertexEquiv R.obj E.obj).symm f)) hf
    refine ⟨MapEdge.mapVertex L.hom,
      show SSet.PreservesSmallColimits.{w} _ from (symm_mapVertex L.hom).symm ▸ hL, ?_⟩
    obtain ⟨i⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 hLf
    exact ⟨eqToIso (congrArg Truncated.HomotopyCategory.mk
      (funQCatPre_app_mapVertex j L.hom)) ≪≫ i ≪≫ eqToIso (congrArg Truncated.HomotopyCategory.mk
      ((homVertexEquiv R.obj E.obj).apply_symm_apply f))⟩

end Universal

end InfinityCat
