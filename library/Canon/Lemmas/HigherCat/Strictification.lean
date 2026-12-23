import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.KanReplacement

/-!
# Strict models of homotopy coherent maps of `Γ`-objects

A homotopy coherent map `Z` of functors from Segal's category `Γ` to n-uple simplicial spaces,
an object of `HigherCat.symmMonoidalFun F A`, commutes with the structure maps only up to the
paths that it carries. This file replaces it by natural transformations: the functor `A` has a
resolution, a functor from `Γ` to n-uple simplicial spaces with Kan levels and a natural
transformation `A ⟶ resolution A` whose components are weak homotopy equivalences, and `Z`
gives a natural transformation `F ⟶ resolution A`, its strict model. The resolution is the
Kan replacement of the cobar resolution (`HigherCat.cobar`) of the diagram of `A` over the
product of `Γ` with the multi-indices. Constructions that are functorial for natural
transformations can then be applied to `Z`.

## Main definitions

* `HigherCat.kanReplacement`, `HigherCat.kanReplacementUnit`: the functorial Kan replacement
  given by the factorisation of the maps to the point into an anodyne extension followed by
  a Kan fibration.
* `HigherCat.symmMonoidalFun.resolution A`, `HigherCat.symmMonoidalFun.resolutionUnit A`.
* `HigherCat.symmMonoidalFun.strictify Z : F ⟶ resolution A`.

## Main results

* `HigherCat.symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app`: the components of
  the map to the resolution are weak homotopy equivalences.
* `HigherCat.symmMonoidalFun.strictify_ofNatTrans`: the strict model of the homotopy coherent
  map of a natural transformation `a` is `a ≫ resolutionUnit A`.
* `HigherCat.symmMonoidalFun.π₀_mk_strictify`: the strict model of `Z` sends a cell `x` of `F`
  into the path component of the image of the value of `Z` at `x`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace HigherCat

/-- The functor from simplicial sets to arrows sending `X` to its map to the point. -/
noncomputable def toTerminalArrow : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _)

/-- A functorial Kan replacement. -/
noncomputable def kanReplacement : SSet.{u} ⥤ SSet.{u} :=
  toTerminalArrow ⋙ (MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp).Z

/-- The natural map from a simplicial set to its Kan replacement. -/
noncomputable def kanReplacementUnit : 𝟭 SSet.{u} ⟶ kanReplacement.{u} :=
  Functor.whiskerLeft toTerminalArrow (MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp).i

instance kanComplex_kanReplacement_obj (X : SSet.{u}) : SSet.KanComplex (kanReplacement.obj X) := by
  have h := (MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp).hp
      (toTerminalArrow.obj X)
  rw [terminal.hom_ext ((MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp).p.app
      (toTerminalArrow.obj X)) (terminal.from _)] at h
  exact (HomotopicalAlgebra.fibration_iff _).2 h

theorem anodyneExtensions_kanReplacementUnit_app (X : SSet.{u}) :
    SSet.anodyneExtensions (kanReplacementUnit.app X) :=
  (MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp).hi
      (toTerminalArrow.obj X)

theorem isWeakEquivalence_kanReplacementUnit_app (X : SSet.{u}) :
    IsWeakEquivalence (kanReplacementUnit.app X) :=
  fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit_app X) W

section Curry

variable {C E : Type*} [Category C] [Category E] {B : Type*} [Category B]

/-- The natural transformation from `A` to the curried form of `H` given by a natural
transformation from the uncurried form of `A` to `H`. -/
def curryHom {A : C ⥤ B ⥤ E} {H : C × B ⥤ E} (α : Functor.uncurry.obj A ⟶ H) :
    A ⟶ Functor.curry.obj H where
  app c :=
    { app := fun b => α.app (c, b)
      naturality := fun b b' f => by
        simpa [Functor.uncurry] using α.naturality ((𝟙 c, f) : (c, b) ⟶ (c, b')) }
  naturality c c' g := by
    ext b
    simpa [Functor.uncurry] using α.naturality ((g, 𝟙 b) : (c, b) ⟶ (c', b))

@[simp]
theorem curryHom_app_app {A : C ⥤ B ⥤ E} {H : C × B ⥤ E} (α : Functor.uncurry.obj A ⟶ H)
    (c : C) (b : B) : ((curryHom α).app c).app b = α.app (c, b) :=
  rfl

theorem curryHom_comp {A A' : C ⥤ B ⥤ E} {H : C × B ⥤ E} (f : A' ⟶ A)
    (α : Functor.uncurry.obj A ⟶ H) :
    curryHom (Functor.uncurry.map f ≫ α) = f ≫ curryHom α := by
  ext c b
  simp [Functor.uncurry]

end Curry

variable {n : ℕ}

/-- The walking cell of multi-index `(0, …, 0)` has one cell of every multi-index: the natural
transformation from any diagram over the product of `Γ` with the multi-indices to the diagram
of these one-point simplicial sets. -/
def symmMonoidalFun.toZeroCell (T : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    T ⟶ CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n) where
  app d := SSet.const (ULift.up (Quot.mk _ (toZero d.2.unop)))
  naturality d d' f := by
    ext Δ x
    exact congrArg (fun t => ULift.up (Quot.mk _ t))
      (hom_zeroIndex_ext (toZero d'.2.unop) (f.2.unop ≫ toZero d.2.unop))

/-- The identification of the diagram of a functor `F` from `Γ` to n-uple simplicial spaces
with its product with the walking cell of multi-index `(0, …, 0)`, out of which the homotopy
coherent maps of `Γ`-objects from `F` are formed. -/
def symmMonoidalFun.pointCell (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    Functor.uncurry.obj F ⟶ Functor.uncurry.obj F ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) :=
  lift (𝟙 _) (symmMonoidalFun.toZeroCell _)

/-- The resolution of a functor `A` from Segal's category `Γ` to n-uple simplicial spaces:
the Kan replacement of the cobar resolution of the diagram of `A` over the product of `Γ`
with the multi-indices, as a functor from `Γ` to n-uple simplicial spaces. -/
noncomputable def symmMonoidalFun.resolution (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj (cobar (Functor.uncurry.obj A) ⋙ kanReplacement)

/-- The map from `A` to its resolution. -/
noncomputable def symmMonoidalFun.resolutionUnit (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    A ⟶ symmMonoidalFun.resolution A :=
  curryHom (cobar.unit (Functor.uncurry.obj A) ≫
    Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit)

/-- The strict model of a homotopy coherent map `Z` of `Γ`-objects from `F` to `A`: a natural
transformation from `F` to the resolution of `A`. -/
noncomputable def symmMonoidalFun.strictify {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun F A).Obj) : F ⟶ symmMonoidalFun.resolution A :=
  curryHom (symmMonoidalFun.pointCell F ≫ cobar.transpose Z ≫
    Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit)

/-- The levels of the resolution are Kan complexes. -/
instance symmMonoidalFun.kanComplex_resolution_obj_obj
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma)
    (l : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((symmMonoidalFun.resolution A).obj m).obj l) :=
  kanComplex_kanReplacement_obj _

/-- The components of the map from `A` to its resolution are weak homotopy equivalences. -/
theorem symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma)
    (l : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((symmMonoidalFun.resolutionUnit A).app m).app l) :=
  (cobar.isWeakEquivalence_unit_app (Functor.uncurry.obj A) (m, l)).comp
    (isWeakEquivalence_kanReplacementUnit_app _)

/-- A level of `A` that is a Kan complex is a retract of the same level of the resolution:
the map to the resolution has a left inverse there. -/
theorem symmMonoidalFun.exists_resolutionUnit_app_app_comp_eq_id
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma)
    (l : (Fin n → SimplexCategory)ᵒᵖ) [SSet.KanComplex ((A.obj m).obj l)] :
    ∃ r : ((symmMonoidalFun.resolution A).obj m).obj l ⟶ (A.obj m).obj l,
      ((symmMonoidalFun.resolutionUnit A).app m).app l ≫ r = 𝟙 ((A.obj m).obj l) := by
  obtain ⟨r, hr⟩ := exists_extension_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit_app ((cobar (Functor.uncurry.obj A)).obj (m, l)))
    (W := (A.obj m).obj l) (cobar.eval (Functor.uncurry.obj A) (m, l))
  exact ⟨r, (Category.assoc ((cobar.unit (Functor.uncurry.obj A)).app (m, l))
    (kanReplacementUnit.app ((cobar (Functor.uncurry.obj A)).obj (m, l))) r).trans
      ((congrArg ((cobar.unit (Functor.uncurry.obj A)).app (m, l) ≫ ·) hr).trans
        (cobar.unit_eval (Functor.uncurry.obj A) (m, l)))⟩

/-- On a level of `A` that is a Kan complex, the map to the resolution is injective on
simplices. -/
theorem symmMonoidalFun.resolutionUnit_app_app_app_injective
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma)
    (l : (Fin n → SimplexCategory)ᵒᵖ) [SSet.KanComplex ((A.obj m).obj l)]
    (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((((symmMonoidalFun.resolutionUnit A).app m).app l).app Δ) := by
  obtain ⟨r, hr⟩ := symmMonoidalFun.exists_resolutionUnit_app_app_comp_eq_id A m l
  intro x y h
  have e := congrArg (r.app Δ) h
  have hx : ∀ z, r.app Δ ((((symmMonoidalFun.resolutionUnit A).app m).app l).app Δ z) = z :=
    fun z => congrArg (fun t => t.app Δ z) hr
  rwa [hx, hx] at e

/-- The strict model of the homotopy coherent map given by a natural transformation `a` is
`a` followed by the map to the resolution. -/
theorem symmMonoidalFun.strictify_ofNatTrans {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (a : F ⟶ A) :
    symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a) =
      a ≫ symmMonoidalFun.resolutionUnit A := by
  have h : symmMonoidalFun.pointCell F ≫
      cobar.transpose (coherentNat.ofNatTrans (fst _ _ ≫ Functor.uncurry.map a)) ≫
        Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit =
      Functor.uncurry.map a ≫ cobar.unit (Functor.uncurry.obj A) ≫
        Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit := by
    rw [cobar.transpose_ofNatTrans]
    have e : symmMonoidalFun.pointCell F ≫ fst _ _ = 𝟙 (Functor.uncurry.obj F) := lift_fst _ _
    simp only [Category.assoc]
    rw [reassoc_of% e]
  exact (congrArg curryHom h).trans (curryHom_comp a _)

/-- The strict model of `Z` sends a vertex `x` of the level `l` of `F⟨m⟩` into the path
component of the image, under the map to the resolution, of the value of `Z` at `x`. -/
theorem symmMonoidalFun.π₀_mk_strictify {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun F A).Obj) (m : SegalGamma) (l : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((F.obj m).obj l) _⦋0⦌) :
    SSet.π₀.mk ((((symmMonoidalFun.strictify Z).app m).app l).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app m).app l).app (op ⦋0⦌)
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj F) (G := Functor.uncurry.obj A)
          ((m, l) : SegalGamma × _) x).app (op ⦋0⦌) Z)) := by
  have h := cobar.π₀_mk_transpose (G := Functor.uncurry.obj A) Z ((m, l) : SegalGamma × _)
    (((symmMonoidalFun.pointCell F).app (m, l)).app (op ⦋0⦌) x)
  have e := congrArg (SSet.mapπ₀ (kanReplacementUnit.app
    ((cobar (Functor.uncurry.obj A)).obj (m, l)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

end HigherCat
