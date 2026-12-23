/-
The décalage at the unit is a part of the undercategory of the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Undercategory
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.Links2.Undercategory.DegenerateRows

/-!
# The décalage at the unit of the proofs

The proofs about field theories take a functor `C` from Segal's category to bisimplicial spaces to
its décalage at the unit. For every `C` this is the part of the undercategory of the unit of `C` in
which the cells without their first vertex are degenerate in the second direction: the homotopy
fibre product of the undercategory and of the first rows of `C`.

## Main definitions

* `decalageIso C`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open FusionFieldTheory.Codiagonal

noncomputable section

namespace Published2.Links.Undercategory

section Levels

variable {n : ℕ} {E : Type*} [Category* E]

/-- The levels of a family of simplicial objects of n-uple simplicial spaces, for multi-indices of
length `n + 1`. -/
def place (n : ℕ) (P : SegalGamma ⥤ E) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤
    (E × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ where
  obj d := ((P.obj d.1, op (d.2.unop 0)), op fun j ↦ d.2.unop j.succ)
  map u := Prod.mkHom (Prod.mkHom (P.map u.1) (u.2.unop 0).op)
    (Quiver.Hom.op fun j ↦ u.2.unop j.succ)
  map_id d := Prod.ext (Prod.ext (P.map_id d.1) rfl) rfl
  map_comp u v := Prod.ext (Prod.ext (P.map_comp u.1 v.1) rfl) rfl

/-- Putting the simplicial index of a family of simplicial objects in front. -/
def joinFirstIso (P : SegalGamma ⥤ E)
    (H : (E × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    P ⋙ Functor.curry.obj (Functor.curry.obj H) ⋙ joinFirst n ≅
      Functor.curry.obj (place n P ⋙ H) :=
  NatIso.ofComponents (fun r ↦ NatIso.ofComponents (fun q ↦ Iso.refl _) fun u ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (H.map_comp _ _).symm.trans (congrArg H.map ?_)
      exact Prod.ext (Prod.ext ((Category.comp_id _).trans (P.map_id r).symm) (Category.comp_id _))
        (Category.id_comp _))
    fun f ↦ NatTrans.ext (funext fun q ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

variable {J : Type*} [Category* J] {F G H F' G' H' : J ⥤ SSet.{u}}

/-- Isomorphic pairs of maps of diagrams have isomorphic levelwise homotopy fibre products. -/
def hoPullbackFunctorIso {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ≅ F')
    (b : G ≅ G') (c : H ≅ H') (h₁ : f ≫ c.hom = a.hom ≫ f') (h₂ : g ≫ c.hom = b.hom ≫ g') :
    hoPullbackFunctor f g ≅ hoPullbackFunctor f' g' :=
  have (j : J) : IsIso ((hoPullbackFunctor.map a.hom b.hom c.hom h₁ h₂).app j) :=
    hoPullback.isIso_map _ _ _ (congrArg (fun τ ↦ τ.app j) h₁) (congrArg (fun τ ↦ τ.app j) h₂)
  have := NatIso.isIso_of_isIso_app (hoPullbackFunctor.map a.hom b.hom c.hom h₁ h₂)
  asIso (hoPullbackFunctor.map a.hom b.hom c.hom h₁ h₂)

/-- The levelwise homotopy fibre product at moved levels. -/
def compHoPullbackFunctorIso (K : E ⥤ J) (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackFunctor (Functor.whiskerLeft K f) (Functor.whiskerLeft K g) ≅
      K ⋙ hoPullbackFunctor f g :=
  Iso.refl _

end Levels

section Indices

/-- The later entries of a multi-index with two entries. -/
abbrev tail (q : Fin 2 → SimplexCategory) : Fin 1 → SimplexCategory := fun j ↦ q j.succ

/-- A multi-index is determined by its entries. -/
def entriesIso {k : Fin 2 → SimplexCategory} {a : SimplexCategory} {b : Fin 1 → SimplexCategory}
    (e₀ : k 0 ≅ a) (e₁ : k 1 ≅ b 0) : k ≅ (consFunctor 1).obj (a, b) :=
  Pi.isoMk fun
    | 0 => e₀
    | 1 => e₁

/-- Maps of multi-indices with two entries are equal if their two components are. -/
theorem op_hom_ext {k k' : (Fin 2 → SimplexCategory)ᵒᵖ} {f g : k ⟶ k'}
    (h₀ : f.unop 0 = g.unop 0) (h₁ : f.unop 1 = g.unop 1) : f = g :=
  Quiver.Hom.unop_inj (funext fun
    | 0 => h₀
    | 1 => h₁)

end Indices

section Official

/-- Simplicial objects of simplicial spaces. -/
abbrev Spaces := SimplicialObject (NUpleSimplicialSpace.{0} 1)

/-- The levels of simplicial objects that depend on a map. -/
abbrev cells (D : Arrow Spaces ⥤ Spaces) :
    (Arrow Spaces × SimplexCategoryᵒᵖ) × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj (Functor.uncurry.obj D)

/-- The first columns of the target. -/
abbrev columns : Arrow Spaces ⥤ Spaces :=
  Arrow.rightFunc ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ SimplicialObject.const _

/-- The first rows of the target. -/
abbrev rows : Arrow Spaces ⥤ Spaces :=
  Arrow.rightFunc ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
    ((evaluation _ _).obj (op (zeroIndex 1)) ⋙ Functor.const _)

/-- The objects of the source. -/
abbrev points : Arrow Spaces ⥤ Spaces :=
  ((Arrow.leftFunc ⋙ (evaluation _ _).obj (op ⦋0⦌)) ⋙ (evaluation _ _).obj (op (zeroIndex 1)) ⋙
    Functor.const _) ⋙ SimplicialObject.const _

/-- The cells without their first vertex, and this vertex. -/
def vertexLeg : cells (Arrow.rightFunc ⋙ Decalage.dec _) ⟶
    cells (Arrow.rightFunc ⋙ 𝟭 _) ⊗ cells columns :=
  lift (Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft Arrow.rightFunc
      (Decalage.proj _))))
    (Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft Arrow.rightFunc
      (Decalage.vertex _))))

/-- The degenerate cells. -/
def degenerateLeg : cells rows ⊗ cells points ⟶ cells (Arrow.rightFunc ⋙ 𝟭 _) ⊗ cells columns :=
  Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft Arrow.rightFunc
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).map (zeroDegeneracies 1)))) ⊗ₘ
    Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerRight
      (Functor.whiskerLeft (Arrow.leftFunc ⋙ (evaluation _ _).obj (op ⦋0⦌)) (zeroDegeneracies 1) ≫
        Functor.whiskerRight Arrow.leftToRight ((evaluation _ _).obj (op ⦋0⦌)))
      (SimplicialObject.const _)))

end Official

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The maps of `C` out of the value at `⟨0⟩`, as maps of simplicial objects. -/
def unitArrows : SegalGamma ⥤ Arrow Spaces where
  obj m := Arrow.mk ((splitFirst 1).map (C.map (SegalGamma.unitHom m)))
  map f := Arrow.homMk ((splitFirst 1).map (C.map (𝟙 _))) ((splitFirst 1).map (C.map f)) (by
    change (splitFirst 1).map _ ≫ (splitFirst 1).map _ = (splitFirst 1).map _ ≫ (splitFirst 1).map _
    simp only [← Functor.map_comp]
    exact congrArg (fun g ↦ (splitFirst 1).map (C.map g)) (SegalGamma.hom_zero_ext _ _))
  map_id m := Arrow.hom_ext _ _ (by simp) (by simp)
  map_comp f g := Arrow.hom_ext _ _ (by simp) (by simp)

/-- The cells with one vertex more. -/
def shiftedCells : cellsAt C shiftLevels ≅
    place 1 (unitArrows C) ⋙ cells (Arrow.rightFunc ⋙ Decalage.dec _) :=
  NatIso.ofComponents (fun d ↦ (C.obj d.1).mapIso
      (entriesIso (k := shiftLevels.obj d.2.unop)
        (a := Decalage.shift.obj (d.2.unop 0)) (b := tail d.2.unop) (Iso.refl _)
        (Iso.refl _)).symm.op)
    fun {d d'} u ↦ by
      change ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _ =
        (C.obj d.1).map _ ≫ ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      refine Eq.trans ?_ ((C.map u.1).naturality_assoc _ _).symm
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ _ ≫ (C.obj d'.1).map f) (op_hom_ext rfl rfl)

/-- All cells. -/
def allCells : cellsAt C (𝟭 _) ≅ place 1 (unitArrows C) ⋙ cells (Arrow.rightFunc ⋙ 𝟭 _) :=
  NatIso.ofComponents (fun d ↦ (C.obj d.1).mapIso
      (entriesIso (a := d.2.unop 0) (b := tail d.2.unop) (Iso.refl _) (Iso.refl _)).symm.op)
    fun {d d'} u ↦ by
      change ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _ =
        (C.obj d.1).map _ ≫ ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      refine Eq.trans ?_ ((C.map u.1).naturality_assoc _ _).symm
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ _ ≫ (C.obj d'.1).map f) (op_hom_ext rfl rfl)

/-- The cells of the first column. -/
def columnCells : cellsAt C colLevels ≅ place 1 (unitArrows C) ⋙ cells columns :=
  NatIso.ofComponents (fun d ↦ (C.obj d.1).mapIso
      (entriesIso (k := colLevels.obj d.2.unop) (a := ⦋0⦌) (b := tail d.2.unop) (Iso.refl _)
        (Iso.refl _)).symm.op)
    fun {d d'} u ↦ by
      change ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _ =
        (C.obj d.1).map _ ≫ ((C.map u.1).app _ ≫ 𝟙 _) ≫ (C.obj d'.1).map _
      rw [Category.assoc, ← Functor.map_comp, Category.comp_id]
      refine Eq.trans ?_ ((C.map u.1).naturality_assoc _ _).symm
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ _ ≫ (C.obj d'.1).map f) (op_hom_ext rfl rfl)

/-- The cells of the first row. -/
def firstRowCells : cellsAt C rowLevels ≅ place 1 (unitArrows C) ⋙ cells rows :=
  NatIso.ofComponents (fun d ↦ (C.obj d.1).mapIso
      (entriesIso (k := rowLevels.obj d.2.unop) (a := d.2.unop 0) (b := zeroIndex 1) (Iso.refl _)
        (Iso.refl _)).symm.op)
    fun {d d'} u ↦ by
      change ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ (C.obj d'.1).map _ =
        (C.obj d.1).map _ ≫ ((C.map u.1).app _ ≫ (C.obj d'.1).map _) ≫ 𝟙 _
      rw [Category.assoc, ← Functor.map_comp, Category.comp_id]
      refine Eq.trans ?_ ((C.map u.1).naturality_assoc _ _).symm
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ _ ≫ (C.obj d'.1).map f) (op_hom_ext rfl rfl)

/-- The objects over `⟨0⟩`. -/
def pointCells : (Functor.const _).obj ((C.obj (0 : ℕ)).obj (op pointIndex)) ≅
    place 1 (unitArrows C) ⋙ cells points :=
  NatIso.ofComponents (fun d ↦ (C.obj (0 : ℕ)).mapIso
      (entriesIso (a := ⦋0⦌) (b := zeroIndex 1) (Iso.refl _) (Iso.refl _)).symm.op)
    fun {d d'} u ↦ by
      change 𝟙 _ ≫ _ = _ ≫ ((C.map (𝟙 _)).app _ ≫ 𝟙 _) ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- All cells and those of the first column. -/
def targetCells : cellsAt C (𝟭 _) ⊗ cellsAt C colLevels ≅
    place 1 (unitArrows C) ⋙ (cells (Arrow.rightFunc ⋙ 𝟭 _) ⊗ cells columns) :=
  allCells C ⊗ᵢ columnCells C

/-- The cells of the first row and the objects over `⟨0⟩`. -/
def sourceCells :
    cellsAt C rowLevels ⊗ (Functor.const _).obj ((C.obj (0 : ℕ)).obj (op pointIndex)) ≅
      place 1 (unitArrows C) ⋙ (cells rows ⊗ cells points) :=
  firstRowCells C ⊗ᵢ pointCells C

theorem cellsMap_app {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : K ⟶ K')
    (d : CobordismLow.Local.Index 2) :
    (cellsMap C τ).app d = (C.obj d.1).map (τ.app d.2.unop).op := by
  change (C.map (𝟙 _)).app _ ≫ (C.obj d.1).map _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem decalageLeg_comp : decalageLeg C ≫ (targetCells C).hom =
    (shiftedCells C).hom ≫ Functor.whiskerLeft (place 1 (unitArrows C)) vertexLeg := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  have h₁ : (decalageLeg C).app d = lift ((C.obj d.1).map (shiftTail.app d.2.unop).op)
      ((C.obj d.1).map (shiftHead.app d.2.unop).op) :=
    congrArg₂ lift (cellsMap_app C _ d) (cellsMap_app C _ d)
  have h₂ : vertexLeg.app ((place 1 (unitArrows C)).obj d) =
      lift ((C.obj d.1).map ((consFunctor 1).map (X := (d.2.unop 0, tail d.2.unop))
          (Y := (Decalage.shift.obj (d.2.unop 0), tail d.2.unop))
            (SimplexCategory.δ (n := (d.2.unop 0).len) 0, 𝟙 (tail d.2.unop))).op)
        ((C.obj d.1).map ((consFunctor 1).map (X := (⦋0⦌, tail d.2.unop))
          (Y := (Decalage.shift.obj (d.2.unop 0), tail d.2.unop))
            (SimplexCategory.const ⦋0⦌ ⦋(d.2.unop 0).len + 1⦌ 0, 𝟙 (tail d.2.unop))).op) := rfl
  refine (congrArg (· ≫ _) h₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
  refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
  refine congrArg₂ lift ?_ ?_
  all_goals
    refine ((C.obj d.1).map_comp _ _).symm.trans (Eq.trans ?_ ((C.obj d.1).map_comp _ _))
    exact congrArg (C.obj d.1).map (op_hom_ext rfl rfl)

theorem unitLeg_comp : unitLeg C ≫ (targetCells C).hom =
    (sourceCells C).hom ≫ Functor.whiskerLeft (place 1 (unitArrows C)) degenerateLeg := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  have h₁ : (unitLeg C).app d = (C.obj d.1).map (rowCollapse.app d.2.unop).op ⊗ₘ
      (unitColumn C).app d :=
    congrArg (· ⊗ₘ _) (cellsMap_app C _ d)
  have h₂ : degenerateLeg.app ((place 1 (unitArrows C)).obj d) =
      (C.obj d.1).map ((consFunctor 1).map (X := (d.2.unop 0, tail d.2.unop))
          (Y := (d.2.unop 0, zeroIndex 1)) (𝟙 _, toZero _)).op ⊗ₘ
        ((C.obj (0 : ℕ)).map ((consFunctor 1).map (X := (⦋0⦌, tail d.2.unop))
          (Y := (⦋0⦌, zeroIndex 1)) (𝟙 _, toZero _)).op ≫
            (C.map (SegalGamma.unitHom d.1)).app _) := rfl
  refine (congrArg (· ≫ _) h₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
  refine (tensorHom_comp_tensorHom _ _ _ _).trans
    (Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm)
  refine congrArg₂ (fun f g ↦ f ⊗ₘ g) ?_ ?_
  · refine ((C.obj d.1).map_comp _ _).symm.trans (Eq.trans ?_ ((C.obj d.1).map_comp _ _))
    exact congrArg (C.obj d.1).map (op_hom_ext rfl rfl)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((C.obj d.1).map_comp _ _).symm).trans ?_
    refine ((C.map (SegalGamma.unitHom d.1)).naturality _).symm.trans ?_
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine Eq.trans ?_ ((C.obj (0 : ℕ)).map_comp _ _)
    exact congrArg (C.obj (0 : ℕ)).map (op_hom_ext (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))

/-- The levels of the two. -/
def levelsIso : hoPullbackFunctor (decalageLeg C) (unitLeg C) ≅
    place 1 (unitArrows C) ⋙ hoPullbackFunctor vertexLeg degenerateLeg :=
  hoPullbackFunctorIso (shiftedCells C) (sourceCells C) (targetCells C) (decalageLeg_comp C)
    (unitLeg_comp C) ≪≫
      compHoPullbackFunctorIso (place 1 (unitArrows C)) vertexLeg degenerateLeg

/-- The levels of the cells of the undercategory of the unit with degenerate rows. -/
def unitUnderIso : (atUnit 1 (productUnder 1)).obj C ≅
    Functor.curry.obj (place 1 (unitArrows C) ⋙ hoPullbackFunctor vertexLeg degenerateLeg) :=
  joinFirstIso (unitArrows C) (hoPullbackFunctor vertexLeg degenerateLeg)

/-- The décalage at the unit as one homotopy fibre product over a product. -/
def decalageProductIso : decalage C ≅ (atUnit 1 (productUnder 1)).obj C :=
  Functor.curry.mapIso (levelsIso C) ≪≫ (unitUnderIso C).symm

/-- **The décalage at the unit** consists of the cells of the undercategory of the unit that are
degenerate in the second direction when their first vertex is left out, for every functor from
Segal's category to bisimplicial spaces. -/
def decalageIso : decalage C ≅ (atUnit 1 (degenerateUnder 1)).obj C :=
  decalageProductIso C ≪≫ (atUnitIso 1).app C

end Published2.Links.Undercategory
