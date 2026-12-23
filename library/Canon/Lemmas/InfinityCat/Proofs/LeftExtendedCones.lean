import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.Proofs.TerminalValue
import Canon.Lemmas.Links3.Proofs.Quasicategory.LeftExtendedSection

/-!
# Left extended sections are left Kan extensions

A section of a diagram of infinity-categories over the objects over `I` is left extended if its
value at every object, and every image of this value, is a colimit of the values at the objects with
a cellular morphism to `I` over it, pushed forward.  In the relative nerve these are the values of
the cone of these objects, pushed forward to the apex.  So the map to the relative nerve given by
the section is a left Kan extension over the base.

## Main result

* `InfinityCat.isColimitOver_sectionAlg`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open HigherCat.Bridge (diagramBase downFunctor overDown overUp)
open Canon (MultiSimplex NerveSection nerveCylinder)
open Canon.NerveSection (commaProj atObject commaToConst)
open InfinityCat.KanExtension (Below cone)
open InfinityCat.NerveCone (cylinder Cyl rightVertex)

noncomputable section

namespace InfinityCat

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {I : Fin n → SimplexCategory}
  (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F)

section

variable {E : Type u} [Category.{0} E] {T : E} {hT : IsTerminal T}

/-- The image in the base of the values of a section along a functor. -/
theorem comp_sectionAlg_diagramBase (Γ : E ⥤ (Over (DeltaN.of.{u} I))ᵒᵖ) :
    (nerveMap Γ ≫ sectionAlg s) ≫ diagramBase F =
      𝟙 _ ≫ nerveMap (Γ ⋙ (Over.forget (DeltaN.of.{u} I)).op) := by
  rw [Category.assoc, sectionAlg_diagramBase]
  rfl

/-- The values of a section, pushed forward to a terminal object. -/
theorem terminalValue_sectionAlg_app (Γ : E ⥤ (Over (DeltaN.of.{u} I))ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (x : ComposableArrows E m.unop.len) :
    (terminalValue hT _ (𝟙 _) (nerveMap Γ ≫ sectionAlg s)
      (base_eq_of_comp_diagramBase (comp_sectionAlg_diagramBase s Γ))).app m x =
      (F.map ((Γ ⋙ (overDown I).op ⋙ (Over.forget (I : MultiSimplex n)).op).map
        (hT.from x.right))).app m (s.app (m := m) (x ⋙ Γ ⋙ (overDown I).op)) := by
  let z : (nerve (Over (I : MultiSimplex n))ᵒᵖ).obj m :=
    (x ⋙ Γ ⋙ (overDown I).op : ComposableArrows _ m.unop.len)
  let p := nerveMap (Over.forget (I : MultiSimplex n)).op
  have key : ∀ (y : (nerve (Over (I : MultiSimplex n))ᵒᵖ).obj m), y = z →
      ∀ {c d : (MultiSimplex n)ᵒᵖ} (h : (NerveSection.chain p y).right = c) (a : c ⟶ d)
        (a' : (NerveSection.chain p z).right ⟶ d), a ≍ a' →
      (F.map (𝟙 d)).app m ((F.map a).app m ((F.map (eqToHom h)).app m (s.app y))) =
        (F.map a').app m (s.app z) := by
    rintro y rfl c d rfl a a' ha
    obtain rfl := eq_of_heq ha
    rw [eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  exact key _ ((nerve (Over (I : MultiSimplex n))ᵒᵖ).map_id_apply _ z) _ _ _
    (Canon.RelativeNerve.eqToHom_comp_app_heq _ _ _)

end

variable (b : (Over (DeltaN.of.{u} I))ᵒᵖ)

/-- The cellular objects over an object, without the universe of the objects. -/
def belowDown : Below (DeltaN.cellular I).op b ⥤
    CostructuredArrow (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op
      ((overDown I).op.obj b) where
  obj k :=
    let X : MultiSimplex.CellularOver (I : MultiSimplex n) :=
      ⟨(overDown I).obj k.left.obj.unop, k.left.property⟩
    CostructuredArrow.mk (Y := op X)
      (show (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op.obj (op X) ⟶ _ from
        ((overDown I).map k.hom.unop).op)
  map {X Y} f :=
    let g : (⟨(overDown I).obj Y.left.obj.unop, Y.left.property⟩ :
        MultiSimplex.CellularOver (I : MultiSimplex n)) ⟶
          ⟨(overDown I).obj X.left.obj.unop, X.left.property⟩ :=
      ObjectProperty.homMk ((overDown I).map f.left.hom.unop)
    CostructuredArrow.homMk g.op
      (Quiver.Hom.unop_inj (((overDown I).map_comp Y.hom.unop f.left.hom.unop).symm.trans
        (congrArg (fun g ↦ (overDown I).map g.unop) (CostructuredArrow.w f))))

/-- The cellular objects over an object, with their universe lifted. -/
def belowUp : CostructuredArrow (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op
    ((overDown I).op.obj b) ⥤ Below (DeltaN.cellular I).op b where
  obj k :=
    let X : (DeltaN.cellular.{u} I).op.FullSubcategory :=
      ⟨op ((overUp I).obj k.left.unop.obj), k.left.unop.property⟩
    CostructuredArrow.mk (Y := X)
      (show (DeltaN.cellular.{u} I).op.ι.obj X ⟶ b from ((overUp I).map k.hom.unop).op)
  map {X Y} f := CostructuredArrow.homMk
    (ObjectProperty.homMk ((overUp I).map f.left.unop.hom).op)
    (Quiver.Hom.unop_inj (((overUp I).map_comp Y.hom.unop f.left.unop.hom).symm.trans
      (congrArg (fun g ↦ (overUp I).map g.unop) (CostructuredArrow.w f))))

/-- The chains of cellular objects over an object in the two universes. -/
def belowChainIso : nerve (Below (DeltaN.cellular I).op b) ≅
    SSet.uliftFunctor.{u, 0}.obj
      (nerve (CostructuredArrow (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op
        ((overDown I).op.obj b))) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨x ⋙ belowDown b⟩
      invFun := fun y ↦ y.down ⋙ belowUp b
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    fun _ ↦ rfl

/-- The cone of the cellular objects over an object, in both universes. -/
theorem foldFirst_comp_cone :
    (Cyl.topIncl (K := Below (DeltaN.cellular I).op b) (r := 0) ⋙ Cyl.foldFirst) ⋙
        cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b) ⋙ (overDown I).op =
      Functor.prod' (CategoryTheory.Prod.snd (Below (DeltaN.cellular I).op b × Fin 1) (Fin 2))
          (CategoryTheory.Prod.fst (Below (DeltaN.cellular I).op b × Fin 1) (Fin 2) ⋙
            CategoryTheory.Prod.fst (Below (DeltaN.cellular I).op b) (Fin 1) ⋙ belowDown b) ⋙
        commaProj (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op
          ((overDown I).op.obj b) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨⟨k, i⟩, e⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
    have h := leOfHom f.2
    match e, e' with
    | 0, 0 => exact heq_of_eq (Category.id_comp _).symm
    | 0, 1 => exact HEq.rfl
    | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => exact HEq.rfl

/-- The arrows to the apex of the cone of the cellular objects over an object, in both universes. -/
theorem map_from_foldFirst (p : (Below (DeltaN.cellular I).op b × Fin 1) × Fin 2) :
    ((cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b) :
        Join (Below (DeltaN.cellular I).op b) (Fin 1) ⥤ _) ⋙ (overDown I).op ⋙
        (Over.forget (I : MultiSimplex n)).op).map
          ((isTerminalRightZero (Below (DeltaN.cellular I).op b)).from
            ((Cyl.topIncl (K := Below (DeltaN.cellular I).op b) (r := 0) ⋙
              Cyl.foldFirst).obj p)) ≍
      (Over.forget (I : MultiSimplex n)).op.map ((commaToConst
        (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op ((overDown I).op.obj b)).app
          (p.2, (belowDown b).obj p.1.1)) := by
  obtain ⟨⟨k, i⟩, e⟩ := p
  match e with
  | 0 => exact heq_of_eq (congrArg (fun g ↦
      ((overDown I).op ⋙ (Over.forget (I : MultiSimplex n)).op).map g) (Category.comp_id k.hom))
  | 1 => exact HEq.rfl

/-- **The cocone of the cellular objects over an object** in the value of a section at it. -/
theorem cylinder_terminalValue_sectionAlg :
    cylinder (Below (DeltaN.cellular I).op b) ≫ terminalValue (isTerminalRightZero _) _ (𝟙 _)
        (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ sectionAlg s)
          (base_eq_of_comp_diagramBase (comp_sectionAlg_diagramBase s _)) =
      (belowChainIso b).hom ▷ Δ[1] ≫ nerveCylinder _ ≫
        atObject (G := (Over.forget (I : MultiSimplex n)).op)
          (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op ((overDown I).op.obj b)
            (s.pullback (nerveMap (commaProj _ _))) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
  refine (terminalValue_sectionAlg_app s _ m _).trans ?_
  let w : ComposableArrows ((Below (DeltaN.cellular I).op b × Fin 1) × Fin 2) m.unop.len :=
    ((x : ComposableArrows _ m.unop.len).prod' ((Functor.const _).obj 0)).prod'
      (SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor
  have key : ∀ (y y' : ComposableArrows (Over (I : MultiSimplex n))ᵒᵖ m.unop.len), y = y' →
      ∀ {c} (a : (Over.forget (I : MultiSimplex n)).op.obj y.right ⟶ c)
        (a' : (Over.forget (I : MultiSimplex n)).op.obj y'.right ⟶ c), a ≍ a' →
        (F.map a).app m (s.app (m := m) y) = (F.map a').app m (s.app (m := m) y') := by
    rintro y _ rfl c a a' h
    rw [eq_of_heq h]
  exact key _ _ (congrArg (w ⋙ ·) (foldFirst_comp_cone b)) _ _ (map_from_foldFirst b w.right)

/-- The value of a section at an object is that of the apex of its cone. -/
theorem terminalValue_sectionAlg_rightVertex :
    (terminalValue (isTerminalRightZero _) _ (𝟙 _)
        (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ sectionAlg s)
          (base_eq_of_comp_diagramBase (comp_sectionAlg_diagramBase s _))).app _
        (rightVertex (Below (DeltaN.cellular I).op b) 0 0) =
      s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ ((overDown I).op.obj b)) := by
  let d := (overDown I).op.obj b
  let x : ComposableArrows (Over (I : MultiSimplex n))ᵒᵖ 0 :=
    rightVertex (Below (DeltaN.cellular I).op b) 0 0 ⋙
      cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b) ⋙ (overDown I).op
  have h := Canon.NerveSection.app_vertex s (𝟙 (op ⦋0⦌)) (d := d) (w := x)
    ((ComposableArrows.ext₀ rfl : x = ComposableArrows.mk₀ d).trans
      ((nerve (Over (I : MultiSimplex n))ᵒᵖ).map_id_apply (op ⦋0⦌) (ComposableArrows.mk₀ d)).symm)
    (𝟙 d) HEq.rfl
  exact (terminalValue_sectionAlg_app s _ _ _).trans (h.trans ((F.obj _).map_id_apply _ _))

/-- **Left extended sections are left Kan extensions** of their restriction to the cellular objects:
each value is the colimit over the base of the values at the cellular objects over the object. -/
theorem isColimitOver_sectionAlg [∀ c, Quasicategory (F.obj c)]
    (hs : s.IsLeftExtended (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op) :
    NerveCone.IsColimitOver (diagramBase F)
      (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ sectionAlg s) := by
  refine NerveCone.isColimitOver_of_terminalValue (comp_sectionAlg_diagramBase s _) fun {c} f ↦ ?_
  have h := (Published3.Links.LeftExtendedSection.isLeftExtended_iff_isColimitCylinder _ _).1 hs
    ((overDown I).op.obj b) c f
  refine (congrArg₂ IsColimitCylinder ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ F.map f) (cylinder_terminalValue_sectionAlg s b)))
      (congrArg ((F.map f).app _) (terminalValue_sectionAlg_rightVertex s b))).mpr ?_
  obtain ⟨H, hH, -⟩ := h.exists_homotopy
  refine (congrArg (IsColimitCylinder · _) (Category.assoc _ _ _)).mpr ?_
  refine (congrArg (IsColimitCylinder · _) (congrArg (_ ▷ _ ≫ ·) (Category.assoc _ _ _))).mpr ?_
  exact (IsColimitCylinder.precomp_iff_rightAnodyne ((congrArg (ι₁ ≫ ·) hH.symm).trans H.h₁) _
    (rightAnodyne.of_isIso _)).2 h

end InfinityCat
