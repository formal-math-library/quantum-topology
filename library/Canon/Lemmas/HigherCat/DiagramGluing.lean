import Canon.Lemmas.HigherCat.CommaSquare
import Canon.Lemmas.HigherCat.DiagramCoextension
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Diagrams of spaces glued from two restrictions

A diagram of spaces has two restrictions, with an isomorphism between the common parts of these.
Conversely let two diagrams be given with an equivalence from the common part of the second to that
of the first.  The homotopy fibre product of their coextensions over the coextension of the common
part is the glued diagram.  If it has the property that is asked of the diagrams and restricts to
the given ones, and if each diagram is glued from its restrictions, then the nerve of the category
of diagrams is that of the category of pairs of diagrams with an equivalence of the common parts.

## Main definitions

* `Supplements.EquivalenceCategory.parts`: the two restrictions of a diagram.
* `Supplements.EquivalenceCategory.glue`: the glued diagram.

## Main results

* `Supplements.EquivalenceCategory.isWeakEquivalence_nerveMap_parts`
-/

universe v u

open CategoryTheory Simplicial HigherCat FurtherTheory.FusionLoops.HigherCat

noncomputable section

namespace Supplements.EquivalenceCategory

/-- A natural transformation of functors to a comma category, from its two components. -/
def toCommaHom {A B C D : Type (max u v)} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} D] {q q' : D ⥤ A} {r r' : D ⥤ B} {s : A ⥤ C} {t : B ⥤ C} {e : r ⋙ t ⟶ q ⋙ s}
    {e' : r' ⋙ t ⟶ q' ⋙ s} (a : r ⟶ r') (b : q ⟶ q')
    (h : ∀ d, t.map (a.app d) ≫ e'.app d = e.app d ≫ s.map (b.app d)) :
    toComma e ⟶ toComma e' where
  app d := ⟨a.app d, b.app d, h d⟩
  naturality _ _ f := CommaMorphism.ext (a.naturality f) (b.naturality f)

theorem comp_comp_eq {X Y Y' Z W : SSet.{0}} {p : W ⟶ X} {a : X ⟶ Y} {b : Y ⟶ Z} {p' : W ⟶ Y'}
    {a' : Y' ⟶ Y} {x : Y' ⟶ Z} (h : p ≫ a = p' ≫ a') (h' : a' ≫ b = x) : p ≫ a ≫ b = p' ≫ x := by
  rw [← Category.assoc, h, Category.assoc, h']

variable {D J₁ J₂ J₀ : Type} [SmallCategory D] [SmallCategory J₁] [SmallCategory J₂]
  [SmallCategory J₀] {P : ObjectProperty (D ⥤ SSet.{0})} {P₁ : ObjectProperty (J₁ ⥤ SSet.{0})}
  {P₂ : ObjectProperty (J₂ ⥤ SSet.{0})} {P₀ : ObjectProperty (J₀ ⥤ SSet.{0})}

/-! ### Levelwise homotopy fibre products of families of diagrams -/

section

variable {A : Type*} [Category A] {K₁ K₂ K₀ : A ⥤ D ⥤ SSet.{0}} (α : K₁ ⟶ K₀) (β : K₂ ⟶ K₀)

/-- The levelwise homotopy fibre products of a family of cospans of diagrams. -/
def hoPullbackDiagram : A ⥤ D ⥤ SSet.{0} where
  obj a := hoPullbackFunctor (α.app a) (β.app a)
  map f := hoPullbackFunctor.map (K₁.map f) (K₂.map f) (K₀.map f) (α.naturality f).symm
    (β.naturality f).symm
  map_id a := (hoPullbackFunctor.map_congr _ _ (K₁.map_id a) (K₂.map_id a) (K₀.map_id a)).trans
    (NatTrans.ext (funext fun _ => hoPullback.map_id _ _))
  map_comp f g := by
    rw [hoPullbackFunctor.map_comp]
    exact hoPullbackFunctor.map_congr _ _ (K₁.map_comp f g) (K₂.map_comp f g) (K₀.map_comp f g)

/-- The first projection. -/
def hoPullbackDiagramFst : hoPullbackDiagram α β ⟶ K₁ where
  app a := hoPullbackFunctor.fst (α.app a) (β.app a)
  naturality _ _ f := hoPullbackFunctor.map_fst _ _ _ (α.naturality f).symm (β.naturality f).symm

/-- The second projection. -/
def hoPullbackDiagramSnd : hoPullbackDiagram α β ⟶ K₂ where
  app a := hoPullbackFunctor.snd (α.app a) (β.app a)
  naturality _ _ f := hoPullbackFunctor_map_snd _ _ _ (α.naturality f).symm (β.naturality f).symm

/-- The paths between the values of the two projections. -/
def hoPullbackDiagramPath : hoPullbackDiagram α β ⟶
    K₀ ⋙ (Functor.whiskeringRight D SSet.{0} SSet.{0}).obj (ihom Δ[1]) where
  app a :=
    { app d := hoPullback.path ((α.app a).app d) ((β.app a).app d)
      naturality _ _ f := hoPullback.map_path _ _ _ ((α.app a).naturality f).symm
        ((β.app a).naturality f).symm }
  naturality _ _ f := NatTrans.ext (funext fun d => hoPullback.map_path _ _ _
    (congrArg (fun t => t.app d) (α.naturality f).symm)
    (congrArg (fun t => t.app d) (β.naturality f).symm))

end

/-! ### Diagrams of paths -/

section

variable (hP : ∀ X, P X → P (X ⋙ ihom Δ[1]))

/-- The diagrams of paths in the values of a diagram. -/
def paths : EquivalenceCategory P ⥤ EquivalenceCategory P :=
  lift (forget P ⋙ (Functor.whiskeringRight _ _ _).obj (ihom Δ[1])) (fun X => hP _ X.property)
    fun {X Y} f j => (isWeakEquivalence_pathSpace_ev (Y.diagram.obj j) 0).of_comp_right
      ((congrArg IsWeakEquivalence (pathSpace.map_ev (f.1.app j) 0)).mpr
        ((isWeakEquivalence_pathSpace_ev (X.diagram.obj j) 0).comp (f.2 j)))

/-- The ends of the paths. -/
def pathsEv (i : Fin 2) : paths hP ⟶ 𝟭 _ where
  app X := ⟨{ app j := pathSpace.ev (X.diagram.obj j) i
              naturality _ _ f := pathSpace.map_ev (X.diagram.map f) i },
    fun j => isWeakEquivalence_pathSpace_ev (X.diagram.obj j) i⟩
  naturality _ _ f := Subtype.ext (NatTrans.ext (funext fun j => pathSpace.map_ev (f.1.app j) i))

end

/-! ### The parts of a diagram -/

variable {i₁ : J₁ ⥤ D} {i₂ : J₂ ⥤ D} {j₁ : J₀ ⥤ J₁} {j₂ : J₀ ⥤ J₂}

section

variable (ε : j₂ ⋙ i₂ ≅ j₁ ⋙ i₁) (hq : ∀ F, P F → P₁ (i₁ ⋙ F)) (hr : ∀ F, P F → P₂ (i₂ ⋙ F))
  (hs : ∀ X, P₁ X → P₀ (j₁ ⋙ X)) (ht : ∀ Y, P₂ Y → P₀ (j₂ ⋙ Y))

/-- The isomorphism between the common parts of two restrictions. -/
def exchange : restrict i₂ hr ⋙ restrict j₂ ht ⟶ restrict i₁ hq ⋙ restrict j₁ hs where
  app F := ⟨Functor.whiskerRight ε.hom F.diagram,
    fun j => isWeakEquivalence_of_isIso (F.diagram.map (ε.hom.app j))⟩
  naturality _ _ f := Subtype.ext (NatTrans.ext (funext fun j =>
    (f.1.naturality (ε.hom.app j)).symm))

/-- A natural map given by an equality of functors of shapes is the one of the equality of
restrictions. -/
theorem eq_eqToHom {a b : J₀ ⥤ D} (h : a = b) {ha : ∀ F, P F → P₀ (a ⋙ F)}
    {hb : ∀ F, P F → P₀ (b ⋙ F)} (w : restrict a ha = restrict b hb)
    (τ : restrict a ha ⟶ restrict b hb)
    (hτ : ∀ F, (τ.app F).1 = Functor.whiskerRight (eqToHom h) F.diagram) : τ = eqToHom w := by
  subst h
  exact NatTrans.ext (funext fun F => Subtype.ext ((hτ F).trans
    (NatTrans.ext (funext fun j => F.diagram.map_id _))))

theorem exchange_eqToIso (h : j₂ ⋙ i₂ = j₁ ⋙ i₁)
    (w : restrict i₁ hq ⋙ restrict j₁ hs = restrict i₂ hr ⋙ restrict j₂ ht) :
    exchange (eqToIso h) hq hr hs ht = eqToHom w.symm :=
  eq_eqToHom (ha := fun F hF => ht _ (hr F hF)) (hb := fun F hF => hs _ (hq F hF)) h w.symm _
    fun _ => rfl

end

/-! ### Gluing -/

variable (E₁ : Coextension P P₁ i₁) (E₂ : Coextension P P₂ i₂) (E₀ : Coextension P P₀ (j₁ ⋙ i₁))
  (ε : j₂ ⋙ i₂ ≅ j₁ ⋙ i₁) {hs : ∀ X, P₁ X → P₀ (j₁ ⋙ X)} {ht : ∀ Y, P₂ Y → P₀ (j₂ ⋙ Y)}

/-- The coextension of the first diagram maps to that of its common part. -/
def leftLeg : Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₁ ⋙ E₁.functor ⟶
    Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₁ ⋙
      (Functor.whiskeringLeft _ _ _).obj j₁ ⋙ E₀.functor where
  app c := E₀.adj.homEquiv (E₁.functor.obj c.right.diagram) (j₁ ⋙ c.right.diagram)
    (Functor.whiskerLeft j₁ (E₁.adj.counit.app c.right.diagram))
  naturality c c' f := by
    refine (E₀.adj.homEquiv_naturality_left _ _).symm.trans (Eq.trans ?_
      (E₀.adj.homEquiv_naturality_right _ (Functor.whiskerLeft j₁ f.right.1)))
    exact congrArg (E₀.adj.homEquiv _ _) (congrArg (Functor.whiskerLeft j₁)
      (E₁.adj.counit.naturality f.right.1))

/-- The coextension of the second diagram maps to that of the common part of the first. -/
def rightLeg : Comma.fst (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₂ ⋙ E₂.functor ⟶
    Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₁ ⋙
      (Functor.whiskeringLeft _ _ _).obj j₁ ⋙ E₀.functor where
  app c := E₀.adj.homEquiv (E₂.functor.obj c.left.diagram) (j₁ ⋙ c.right.diagram)
    (Functor.whiskerRight ε.inv (E₂.functor.obj c.left.diagram) ≫
      Functor.whiskerLeft j₂ (E₂.adj.counit.app c.left.diagram) ≫ c.hom.1)
  naturality c c' f := by
    refine (E₀.adj.homEquiv_naturality_left _ _).symm.trans (Eq.trans ?_
      (E₀.adj.homEquiv_naturality_right _ (Functor.whiskerLeft j₁ f.right.1)))
    refine congrArg (E₀.adj.homEquiv _ _) (NatTrans.ext (funext fun j => ?_))
    have h₁ := (E₂.functor.map f.left.1).naturality (ε.inv.app j)
    have h₂ := congrArg (fun t => t.app (j₂.obj j)) (E₂.adj.counit.naturality f.left.1)
    have h₃ := congrArg (fun t => t.1.app j) f.w
    exact (comp_comp_eq h₁.symm rfl).trans
      (congrArg ((E₂.functor.obj c.left.diagram).map (ε.inv.app j) ≫ ·)
        ((comp_comp_eq h₂ rfl).trans
          (congrArg ((E₂.adj.counit.app c.left.diagram).app (j₂.obj j) ≫ ·) h₃)))

theorem leftLeg_comp_counit (c : Comma (restrict j₂ ht) (restrict j₁ hs)) :
    Functor.whiskerLeft (j₁ ⋙ i₁) ((leftLeg E₁ E₀).app c) ≫
      E₀.adj.counit.app (j₁ ⋙ c.right.diagram) =
        Functor.whiskerLeft j₁ (E₁.adj.counit.app c.right.diagram) :=
  (E₀.adj.homEquiv_counit _ _ _).symm.trans ((E₀.adj.homEquiv _ _).symm_apply_apply _)

theorem rightLeg_comp_counit (c : Comma (restrict j₂ ht) (restrict j₁ hs)) :
    Functor.whiskerLeft (j₁ ⋙ i₁) ((rightLeg E₂ E₀ ε).app c) ≫
      E₀.adj.counit.app (j₁ ⋙ c.right.diagram) =
        Functor.whiskerRight ε.inv (E₂.functor.obj c.left.diagram) ≫
          Functor.whiskerLeft j₂ (E₂.adj.counit.app c.left.diagram) ≫ c.hom.1 :=
  (E₀.adj.homEquiv_counit _ _ _).symm.trans ((E₀.adj.homEquiv _ _).symm_apply_apply _)

/-- The diagram glued from two diagrams with an equivalence of their common parts. -/
def glue : Comma (restrict j₂ ht) (restrict j₁ hs) ⥤ D ⥤ SSet.{0} :=
  hoPullbackDiagram (leftLeg E₁ E₀) (rightLeg E₂ E₀ ε)

/-- The glued diagram maps to the coextension of the first diagram. -/
def glueFst : glue E₁ E₂ E₀ ε ⟶
    Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₁ ⋙ E₁.functor :=
  hoPullbackDiagramFst (leftLeg E₁ E₀) (rightLeg E₂ E₀ ε)

/-- The glued diagram maps to the coextension of the second diagram. -/
def glueSnd : glue E₁ E₂ E₀ ε ⟶
    Comma.fst (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₂ ⋙ E₂.functor :=
  hoPullbackDiagramSnd (leftLeg E₁ E₀) (rightLeg E₂ E₀ ε)

theorem isWeakEquivalence_glue_map {c c' : Comma (restrict j₂ ht) (restrict j₁ hs)} (f : c ⟶ c')
    (d : D) : IsWeakEquivalence (((glue E₁ E₂ E₀ ε).map f).app d) := by
  have (c : Comma (restrict j₂ ht) (restrict j₁ hs)) := E₁.kanComplex_functor c.right.property d
  have (c : Comma (restrict j₂ ht) (restrict j₁ hs)) := E₂.kanComplex_functor c.left.property d
  have (c : Comma (restrict j₂ ht) (restrict j₁ hs)) :=
    E₀.kanComplex_functor (hs _ c.right.property) d
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (E₁.isWeakEquivalence_map f.right.1 f.right.2 d) (E₂.isWeakEquivalence_map f.left.1 f.left.2 d)
    (E₀.isWeakEquivalence_map (Functor.whiskerLeft j₁ f.right.1) (fun _ => f.right.2 _) d)
    (congrArg (fun t => t.app d) ((leftLeg E₁ E₀).naturality f).symm)
    (congrArg (fun t => t.app d) ((rightLeg E₂ E₀ ε).naturality f).symm)

/-- The paths in the common part of the glued diagram, from its value in the first diagram to that
in the second. -/
def gluePath : glue E₁ E₂ E₀ ε ⋙ (Functor.whiskeringLeft _ _ _).obj (j₂ ⋙ i₂) ⟶
    Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ forget P₁ ⋙
      (Functor.whiskeringRight _ _ _).obj (ihom Δ[1]) ⋙ (Functor.whiskeringLeft _ _ _).obj j₁ :=
  Functor.whiskerLeft (glue E₁ E₂ E₀ ε) ((Functor.whiskeringLeft _ _ _).map ε.hom) ≫
    Functor.whiskerRight (hoPullbackDiagramPath (leftLeg E₁ E₀) (rightLeg E₂ E₀ ε))
      ((Functor.whiskeringLeft _ _ _).obj (j₁ ⋙ i₁)) ≫
      Functor.whiskerLeft (Comma.snd _ _ ⋙ forget P₁ ⋙ (Functor.whiskeringLeft _ _ _).obj j₁)
        (Functor.whiskerRight E₀.adj.counit ((Functor.whiskeringRight _ _ _).obj (ihom Δ[1])))

theorem gluePath_ev_zero (c : Comma (restrict j₂ ht) (restrict j₁ hs)) (j : J₀) :
    ((gluePath E₁ E₂ E₀ ε).app c).app j ≫ pathSpace.ev (c.right.diagram.obj (j₁.obj j)) 0 =
      ((glue E₁ E₂ E₀ ε).obj c).map (ε.hom.app j) ≫
        ((glueFst E₁ E₂ E₀ ε).app c).app (i₁.obj (j₁.obj j)) ≫
          (E₁.adj.counit.app c.right.diagram).app (j₁.obj j) := by
  have h₁ := pathSpace.map_ev ((E₀.adj.counit.app (j₁ ⋙ c.right.diagram)).app j) 0
  have h₂ := hoPullback.condition₀ (((leftLeg E₁ E₀).app c).app (i₁.obj (j₁.obj j)))
    (((rightLeg E₂ E₀ ε).app c).app (i₁.obj (j₁.obj j)))
  have h₃ := congrArg (fun t => t.app j) (leftLeg_comp_counit E₁ E₀ c)
  exact congrArg (((glue E₁ E₂ E₀ ε).obj c).map (ε.hom.app j) ≫ ·) ((congrArg
    (hoPullback.path _ _ ≫ ·) h₁).trans (comp_comp_eq h₂.symm h₃))

theorem gluePath_ev_one (c : Comma (restrict j₂ ht) (restrict j₁ hs)) (j : J₀) :
    ((gluePath E₁ E₂ E₀ ε).app c).app j ≫ pathSpace.ev (c.right.diagram.obj (j₁.obj j)) 1 =
      ((glueSnd E₁ E₂ E₀ ε).app c).app (i₂.obj (j₂.obj j)) ≫
        (E₂.adj.counit.app c.left.diagram).app (j₂.obj j) ≫ c.hom.1.app j := by
  have h₁ := pathSpace.map_ev ((E₀.adj.counit.app (j₁ ⋙ c.right.diagram)).app j) 1
  have h₂ := hoPullback.condition₁ (((leftLeg E₁ E₀).app c).app (i₁.obj (j₁.obj j)))
    (((rightLeg E₂ E₀ ε).app c).app (i₁.obj (j₁.obj j)))
  have h₃ := congrArg (fun t => t.app j) (rightLeg_comp_counit E₂ E₀ ε c)
  have h₄ : (E₂.functor.obj c.left.diagram).map (ε.hom.app j) ≫
      (E₂.functor.obj c.left.diagram).map (ε.inv.app j) = 𝟙 _ := by
    rw [← Functor.map_comp, ε.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact (congrArg (((glue E₁ E₂ E₀ ε).obj c).map (ε.hom.app j) ≫ ·) ((congrArg
    (hoPullback.path _ _ ≫ ·) h₁).trans (comp_comp_eq h₂.symm h₃))).trans
      (comp_comp_eq (((glueSnd E₁ E₂ E₀ ε).app c).naturality (ε.hom.app j)) (congrArg
        (· ≫ (E₂.adj.counit.app c.left.diagram).app (j₂.obj j) ≫ c.hom.1.app j) h₄))

variable (hs ht) in
/-- The two restrictions of a diagram, with the isomorphism of their common parts. -/
abbrev parts : EquivalenceCategory P ⥤ Comma (restrict j₂ ht) (restrict j₁ hs) :=
  toComma (exchange ε E₁.property_comp E₂.property_comp hs ht)

theorem unit_comp_legs (F : EquivalenceCategory P) :
    E₁.adj.unit.app F.diagram ≫ (leftLeg E₁ E₀).app ((parts E₁ E₂ ε hs ht).obj F) =
      E₂.adj.unit.app F.diagram ≫ (rightLeg E₂ E₀ ε).app ((parts E₁ E₂ ε hs ht).obj F) := by
  refine (E₀.adj.homEquiv_naturality_left _ _).symm.trans (Eq.trans ?_
    (E₀.adj.homEquiv_naturality_left _ _))
  refine congrArg (E₀.adj.homEquiv _ _) (NatTrans.ext (funext fun j => ?_))
  have h₁ := congrArg (fun t => t.app (j₁.obj j)) (E₁.adj.left_triangle_components F.diagram)
  have h₂ := congrArg (fun t => t.app (j₂.obj j)) (E₂.adj.left_triangle_components F.diagram)
  have h₃ := (E₂.adj.unit.app F.diagram).naturality (ε.inv.app j)
  have h₄ : F.diagram.map (ε.inv.app j) ≫ F.diagram.map (ε.hom.app j) = 𝟙 _ := by
    rw [← Functor.map_comp, ε.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact h₁.trans (Eq.symm ((comp_comp_eq h₃.symm rfl).trans ((congrArg (fun t =>
    F.diagram.map (ε.inv.app j) ≫ t ≫ F.diagram.map (ε.hom.app j)) h₂).trans h₄)))

variable (hs ht) in
/-- A diagram maps to the one glued from its parts, by constant paths. -/
def toGlue (F : EquivalenceCategory P) :
    F.diagram ⟶ (glue E₁ E₂ E₀ ε).obj ((parts E₁ E₂ ε hs ht).obj F) :=
  hoPullbackFunctor.lift (unit_comp_legs E₁ E₂ E₀ ε F)

/-- **Gluing of diagrams.** Let the glued diagrams have the property that is asked, restrict to the
given ones, and let each diagram be glued from its parts.  Then the category of diagrams and the
category of pairs of diagrams with an equivalence of the common parts have the same nerve. -/
theorem isWeakEquivalence_nerveMap_parts (hP : ∀ X, P₁ X → P₁ (X ⋙ ihom Δ[1]))
    (h : ∀ c : Comma (restrict j₂ ht) (restrict j₁ hs), P ((glue E₁ E₂ E₀ ε).obj c))
    (h₁ : ∀ (c : Comma (restrict j₂ ht) (restrict j₁ hs)) (j : J₁),
      IsWeakEquivalence (((glueFst E₁ E₂ E₀ ε).app c).app (i₁.obj j)))
    (h₂ : ∀ (c : Comma (restrict j₂ ht) (restrict j₁ hs)) (j : J₂),
      IsWeakEquivalence (((glueSnd E₁ E₂ E₀ ε).app c).app (i₂.obj j)))
    (h₃ : ∀ (F : EquivalenceCategory P) (d : D),
      IsWeakEquivalence ((toGlue E₁ E₂ E₀ ε hs ht F).app d)) :
    IsWeakEquivalence (nerveMap (parts E₁ E₂ ε hs ht)) := by
  let Ψ : Comma (restrict j₂ ht) (restrict j₁ hs) ⥤ EquivalenceCategory P :=
    lift (glue E₁ E₂ E₀ ε) h (isWeakEquivalence_glue_map E₁ E₂ E₀ ε)
  let u₁ : Ψ ⋙ E₁.restriction ⟶ Comma.snd (restrict j₂ ht) (restrict j₁ hs) :=
    liftHom (Functor.whiskerRight (glueFst E₁ E₂ E₀ ε) ((Functor.whiskeringLeft _ _ _).obj i₁) ≫
      Functor.whiskerLeft (Comma.snd _ _ ⋙ forget P₁) E₁.adj.counit) fun c j =>
        (h₁ c j).comp (E₁.isWeakEquivalence_counit c.right.diagram j)
  let u₂ : Ψ ⋙ E₂.restriction ⟶ Comma.fst (restrict j₂ ht) (restrict j₁ hs) :=
    liftHom (Functor.whiskerRight (glueSnd E₁ E₂ E₀ ε) ((Functor.whiskeringLeft _ _ _).obj i₂) ≫
      Functor.whiskerLeft (Comma.fst _ _ ⋙ forget P₂) E₂.adj.counit) fun c j =>
        (h₂ c j).comp (E₂.isWeakEquivalence_counit c.left.diagram j)
  let e : (Ψ ⋙ E₂.restriction) ⋙ restrict j₂ ht ⟶ (Ψ ⋙ E₁.restriction) ⋙ restrict j₁ hs :=
    Functor.whiskerLeft Ψ (exchange ε E₁.property_comp E₂.property_comp hs ht)
  let e₁ : (Ψ ⋙ E₂.restriction) ⋙ restrict j₂ ht ⟶
      Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ restrict j₁ hs :=
    e ≫ Functor.whiskerRight u₁ (restrict j₁ hs)
  let e₂ : (Ψ ⋙ E₂.restriction) ⋙ restrict j₂ ht ⟶
      (Comma.snd (restrict j₂ ht) (restrict j₁ hs) ⋙ paths hP) ⋙ restrict j₁ hs :=
    liftHom (gluePath E₁ E₂ E₀ ε) fun c j => (isWeakEquivalence_pathSpace_ev _ 0).of_comp_right
      ((congrArg IsWeakEquivalence (gluePath_ev_zero E₁ E₂ E₀ ε c j)).mpr ((e₁.app c).2 j))
  let a₀ : 𝟭 (EquivalenceCategory P) ⟶ parts E₁ E₂ ε hs ht ⋙ Ψ :=
    { app F := ⟨toGlue E₁ E₂ E₀ ε hs ht F, h₃ F⟩
      naturality F F' f := Subtype.ext (comp_hoPullbackFunctor_lift_eq
        (unit_comp_legs E₁ E₂ E₀ ε F) (unit_comp_legs E₁ E₂ E₀ ε F')
        ((leftLeg E₁ E₀).naturality ((parts E₁ E₂ ε hs ht).map f)).symm
        ((rightLeg E₂ E₀ ε).naturality ((parts E₁ E₂ ε hs ht).map f)).symm
        (E₁.adj.unit.naturality f.1) (E₂.adj.unit.naturality f.1)) }
  let a₁ : Ψ ⋙ parts E₁ E₂ ε hs ht ⟶ toComma e₁ := toCommaHom (e := e) (𝟙 _) u₁ fun c =>
    Category.id_comp _
  let a₂ : toComma e₂ ⟶ toComma e₁ := toCommaHom (𝟙 _)
    (Functor.whiskerLeft (Comma.snd _ _) (pathsEv hP 0)) fun c => (Category.id_comp _).trans
      (Subtype.ext (NatTrans.ext (funext fun j => (gluePath_ev_zero E₁ E₂ E₀ ε c j).symm)))
  let a₃ : toComma e₂ ⟶ 𝟭 _ := toCommaHom (e' := Comma.natTrans (restrict j₂ ht) (restrict j₁ hs))
    u₂ (Functor.whiskerLeft (Comma.snd _ _) (pathsEv hP 1)) fun c =>
      Subtype.ext (NatTrans.ext (funext fun j => (gluePath_ev_one E₁ E₂ E₀ ε c j).symm))
  exact FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _ Ψ
    (Zigzag.of_inv a₀) (((Zigzag.of_hom a₁).trans (Zigzag.of_inv a₂)).trans (Zigzag.of_hom a₃))

end Supplements.EquivalenceCategory
