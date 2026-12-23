import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.MapExtension
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ConstantFamilies

/-!
# The sections of families of calculi over simplices

A family of graphical calculi over a simplex has the calculus of its sections, and a face of the
simplex restricts them.  So the sections form a functor on the category of the simplices of `Brd`.
The maps from a calculus to the sections of a family are the maps from the constant family.

## Main definitions

* `Supplements.constantCalculi p`: the constant families of calculi over a simplex.
* `Supplements.simplexSections`: the sections of the families over the simplices of `Brd`.
* `Supplements.sectionsEquiv`: the maps to the sections.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace Supplements

section Sections

variable {P Q : PictureCellᵒᵖ ⥤ Type} {X : SSet.{0}} {a : Q ⟶ P} {b : Q ⟶ pictureParam.op ⋙ X}
  (h : ∀ J, Function.Bijective fun q : Q.obj J => (a.app J q, b.app J q))
  {F : Q.Elements ⥤ SSet.{0}} {B : P.Elements ⥤ SSet.{0}}

/-- Maps to the sections are determined by their values. -/
theorem sectionsOver.hom_ext {u v : B ⟶ (sectionsOver h).obj F}
    (e : Functor.whiskerLeft (CategoryOfElements.map a) u ≫ (sectionsOver.counit h).app F =
      Functor.whiskerLeft (CategoryOfElements.map a) v ≫ (sectionsOver.counit h).app F) :
    u = v := by
  refine NatTrans.ext <| funext fun c => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext <| funext fun w => funext fun f => ?_
  let q : Q.Elements := (ofSimplex h).obj w
  let i : w ⟶ (withSimplex a b).obj q := (ofSimplex.unit h).app w
  have hi : (ofSimplex h).map i ≫ (ofSimplex.counit h).app q = 𝟙 q :=
    Subtype.ext (Category.comp_id _)
  have key (u : B ⟶ (sectionsOver h).obj F) : ((u.app c).app m s).1 w f =
      ((Functor.whiskerLeft (CategoryOfElements.map a) u ≫ (sectionsOver.counit h).app F).app q).app
        m ((B.map (f ≫ i.1)).app m s) := by
    have h₁ : ((u.app _).app m ((B.map (f ≫ i.1)).app m s)).1 ((withSimplex a b).obj q) (𝟙 _) =
        ((u.app c).app m s).1 ((withSimplex a b).obj q) ((f ≫ i.1) ≫ 𝟙 _) :=
      congrArg (fun t => (t.app m s).1 ((withSimplex a b).obj q) (𝟙 _)) (u.naturality (f ≫ i.1))
    refine Eq.trans ?_ (congrArg ((F.map ((ofSimplex.counit h).app q)).app m) h₁).symm
    rw [Category.comp_id, ← ((u.app c).app m s).2 i f]
    refine Eq.trans ?_ (congrArg (fun t => t.app m (((u.app c).app m s).1 w f))
      (F.map_comp ((ofSimplex h).map i) ((ofSimplex.counit h).app q)))
    rw [hi, F.map_id]
    rfl
  rw [key u, key v, e]

end Sections

variable {p : SimplexCategory}

/-- A calculus as a constant family over a simplex. -/
abbrev constantCalculi (p : SimplexCategory) : CalculusFamilies ⦋0⦌ ⥤ CalculusFamilies p :=
  CalculusFamilies.restrict (SimplexCategory.const p ⦋0⦌ 0)

/-- The values of the sections. -/
def familySections.value (F : CalculusFamilies p) :
    (constantCalculi p).obj ((familySections p).obj F) ⟶ F :=
  familySections.counit.app F

/-- Maps to the sections are determined by their values. -/
theorem familySections.hom_ext {G : CalculusFamilies ⦋0⦌} {F : CalculusFamilies p}
    {u v : G ⟶ (familySections p).obj F}
    (h : (constantCalculi p).map u ≫ value F = (constantCalculi p).map v ≫ value F) : u = v :=
  Subtype.ext (sectionsOver.hom_ext bijective_framingOperator (congrArg Subtype.val h))

/-- The map to the sections that a map from a constant family gives. -/
def familySections.lift {G : CalculusFamilies ⦋0⦌} {F : CalculusFamilies p}
    (w : (constantCalculi p).obj G ⟶ F) : G ⟶ (familySections p).obj F :=
  ⟨sectionsOver.lift bijective_framingOperator w.1, fun ⟨J, x⟩ => by
    let y : (solidFramings p).Elements := (solidFramings p).elementsMk J (x.1, OrderHom.const _ 0)
    have hy : (CategoryOfElements.map (solidFramings.map (SimplexCategory.const p ⦋0⦌ 0))).obj y =
        ⟨J, x⟩ := Sigma.ext rfl (heq_of_eq (Prod.ext rfl (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))))
    rw [← hy]
    refine ((familySections.counit.app F).2 y).of_comp_right ?_
    exact (congrArg (fun t => IsWeakEquivalence (t.app y))
      (sectionsOver.lift_counit bijective_framingOperator w.1)).mpr (w.2 y)⟩

/-- The values of the map to the sections. -/
theorem familySections.lift_value {G : CalculusFamilies ⦋0⦌} {F : CalculusFamilies p}
    (w : (constantCalculi p).obj G ⟶ F) : (constantCalculi p).map (lift w) ≫ value F = w :=
  Subtype.ext (sectionsOver.lift_counit bijective_framingOperator w.1)

/-- A family of calculi over a simplex of `Brd`. -/
abbrev toFamily (x : Brd.Elements) : CalculusFamilies x.1.unop :=
  ⟨x.2.1, x.2.2⟩

/-- A face of a simplex of `Brd` is the restriction of the family. -/
theorem restrict_toFamily {x y : Brd.Elements} (f : x ⟶ y) :
    (CalculusFamilies.restrict f.1.unop).obj (toFamily x) = toFamily y :=
  EquivalenceCategory.ext (congrArg Subtype.val f.2)

/-- The restriction to a face of a map from a constant family. -/
def mapFace {x y : Brd.Elements} (f : x ⟶ y) {G : CalculusFamilies ⦋0⦌}
    (v : (constantCalculi x.1.unop).obj G ⟶ toFamily x) :
    (constantCalculi y.1.unop).obj G ⟶ toFamily y :=
  (CalculusFamilies.restrict f.1.unop).map v ≫ eqToHom (restrict_toFamily f)

/-- The restriction to a face after a map of calculi. -/
theorem mapFace_map {x y : Brd.Elements} (f : x ⟶ y) {G G' : CalculusFamilies ⦋0⦌} (u : G ⟶ G')
    (v : (constantCalculi x.1.unop).obj G' ⟶ toFamily x) :
    mapFace f ((constantCalculi x.1.unop).map u ≫ v) =
      (constantCalculi y.1.unop).map u ≫ mapFace f v :=
  (congrArg (· ≫ eqToHom (restrict_toFamily f))
    ((CalculusFamilies.restrict f.1.unop).map_comp _ v)).trans (Category.assoc _ _ _)

/-- The restriction to a face of a face. -/
theorem mapFace_comp {x y z : Brd.Elements} (f : x ⟶ y) (g : y ⟶ z) {G : CalculusFamilies ⦋0⦌}
    (v : (constantCalculi x.1.unop).obj G ⟶ toFamily x) :
    mapFace (f ≫ g) v = mapFace g (mapFace f v) := by
  have key {A B : Type 1} [Category.{0} A] [Category.{0} B] (R : A ⥤ B) {a b c : A} {d : B}
      (v : a ⟶ b) (h : b = c) (h' : R.obj c = d) (h'' : R.obj b = d) :
      R.map v ≫ eqToHom h'' = R.map (v ≫ eqToHom h) ≫ eqToHom h' := by
    subst h h'
    simp
  exact key (CalculusFamilies.restrict g.1.unop) ((CalculusFamilies.restrict f.1.unop).map v)
    (restrict_toFamily f) (restrict_toFamily g) (restrict_toFamily (f ≫ g))

/-- The restriction to the whole simplex. -/
theorem mapFace_id (x : Brd.Elements) {G : CalculusFamilies ⦋0⦌}
    (v : (constantCalculi x.1.unop).obj G ⟶ toFamily x) : mapFace (𝟙 x) v = v :=
  Category.comp_id v

/-- The map of the sections that a face gives. -/
def sectionsToFace {x y : Brd.Elements} (f : x ⟶ y) :
    (familySections x.1.unop).obj (toFamily x) ⟶ (familySections y.1.unop).obj (toFamily y) :=
  familySections.lift (mapFace f (familySections.value (toFamily x)))

/-- The sections that a map from a constant family gives restrict to faces. -/
theorem familySections.lift_comp_sectionsToFace {x y : Brd.Elements} (f : x ⟶ y)
    {G : CalculusFamilies ⦋0⦌} (v : (constantCalculi x.1.unop).obj G ⟶ toFamily x) :
    lift v ≫ sectionsToFace f = lift (mapFace f v) := by
  have key {G' : CalculusFamilies ⦋0⦌} {u : G ⟶ G'}
      {v' : (constantCalculi x.1.unop).obj G' ⟶ toFamily x}
      (h : (constantCalculi x.1.unop).map u ≫ v' = v) :
      u ≫ lift (mapFace f v') = lift (mapFace f v) := by
    refine hom_ext ?_
    rw [lift_value, Functor.map_comp, Category.assoc, lift_value, ← mapFace_map, h]
  exact key (lift_value v)

/-- The sections over a face of a face. -/
theorem sectionsToFace_comp {x y z : Brd.Elements} (f : x ⟶ y) (g : y ⟶ z) :
    sectionsToFace (f ≫ g) = sectionsToFace f ≫ sectionsToFace g :=
  (congrArg familySections.lift (mapFace_comp f g _)).trans
    (familySections.lift_comp_sectionsToFace g _).symm

/-- The sections over the whole simplex. -/
theorem sectionsToFace_id (x : Brd.Elements) : sectionsToFace (𝟙 x) = 𝟙 _ := by
  have key {G : CalculusFamilies ⦋0⦌} {v : (constantCalculi x.1.unop).obj G ⟶ toFamily x}
      {u : G ⟶ (familySections x.1.unop).obj (toFamily x)}
      (h : (constantCalculi x.1.unop).map u ≫ familySections.value _ = v) :
      familySections.lift (mapFace (𝟙 x) v) = u :=
    familySections.hom_ext ((familySections.lift_value _).trans ((mapFace_id x v).trans h.symm))
  refine key ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The sections of the families of calculi over the simplices of `Brd`. -/
def simplexSections : Brd.Elements ⥤ CalculusFamilies ⦋0⦌ where
  obj x := (familySections x.1.unop).obj (toFamily x)
  map := sectionsToFace
  map_id := sectionsToFace_id
  map_comp := sectionsToFace_comp

/-- The maps from a calculus to the sections of a family are the maps from the constant family. -/
def sectionsEquiv (G : CalculusFamilies ⦋0⦌) (x : Brd.Elements) :
    ((constantCalculi x.1.unop).obj G ⟶ toFamily x) ≃ (G ⟶ simplexSections.obj x) where
  toFun := familySections.lift
  invFun u := (constantCalculi x.1.unop).map u ≫ familySections.value (toFamily x)
  left_inv := familySections.lift_value
  right_inv _ := familySections.hom_ext (familySections.lift_value _)

/-- This is natural in the simplex. -/
theorem sectionsEquiv_naturality {G : CalculusFamilies ⦋0⦌} {x y : Brd.Elements} (f : x ⟶ y)
    (v : (constantCalculi x.1.unop).obj G ⟶ toFamily x) :
    sectionsEquiv G x v ≫ simplexSections.map f = sectionsEquiv G y (mapFace f v) :=
  familySections.lift_comp_sectionsToFace f v

end Supplements

end
