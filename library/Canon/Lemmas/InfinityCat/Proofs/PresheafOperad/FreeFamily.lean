import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeHom

/-!
# Families of infinity-categories and of presentable ones

The simplicial category with families of infinity-categories on the left and families of presentable
infinity-categories on the right.  Out of a family on the left it has all morphisms of families, on
the right the multilinear ones, and none from right to left.  Free morphisms from left to right are
homotopy coCartesian over pointed finite sets and sides.

## Main definition and result

* `InfinityCat.FreeFamily.subcategory L o`
* `InfinityCat.FreeFamily.isHomotopyCoCartesian_of_isFreeHom`
-/

universe w u x

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.FreeFamily

variable {A O : Type x} (L : A → CatFamily.{u}) (o : O → PresentableFamily.{w, u})

/-- The family of an object. -/
def familyOf : A ⊕ O → CatFamily.{u} :=
  Sum.elim L fun x => PresentableFamily.toCatFamily (o x)

/-- The members of the mapping objects: all maps from a family on the left, the multilinear maps
on the right, and no maps from right to left. -/
def hom (x y : A ⊕ O) : (sHom (familyOf L o x) (familyOf L o y)).Subcomplex :=
  match x, y with
  | .inl _, _ => ⊤
  | .inr _, .inl _ => ⊥
  | .inr x, .inr y => PresentableFamily.subcategory.{w, u}.hom (o x) (o y)

/-- The simplicial category of the families on both sides. -/
def subcategory : SimplicialSubcategory CatFamily.{u} (A ⊕ O) where
  obj := familyOf L o
  hom := hom L o
  id_mem := by
    rintro (x | x)
    · trivial
    · exact PresentableFamily.subcategory.{w, u}.id_mem (o x)
  comp_mem {x y z d a b} ha hb := by
    rcases x with x | x
    · trivial
    · rcases y with y | y
      · exact ha.elim
      · rcases z with z | z
        · exact hb.elim
        · exact PresentableFamily.subcategory.{w, u}.comp_mem ha hb

/-- An object on the left. -/
abbrev onLeft (a : A) : (subcategory L o).Obj :=
  .inl a

/-- An object on the right. -/
abbrev onRight (y : O) : (subcategory L o).Obj :=
  .inr y

/-- No map goes from right to left. -/
theorem isEmpty_hom (x : O) (y : A) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((hom L o (.inr x) (.inl y) : SSet.{u}).obj d) :=
  ⟨fun s => s.2⟩

instance kanComplex_sHom (x y : (subcategory L o).Obj) : KanComplex (sHom x y) := by
  rcases x with x | x
  · change KanComplex ((⊤ : (sHom (L x) (familyOf L o y)).Subcomplex) : SSet.{u})
    exact CoherentNerve.AdjoinBottom.kanComplex_of_isIso (Subcomplex.topIso _).hom
  · rcases y with y | y
    · refine KanComplex.iff.2 fun n i f _ => ?_
      obtain ⟨j, hj⟩ := exists_ne i
      exact ((isEmpty_hom L o x y _).false (SSet.yonedaEquiv (f j hj))).elim
    · exact PresentableFamily.kanComplex_sHom (o x) (o y)

/-- The side of an object. -/
def sideOf : A ⊕ O → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- Members go from a side to a later one. -/
theorem sideOf_le {x y : A ⊕ O} {d : SimplexCategoryᵒᵖ} (s : (hom L o x y : SSet.{u}).obj d) :
    sideOf x ≤ sideOf y := by
  rcases x with x | x
  · exact Fin.zero_le _
  · rcases y with y | y
    · exact ((isEmpty_hom L o x y _).false s).elim
    · exact le_rfl

/-- The functor to pointed finite sets and sides. -/
def base : (subcategory L o).Obj ⥤ FinPtd.{max x u} × Fin 2 where
  obj x := (FinPtd.of (familyOf L o x).card, sideOf x)
  map f := (CatFamily.index f.1, homOfLE (sideOf_le L o (d := op ⦋0⦌) ⟨_, f.2⟩))
  map_id _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext rfl (Subsingleton.elim _ _)

theorem isConstantOnEdges_base : CoherentNerve.IsConstantOnEdges (base L o) := fun x y e =>
  Prod.ext (CatFamily.isConstantOnEdges_indexFunctor (X := familyOf L o x) (Y := familyOf L o y)
    e.1) (Subsingleton.elim _ _)

variable {L o} {a : A} {y : O}

/-- The underlying simplex of the constant simplex at a morphism. -/
theorem constSimplex_val {x y : (subcategory L o).Obj} (f : x ⟶ y) (d : SimplexCategoryᵒᵖ) :
    (show ((subcategory L o).hom x y : SSet.{u}).obj d from CoherentNerve.constSimplex f d).1 =
      CoherentNerve.constSimplex f.1 d :=
  congrArg ((sHom (familyOf L o x) (familyOf L o y)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
    (congrArg Subtype.val ((SSet.unitHomEquiv ((subcategory L o).hom x y : SSet.{u})
      ).apply_symm_apply ⟨homEquiv' (familyOf L o x) (familyOf L o y) f.1, f.2⟩))

/-- **A free morphism from left to right is homotopy coCartesian.** -/
theorem isHomotopyCoCartesian_of_isFreeHom {e : onLeft L o a ⟶ onRight L o y}
    (he : PresentableFamily.IsFreeHom.{w} (Y := o y) e.1) :
    CoherentNerve.IsHomotopyCoCartesian (base L o) e := by
  rintro (z | z) β K S a' b₀ bS ha hb₀ hbS h0 h1
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom β.2) (by decide)
  let T : (sHom (L a) (familyOf L o (.inr z))).Subcomplex := ⊤
  have hval (d : SimplexCategoryᵒᵖ)
      (s : (PresentableFamily.subcategory.{w, u}.hom (o y) (o z) : SSet.{u}).obj d) :
      (show (T : SSet.{u}).obj d from CoherentNerve.sComp (C := (subcategory L o).Obj)
        (X := .inl a) (Y := .inr y) (Z := .inr z) (CoherentNerve.constSimplex e d) s).1 =
      CoherentNerve.sComp (CoherentNerve.constSimplex e.1 d) s.1 :=
    congrArg (CoherentNerve.sComp · s.1) (constSimplex_val e d)
  obtain ⟨y', b, hy, hya, hb₀', hbS', hb₁⟩ := he.exists_extension (o z) β.1 S a' (b₀ ≫ T.ι)
    (bS ≫ T.ι) (fun d s => congrArg Prod.fst (ha d s 0)) (fun d k => congrArg Prod.fst (hb₀ d k 0))
    (fun d s => congrArg Prod.fst (hbS d s 0)) (congrArg (· ≫ T.ι) h0)
    fun d s => (congrArg Subtype.val (h1 d s)).trans (hval d _)
  refine ⟨y', b ≫ (Subcomplex.topIso _).inv, fun d k i => ?_, hya, ?_, ?_, fun d k => ?_⟩
  · exact Prod.ext (hy d k) (Subsingleton.elim _ _)
  · ext d k
    exact Subtype.ext (congrArg (fun m => m.app d k) hb₀')
  · ext d k
    exact Subtype.ext (congrArg (fun m => m.app d k) hbS')
  · exact Subtype.ext ((hb₁ d k).trans (hval d (y'.app d k)).symm)

/-- A morphism on the left that is strictly coCartesian for families is so among all families. -/
theorem isStrictlyCoCartesian_of_left {a b : A} {e : onLeft L o a ⟶ onLeft L o b}
    (he : CoherentNerve.IsStrictlyCoCartesian CatFamily.indexFunctor (X := L a) (Y := L b) e.1) :
    CoherentNerve.IsStrictlyCoCartesian (base L o) e := by
  intro Z β d x hx
  have hmem (y : (sHom (L b) (familyOf L o Z)).obj d) : y ∈ (hom L o (.inl b) Z).obj d := by
    rcases Z with Z | Z <;> trivial
  have hval (y : (hom L o (.inl b) Z : SSet.{u}).obj d) :
      (show (hom L o (.inl a) Z : SSet.{u}).obj d from CoherentNerve.sComp
        (C := (subcategory L o).Obj) (X := .inl a) (Y := .inl b) (Z := Z)
          (CoherentNerve.constSimplex e d) y).1 =
        CoherentNerve.sComp (CoherentNerve.constSimplex e.1 d) y.1 :=
    congrArg (CoherentNerve.sComp · y.1) (constSimplex_val e d)
  obtain ⟨y, ⟨hy, hy'⟩, hu⟩ := he (familyOf L o Z) β.1 d x.1 fun i => congrArg Prod.fst (hx i)
  refine ⟨⟨y, hmem y⟩, ⟨fun i => Prod.ext (hy i) (Subsingleton.elim _ _), ?_⟩, fun y' h => ?_⟩
  · exact Subtype.ext ((hval _).trans hy')
  · exact Subtype.ext (hu y'.1 ⟨fun i => congrArg Prod.fst (h.1 i),
      (hval y').symm.trans (congrArg Subtype.val h.2)⟩)

end InfinityCat.FreeFamily
