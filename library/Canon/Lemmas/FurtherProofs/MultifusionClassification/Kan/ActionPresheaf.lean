import Canon.Lemmas.HigherCat.Equivariant

/-!
# Simplicial sets with an action as presheaves

A simplicial monoid `G` gives a category `ActionSimplex G` with the objects of the simplex
category: a morphism from `m` to `n` is a simplicial operator from `m` to `n` with a simplex of `G`
of dimension `m`.  Presheaves on it are the simplicial sets with an action of `G`.

## Main definitions

* `FurtherProofs.ActionSimplex G`: the category.
* `FurtherProofs.ActionSimplex.toPresheaf G`: from simplicial sets with an action to presheaves.
* `FurtherProofs.ActionSimplex.toMod G`: from presheaves to simplicial sets with an action.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace FurtherProofs

/-- The objects of the simplex category, as objects of the category of simplicial operators with
simplices of a simplicial monoid `G`. -/
structure ActionSimplex (G : SSet.{u}) where
  /-- The object of the simplex category. -/
  of : SimplexCategory

namespace ActionSimplex

variable (G : SSet.{u}) [MonObj G]

/-- Simplicial operators preserve products of simplices. -/
theorem map_mulApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a b : G.obj n) :
    G.map θ (mulApp G a b) = mulApp G (G.map θ a) (G.map θ b) :=
  congrArg (fun f => f (a, b)) ((MonObj.mul (X := G)).naturality θ).symm

instance : Category.{u} (ActionSimplex G) where
  Hom m n := G.obj (op m.of) × (m.of ⟶ n.of)
  id m := (oneApp G _, 𝟙 m.of)
  comp p q := (mulApp G p.1 (G.map p.2.op q.1), p.2 ≫ q.2)
  id_comp {m _} p :=
    Prod.ext ((oneApp_mulApp G _).trans (G.map_id_apply (op m.of) p.1)) (Category.id_comp _)
  comp_id p := Prod.ext (by simp [map_oneApp, mulApp_oneApp]) (Category.comp_id _)
  assoc p q r := Prod.ext (by simp [map_mulApp, mulApp_assoc]) (Category.assoc _ _ _)

/-- The simplicial operators, with the unit simplices. -/
def inclusion : SimplexCategory ⥤ ActionSimplex G where
  obj n := ⟨n⟩
  map {m _} θ := (oneApp G (op m), θ)
  map_comp {l m n} θ τ := Prod.ext (by
    change _ = mulApp G _ (G.map _ _)
    rw [map_oneApp, mulApp_oneApp]) rfl

variable {G} in
/-- The simplices of `G`, over the identity operators. -/
def ofSimplex {n : SimplexCategory} (g : G.obj (op n)) :
    (inclusion G).obj n ⟶ (inclusion G).obj n :=
  (g, 𝟙 n)

/-- The presheaf of a simplicial set with an action. -/
def toPresheaf : Mod SSet.{u} G ⥤ (ActionSimplex G)ᵒᵖ ⥤ Type u where
  obj X :=
    { obj := fun n => X.X.obj (op n.unop.of)
      map := fun p => ↾fun x => smulApp G X.X p.unop.1 (X.X.map p.unop.2.op x)
      map_id := fun n => by
        ext x
        exact (oneApp_smulApp G X.X _).trans (X.X.map_id_apply (op n.unop.of) x)
      map_comp := fun p q => by
        ext x
        refine (mulApp_smulApp G X.X _ _ _).trans ?_
        refine congrArg (smulApp G X.X q.unop.1) ?_
        refine Eq.trans ?_ (map_smulApp G X.X _ _ _).symm
        exact congrArg (smulApp G X.X _)
          (X.X.map_comp_apply p.unop.2.op q.unop.2.op x) }
  map {X Y} f :=
    { app := fun n => ↾fun x => f.hom.app _ x
      naturality := fun m n p => by
        ext x
        refine ((isModHom_iff_smulApp G _ _ f.hom).1 inferInstance _ _ _).trans ?_
        exact congrArg (smulApp G Y.X p.unop.1)
          (congrArg (fun h => h x) (f.hom.naturality p.unop.2.op)) }

/-- A simplex of `G` is moved past a simplicial operator by restricting it. -/
theorem inclusion_map_comp_ofSimplex {m n : SimplexCategory} (θ : m ⟶ n) (g : G.obj (op n)) :
    (inclusion G).map θ ≫ ofSimplex g = ofSimplex (G.map θ.op g) ≫ (inclusion G).map θ :=
  Prod.ext ((oneApp_mulApp G (G.map θ.op g)).trans ((mulApp_oneApp G (G.map θ.op g)).symm.trans
      (congrArg (mulApp G (G.map θ.op g)) (map_oneApp G (𝟙 (op m))).symm)))
    ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- The product of simplices as a composite. -/
theorem ofSimplex_comp_ofSimplex {n : SimplexCategory} (g h : G.obj (op n)) :
    ofSimplex g ≫ ofSimplex h = ofSimplex (mulApp G g h) :=
  Prod.ext (by
    change mulApp G g (G.map (𝟙 (op n)) h) = _
    rw [G.map_id_apply]; rfl) (Category.comp_id _)

/-- The action on the underlying simplicial set of a presheaf. -/
abbrev modObj (P : (ActionSimplex G)ᵒᵖ ⥤ Type u) : ModObj G ((inclusion G).op ⋙ P : SSet.{u}) where
  smul :=
    { app := fun n => ↾fun x => P.map (ofSimplex x.1).op x.2
      naturality := fun m n θ => by
        ext x
        change P.map (ofSimplex (G.map θ x.1)).op (P.map ((inclusion G).map θ.unop).op x.2) =
          P.map ((inclusion G).map θ.unop).op (P.map (ofSimplex x.1).op x.2)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          inclusion_map_comp_ofSimplex]
        rfl }
  one_smul := by
    ext n x
    exact (P.map_id_apply _ x.2)
  mul_smul := by
    ext n x
    change P.map (ofSimplex (mulApp G x.1.1 x.1.2)).op x.2 =
      P.map (ofSimplex x.1.1).op (P.map (ofSimplex x.1.2).op x.2)
    rw [← Functor.map_comp_apply, ← op_comp, ofSimplex_comp_ofSimplex]

/-- The simplicial set with an action of a presheaf. -/
def toMod : ((ActionSimplex G)ᵒᵖ ⥤ Type u) ⥤ Mod SSet.{u} G where
  obj P := { X := (inclusion G).op ⋙ P, mod := modObj G P }
  map {P Q} f :=
    letI := modObj G P
    letI := modObj G Q
    { hom := Functor.whiskerLeft (inclusion G).op f
      isModHom := (isModHom_iff_smulApp G _ _ _).2 fun n g x =>
        congrArg (fun h => h x) (f.naturality (ofSimplex g).op) }

/-- A simplicial set with an action is the one of its presheaf. -/
def toPresheafToModIso : toPresheaf G ⋙ toMod G ≅ 𝟭 (Mod SSet.{u} G) :=
  NatIso.ofComponents (fun X =>
    { hom :=
        { hom := { app := fun n => 𝟙 _
                   naturality := fun m n θ => by
                    ext x
                    exact (oneApp_smulApp G X.X _) }
          isModHom := (isModHom_iff_smulApp G _ _ _).2 fun n g x =>
            congrArg (smulApp G X.X g) (X.X.map_id_apply _ x) }
      inv :=
        { hom := { app := fun n => 𝟙 _
                   naturality := fun m n θ => by
                    ext x
                    exact (oneApp_smulApp G X.X _).symm }
          isModHom := (isModHom_iff_smulApp G _ _ _).2 fun n g x => by
            have h : X.X.map (𝟙 n) x = x := X.X.map_id_apply n x
            exact (congrArg (smulApp G X.X g) h).symm } })

end ActionSimplex

end FurtherProofs
