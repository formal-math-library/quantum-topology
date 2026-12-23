/-
Maps into the category of families over products with simplices.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Maps into the category of families over products with simplices

A map from the lift of a small simplicial set `K` into the families over `S ⊗ Δ[-]` is the same
thing as a family over `S ⊗ K`, naturally in `K`: its value at a simplex `k` is the restriction
along `S ◁ k`.  So a map out of the boundary of a simplex is a family over `S ⊗ ∂Δ[n]`, which is
the form in which boundary problems for maps to the category of families are solved.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.ext_simplex`: families are determined on simplices.
* `InfinityCat.LeftStraighten.Family.familyCategoryMapEquiv`: the correspondence, with
  `familyCategoryMapEquiv_symm_apply` and the naturality `familyCategoryMapEquiv_map`.
* `InfinityCat.LeftStraighten.Family.uliftBoundaryIso`: the boundary in the next universe.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten.Family

/-- Families with the same restrictions to all simplices are equal. -/
theorem ext_simplex {B : SSet.{u}} {e e' : Family B}
    (h : ∀ {d : SimplexCategoryᵒᵖ} (b : B.obj d),
      e.pull (SSet.yonedaEquiv.symm b) = e'.pull (SSet.yonedaEquiv.symm b)) : e = e' := by
  have hcl : classify (P := fun _ _ => True) (fun _ _ _ => trivial) e (fun _ => trivial) =
      classify (fun _ _ _ => trivial) e' (fun _ => trivial) :=
    NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext (h b.down)
  exact (classified_classify e _).symm.trans
    ((congrArg classified hcl).trans (classified_classify e' _))

/-- A simplex of a product as a pair of maps. -/
theorem yonedaEquiv_symm_prod {A B : SSet.{u}} {d : SimplexCategoryᵒᵖ} (a : A.obj d)
    (b : B.obj d) :
    SSet.yonedaEquiv.symm ((a, b) : (A ⊗ B).obj d) =
      lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) :=
  SSet.yonedaEquiv.injective <| by
    refine (SSet.yonedaEquiv.apply_symm_apply _).trans ?_
    exact Prod.ext (SSet.yonedaEquiv.apply_symm_apply a).symm (SSet.yonedaEquiv.apply_symm_apply b).symm

variable {P : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}
  {hP : ∀ {m n : SimplexCategory} (f : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
    P n e → P m (e.pull (SSet.stdSimplex.map f))}
  {S K L : SSet.{u}}

/-- The value at a simplex of a map into the category of families. -/
def familyAt (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ familyCategory P S)
    {d : SimplexCategoryᵒᵖ} (k : K.obj d) : Family (S ⊗ SSet.stdSimplex.{u}.obj d.unop) :=
  (F.app d (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).1

/-- The values of a map into the category of families are compatible with the operators. -/
theorem familyAt_map (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ familyCategory P S)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (k : K.obj d) :
    familyAt F (K.map θ k) = (familyAt F k).pull (S ◁ SSet.stdSimplex.map θ.unop) := by
  let k' : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d := ⟨k⟩
  exact congrArg Subtype.val (NatTrans.naturality_apply F θ k')

variable (hP) in
/-- The map into the universe of a map into the category of families. -/
def familyUncurry (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ familyCategory P S) :
    SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ K) ⟶ universeOf P hP where
  app d := ↾fun z => ⟨(familyAt F z.down.2).pull (lift (SSet.yonedaEquiv.symm z.down.1) (𝟙 _)), by
    have h := (F.app d (⟨z.down.2⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).2
      ((z.down.1, stdSimplex.objEquiv.symm (𝟙 d.unop)) :
        (S ⊗ SSet.stdSimplex.{u}.obj d.unop).obj d)
    rw [yonedaEquiv_symm_prod, SSet.yonedaEquiv_symm_stdSimplex_id] at h
    exact h⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| by
    change (familyAt F (K.map θ z.down.2)).pull (lift (SSet.yonedaEquiv.symm (S.map θ z.down.1)) (𝟙 _)) =
      ((familyAt F z.down.2).pull (lift (SSet.yonedaEquiv.symm z.down.1) (𝟙 _))).pull
        (SSet.stdSimplex.map θ.unop)
    rw [familyAt_map, pull_pull, pull_pull]
    refine congrArg (familyAt F z.down.2).pull ?_
    rw [lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp]
    exact congrArg (lift · _) (SSet.yonedaEquiv_symm_naturality_left θ.unop z.down.1).symm

variable (hP) in
/-- Maps from a small simplicial set into the category of families over `S` are the families
over `S ⊗ K`. -/
def familyCategoryMapEquiv :
    (SSet.uliftFunctor.{u + 1, u}.obj K ⟶ familyCategory P S) ≃
      {e : Family (S ⊗ K) // OnSimplices P e} where
  toFun F := universeEquiv (familyUncurry hP F)
  invFun e :=
    { app := fun d => ↾fun k => ⟨e.1.pull (S ◁ SSet.yonedaEquiv.symm k.down), OnSimplices.pull e.2 _⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun k => Subtype.ext <| by
        change e.1.pull (S ◁ SSet.yonedaEquiv.symm (K.map θ k.down)) =
          (e.1.pull (S ◁ SSet.yonedaEquiv.symm k.down)).pull (S ◁ SSet.stdSimplex.map θ.unop)
        rw [pull_pull, ← MonoidalCategory.whiskerLeft_comp]
        exact congrArg (fun g => e.1.pull (S ◁ g))
          (SSet.yonedaEquiv_symm_naturality_left θ.unop k.down).symm }
  left_inv F := NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun k =>
    Subtype.ext <| ext_simplex fun {m} z => by
      obtain ⟨t, a⟩ := z
      change ((classified (familyUncurry hP F)).pull (S ◁ SSet.yonedaEquiv.symm k.down)).pull
        (SSet.yonedaEquiv.symm (t, a)) = (familyAt F k.down).pull (SSet.yonedaEquiv.symm (t, a))
      rw [pull_pull]
      refine (congrArg (classified (familyUncurry hP F)).pull
        (SSet.yonedaEquiv_symm_comp _ _)).trans ((classified_pull _ _).trans ?_)
      change (familyAt F (K.map (stdSimplex.objEquiv a).op k.down)).pull
        (lift (SSet.yonedaEquiv.symm t) (𝟙 _)) = _
      rw [familyAt_map, pull_pull, yonedaEquiv_symm_prod, lift_whiskerLeft, Category.id_comp]
      refine congrArg (fun g => (familyAt F k.down).pull (lift (SSet.yonedaEquiv.symm t) g)) ?_
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_map _).trans
        ((stdSimplex.objEquiv.symm_apply_apply a).trans (SSet.yonedaEquiv.apply_symm_apply a).symm))
  right_inv e := Subtype.ext <| ext_simplex fun {d} z => by
    obtain ⟨s, k⟩ := z
    refine (classified_pull _ _).trans ?_
    change (e.1.pull (S ◁ SSet.yonedaEquiv.symm k)).pull (lift (SSet.yonedaEquiv.symm s) (𝟙 _)) = _
    rw [pull_pull, lift_whiskerLeft, Category.id_comp, yonedaEquiv_symm_prod]

/-- The map of a family over `S ⊗ K` takes a simplex to the restriction of the family. -/
theorem familyCategoryMapEquiv_symm_apply (e : {e : Family (S ⊗ K) // OnSimplices P e})
    {d : SimplexCategoryᵒᵖ} (k : K.obj d) :
    familyAt ((familyCategoryMapEquiv hP).symm e) k = e.1.pull (S ◁ SSet.yonedaEquiv.symm k) :=
  rfl

/-- The family of a composite with a map of small simplicial sets is the restriction. -/
theorem familyCategoryMapEquiv_map (g : L ⟶ K)
    (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ familyCategory P S) :
    (familyCategoryMapEquiv hP (SSet.uliftFunctor.{u + 1, u}.map g ≫ F)).1 =
      (familyCategoryMapEquiv hP F).1.pull (S ◁ g) := by
  have h : familyUncurry hP (SSet.uliftFunctor.{u + 1, u}.map g ≫ F) =
      SSet.uliftFunctor.{u + 1, u}.map (S ◁ g) ≫ familyUncurry hP F :=
    NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => rfl
  change (universeEquiv (familyUncurry hP _)).1 = _
  rw [h, universeEquiv_map]
  rfl

/-- The boundary of a simplex, lifted to the next universe, is the boundary there. -/
def uliftBoundaryIso (n : ℕ) :
    SSet.uliftFunctor.{u + 1, u}.obj ((∂Δ[n] : SSet.{u})) ≅ (∂Δ[n] : SSet.{u + 1}) where
  hom := { app := fun m => ↾fun z =>
             ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.1), z.down.2⟩
           naturality := fun _ _ _ => rfl }
  inv := { app := fun m => ↾fun z =>
             ⟨⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1), z.2⟩⟩
           naturality := fun _ _ _ => rfl }

/-- The standard simplex, lifted to the next universe, is the standard simplex there. -/
def uliftStdSimplexIso (n : SimplexCategory) :
    SSet.uliftFunctor.{u + 1, u}.obj (SSet.stdSimplex.{u}.obj n) ≅
      SSet.stdSimplex.{u + 1}.obj n where
  hom := { app := fun m => ↾fun z => stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down)
           naturality := fun _ _ _ => rfl }
  inv := { app := fun m => ↾fun z => ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z)⟩
           naturality := fun _ _ _ => rfl }

/-- The identifications of boundaries and simplices commute with the inclusions. -/
theorem uliftBoundaryIso_hom_ι (n : ℕ) :
    (uliftBoundaryIso.{u} n).hom ≫ (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι =
      SSet.uliftFunctor.{u + 1, u}.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
        (uliftStdSimplexIso ⦋n⦌).hom :=
  rfl

/-- A map out of a lifted simplex is the family at the tautological simplex. -/
theorem familyCategoryMapEquiv_stdSimplex (n : SimplexCategory)
    (F : SSet.uliftFunctor.{u + 1, u}.obj (SSet.stdSimplex.{u}.obj n) ⟶ familyCategory P S) :
    (familyCategoryMapEquiv hP F).1 =
      (SSet.yonedaEquiv ((uliftStdSimplexIso n).inv ≫ F)).1 := by
  conv_rhs => rw [← (familyCategoryMapEquiv hP).symm_apply_apply F]
  change _ = (familyCategoryMapEquiv hP F).1.pull
    (S ◁ SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 n)))
  rw [SSet.yonedaEquiv_symm_stdSimplex_id, MonoidalCategory.whiskerLeft_id, pull_id]

end InfinityCat.LeftStraighten.Family
