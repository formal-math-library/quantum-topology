/-
Maps of relative nerves with a parameter.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Maps of relative nerves with a parameter

Maps `D × F i ⟶ G i` natural in `i` give a map of relative nerves `D × N_F(I) ⟶ N_G(I)` over
`N(I)`, which at a vertex `d` of `D` is the map given by the values at `d`.

## Main definitions

* `InfinityCat.Monadicity.nerveMapTensor α`, `InfinityCat.Monadicity.natAt α d`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {D : SSet.{u}}

/-- The map at an object of maps `D × F i ⟶ G i`. -/
abbrev tensorApp (α : F ⋙ tensorLeft D ⟶ G) (i : I) : D ⊗ F.obj i ⟶ G.obj i :=
  α.app i

/-- The maps at the objects commute with the morphisms. -/
theorem tensorApp_naturality (α : F ⋙ tensorLeft D ⟶ G) {i j : I} (f : i ⟶ j)
    {k : SimplexCategoryᵒᵖ} (d : D.obj k) (x : (F.obj i).obj k) :
    (G.map f).app k ((tensorApp α i).app k (d, x)) =
      (tensorApp α j).app k (d, (F.map f).app k x) := by
  let z : ((F ⋙ tensorLeft D).obj i).obj k := ((d, x) : (D ⊗ F.obj i).obj k)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) k) z).symm

/-- A simplex of the relative nerve with a simplex of `D`, moved by maps `D × F i ⟶ G i`. -/
def mapSimplexTensor (α : F ⋙ tensorLeft D ⟶ G) {n : SimplexCategory} (d : D.obj (op n))
    (s : RelativeNerveSimplex F n) : RelativeNerveSimplex G n where
  chain := s.chain
  family k θ := (tensorApp α (s.chain.obj (θ.toOrderHom (Fin.last k.len)))).app (op k) (D.map θ.op d, s.family k θ)
  compat k l ψ θ := by
    let z : (D ⊗ F.obj (s.chain.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k) :=
      (D.map θ.op d, s.family k θ)
    refine (tensorApp_naturality α _ _ _).trans (Eq.trans ?_
      (NatTrans.naturality_apply (tensorApp α (s.chain.obj (θ.toOrderHom (Fin.last k.len)))) ψ.op z))
    exact congrArg ((tensorApp α _).app (op l))
      (Prod.ext (D.map_comp_apply θ.op ψ.op d) (s.compat k l ψ θ))

/-- The map of relative nerves given by maps `D × F i ⟶ G i` natural in `i`. -/
def nerveMapTensor (α : F ⋙ tensorLeft D ⟶ G) : D ⊗ relativeNerve F ⟶ relativeNerve G where
  app n := ↾fun z => mapSimplexTensor α z.1 (show RelativeNerveSimplex F n.unop from z.2)
  naturality X Y f := ConcreteCategory.hom_ext _ _ fun z => by
    refine simplex_ext (s := mapSimplexTensor α (D.map f z.1)
        (show RelativeNerveSimplex F Y.unop from (relativeNerve F).map f z.2))
      (t := show RelativeNerveSimplex G Y.unop from (relativeNerve G).map f
        (mapSimplexTensor α z.1 (show RelativeNerveSimplex F X.unop from z.2))) rfl fun k θ => ?_
    refine (map_eqToHom_heq G rfl _).eq.trans ?_
    exact congrArg (fun d => (tensorApp α _).app (op k) (d, _))
      (D.map_comp_apply f θ.op z.1).symm

/-- The values of `D × F i ⟶ G i` at a vertex of `D`. -/
def natAt (α : F ⋙ tensorLeft D ⟶ G) (d : D _⦋0⦌) : F ⟶ G where
  app i := lift (SSet.const d) (𝟙 _) ≫ α.app i
  naturality i j f := by
    refine Eq.trans ?_ ((congrArg (lift (SSet.const d) (𝟙 _) ≫ ·) (α.naturality f)).trans
      (Category.assoc _ _ _).symm)
    rfl

/-- At a vertex of `D` the map is that of the values there. -/
theorem lift_const_nerveMapTensor (α : F ⋙ tensorLeft D ⟶ G) (d : D _⦋0⦌) :
    lift (SSet.const d) (𝟙 _) ≫ nerveMapTensor α = nerveMapNat (natAt α d) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => by
    let s : RelativeNerveSimplex F n.unop := z
    refine simplex_ext (s := mapSimplexTensor α
        ((SSet.const d : relativeNerve F ⟶ D).app n z) s)
      (t := mapSimplex (natAt α d) s) rfl fun k θ => ?_
    refine (map_eqToHom_heq G rfl _).eq.trans ?_
    exact congrArg (fun w => (tensorApp α _).app (op k) (w, _))
      ((D.map_comp_apply _ θ.op d).symm.trans
        (congrArg (fun g => D.map g d) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))

end InfinityCat.Monadicity
