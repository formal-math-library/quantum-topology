import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.ActionPresheaf

/-!
# Free simplicial sets with an action

The free simplicial set with an action of a simplicial monoid `G` on a simplicial set `A` is the
product `G × A`.

## Main definitions

* `FurtherProofs.ActionSimplex.free G`: the free functor, to presheaves.
* `FurtherProofs.ActionSimplex.freeAdjunction G`: it is left adjoint to the forgetful functor.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace FurtherProofs

namespace ActionSimplex

variable (G : SSet.{u}) [MonObj G]

/-- The underlying simplicial set of a presheaf. -/
abbrev underlying : ((ActionSimplex G)ᵒᵖ ⥤ Type u) ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (inclusion G).op

/-- The free simplicial set with an action, as a presheaf. -/
def free : SSet.{u} ⥤ (ActionSimplex G)ᵒᵖ ⥤ Type u where
  obj A :=
    { obj := fun n => G.obj (op n.unop.of) × A.obj (op n.unop.of)
      map := fun p => ↾fun x => (mulApp G p.unop.1 (G.map p.unop.2.op x.1), A.map p.unop.2.op x.2)
      map_id := fun n => by
        ext x
        · exact (oneApp_mulApp G _).trans (G.map_id_apply (op n.unop.of) x.1)
        · exact A.map_id_apply (op n.unop.of) x.2
      map_comp := fun p q => by
        ext x
        · refine (mulApp_assoc G _ _ _).trans ?_
          refine congrArg (mulApp G q.unop.1) ?_
          refine Eq.trans ?_ (map_mulApp G _ _ _).symm
          exact congrArg (mulApp G _) (G.map_comp_apply p.unop.2.op q.unop.2.op x.1)
        · exact A.map_comp_apply p.unop.2.op q.unop.2.op x.2 }
  map {A B} f :=
    { app := fun n => ↾fun x => (x.1, f.app _ x.2)
      naturality := fun m n p => by
        ext x
        · rfl
        · exact congrArg (fun h => h x.2) (f.naturality p.unop.2.op) }

/-- A morphism before a simplex of `G` is a simplex of `G` before a simplicial operator. -/
theorem ofSimplex_comp_inclusion_map {m n : ActionSimplex G} (p : m ⟶ n)
    (g : G.obj (op n.of)) :
    ofSimplex (mulApp G p.1 (G.map p.2.op g)) ≫ (inclusion G).map p.2 = p ≫ ofSimplex g :=
  Prod.ext ((congrArg (mulApp G (mulApp G p.1 (G.map p.2.op g)))
      (map_oneApp G (𝟙 (op m.of)))).trans (mulApp_oneApp G _))
    ((Category.id_comp p.2).trans (Category.comp_id p.2).symm)

/-- Free simplicial sets with an action are left adjoint to forgetting the action. -/
def freeAdjunction : free G ⊣ underlying G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A P =>
        { toFun := fun f =>
            { app := fun n => ↾fun a => f.app (op ⟨n.unop⟩) (oneApp G n, a)
              naturality := fun m n θ => by
                ext a
                refine Eq.trans ?_ (congrArg (fun h => h (oneApp G m, a))
                  (f.naturality ((inclusion G).map θ.unop).op))
                refine congrArg (fun g => f.app (op ⟨n.unop⟩) (g, A.map θ a)) ?_
                exact ((mulApp_oneApp G _).symm.trans
                  (congrArg (mulApp G _) (map_oneApp G θ).symm)) }
          invFun := fun f =>
            { app := fun n => ↾fun x => P.map (ofSimplex x.1).op (f.app (op n.unop.of) x.2)
              naturality := fun m n p => by
                ext x
                refine (congrArg (P.map (ofSimplex _).op)
                  (congrArg (fun h => h x.2) (f.naturality p.unop.2.op))).trans ?_
                refine (P.map_comp_apply ((inclusion G).map p.unop.2).op (ofSimplex
                  (mulApp G p.unop.1 (G.map p.unop.2.op x.1))).op _).symm.trans ?_
                refine Eq.trans ?_ (P.map_comp_apply (ofSimplex x.1).op p _)
                exact congrArg (fun q => P.map (Quiver.Hom.op q) (f.app (op m.unop.of) x.2))
                  (ofSimplex_comp_inclusion_map G p.unop x.1) }
          left_inv := fun f => by
            ext n x
            refine (congrArg (fun h => h (oneApp G (op n.unop.of), x.2))
              (f.naturality (ofSimplex x.1).op)).symm.trans ?_
            refine congrArg (f.app n) (Prod.ext ?_ (by exact A.map_id_apply (op n.unop.of) x.2))
            exact (congrArg (mulApp G x.1) (map_oneApp G (𝟙 (op n.unop.of)))).trans
              (mulApp_oneApp G x.1)
          right_inv := fun f => by
            ext n a
            exact P.map_id_apply _ (f.app n a) } }

end ActionSimplex

end FurtherProofs
