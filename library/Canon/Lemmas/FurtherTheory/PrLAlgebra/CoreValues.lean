import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.CoreKanComplex

/-!
# Functors restricted to cores

Functors and invertible transformations take simplices with invertible edges to such simplices,
so they restrict to cores; between Kan complexes every transformation is invertible.

## Main results

* `FurtherTheory.evalSimplex_mem_core`: values on the core lie in the core.
* `FurtherTheory.mem_core_of_kanComplex`: all simplices of functors to a Kan complex are in the core.
* `FurtherTheory.isEmpty_kanComplex_iso_nerve_prop`: the nerve of the truth values is not Kan.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet InfinityCat

namespace FurtherTheory

/-- A simplex of invertible transformations takes a simplex with invertible edges to one. -/
theorem evalSimplex_mem_core {A B : SSet.{u}} {c d : SimplexCategoryᵒᵖ} {s : (sHom A B).obj d}
    (hs : s ∈ (core (sHom A B)).obj d) (f : d ⟶ c) {x : A.obj c} (hx : x ∈ (core A).obj c) :
    CatFamily.evalSimplex s c f x ∈ (core B).obj c := fun e => by
  let ev : (sHom A B ⊗ A : SSet.{u}) ⟶ B :=
    { app := fun d => ↾fun p => CatFamily.evalSimplex p.1 d (𝟙 d) p.2
      naturality := fun d d' g => by
        ext ⟨t, x⟩
        exact (congrArg (fun k => CatFamily.evalSimplex t d' k (A.map g x))
          ((Category.comp_id g).trans (Category.id_comp g).symm)).trans
          (ConcreteCategory.congr_hom (Functor.HomObj.naturality t g (𝟙 d)) x) }
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (sHom A B ⊗ A : SSet.{u})) ((sHom A B).map (f ≫ e.op) s, A.map e.op x))
    (isInvertibleEdge_of_edge_eq rfl (hs (e ≫ f.unop)))
    (isInvertibleEdge_of_edge_eq rfl (hx e))).map ev)
  exact ConcreteCategory.congr_hom (Functor.HomObj.naturality s e.op f) x

/-- Every transformation of functors to a Kan complex is invertible. -/
theorem mem_core_of_kanComplex {K L : SSet.{u}} [KanComplex L] {d : SimplexCategoryᵒᵖ}
    (s : (sHom K L).obj d) : s ∈ (core (sHom K L)).obj d := fun _ =>
  CoreKan.isInvertibleEdge_of_invStruct (nonempty_invStruct_of_kanComplex
    (X := (ihom K).obj L) (Edge.mk' _)).some

/-- The nerve of the truth values is not isomorphic to a Kan complex: the edge from falsity to
truth has no inverse. -/
theorem isEmpty_kanComplex_iso_nerve_prop (K : SSet.{0}) [KanComplex K] :
    IsEmpty (K ≅ nerve Prop) := ⟨fun e => by
  let s : (nerve Prop) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (X := Prop) (x := False) (y := True)
    False.elim)
  obtain ⟨I⟩ := nonempty_invStruct_of_kanComplex (Edge.mk' (e.inv.app _ s))
  have hs : e.hom.app _ (e.inv.app _ s) = s :=
    ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋1⦌)) s
  have hδ := fun i : Fin 2 => (NatTrans.naturality_apply e.hom (SimplexCategory.δ i).op
    (e.inv.app _ s)).trans (congrArg ((nerve Prop).δ i) hs)
  exact ((congrArg nerveEquiv (hδ 0)).symm.trans_le ((leOfHom (nerve.homEquiv
    (I.inv.map e.hom))).trans_eq (congrArg nerveEquiv (hδ 1)))) trivial⟩

end FurtherTheory
