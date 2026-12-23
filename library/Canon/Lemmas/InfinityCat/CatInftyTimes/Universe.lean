import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.CoherentUniverse
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Families of infinity-categories in a larger universe

The infinity-categories of a universe, with their products, are a full part of those of a larger
one.

## Main definitions

* `InfinityCat.CatFamily.ulift`: the functor on simplicial categories.
* `InfinityCat.CatInftyTimes.uliftIso`: the identification with a full part.
* `InfinityCat.CatInftyTimes.raise`: the map of the Cartesian operads.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite

noncomputable section

namespace SSet.Ulift

open InfinityCat

/-- An edge that becomes invertible in a larger universe is invertible. -/
theorem isInvertibleEdge_edgeUp_iff {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y} :
    IsInvertibleEdge (edgeUp.{v} f) ↔ IsInvertibleEdge f := by
  refine ⟨?_, isInvertibleEdge_edgeUp⟩
  rintro ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩
  exact ⟨Edge.mk g.edge.down (congrArg ULift.down g.src_eq :) (congrArg ULift.down g.tgt_eq :),
    Edge.mk l.edge.down (congrArg ULift.down l.src_eq :) (congrArg ULift.down l.tgt_eq :),
    ⟨Edge.CompStruct.mk σ.simplex.down (congrArg ULift.down σ.d₂ :)
      (congrArg ULift.down σ.d₀ :) (congrArg ULift.down σ.d₁ :)⟩,
    ⟨Edge.CompStruct.mk τ.simplex.down (congrArg ULift.down τ.d₂ :)
      (congrArg ULift.down τ.d₀ :) (congrArg ULift.down τ.d₁ :)⟩⟩

/-- The core of a simplicial set isomorphic to a lift. -/
theorem mem_core_iff_of_iso {X : SSet.{u}} {Y : SSet.{max u v}} (e : uliftFunctor.{v}.obj X ≅ Y)
    {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    e.hom.app d ⟨x⟩ ∈ (core Y).obj d ↔ x ∈ (core X).obj d := by
  refine forall_congr' fun r => Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (isInvertibleEdge_edgeUp_iff.{v})
  · refine isInvertibleEdge_of_edge_eq ?_ (h.map e.inv)
    exact ((NatTrans.naturality_apply e.inv r.op (e.hom.app d ⟨x⟩)).trans (congrArg
      ((uliftFunctor.{v}.obj X).map r.op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) ⟨x⟩)))
  · exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply e.hom r.op ⟨x⟩) (h.map e.hom)

end SSet.Ulift

namespace InfinityCat

variable {ι : Type} (X : ι → SSet.{u}) (B : SSet.{u})

/-- Functors out of a product in a larger universe. -/
def uliftMapsIso : SSet.uliftFunctor.{v}.obj (sHom (piSSet X) B) ≅
    sHom (piSSet fun i => SSet.uliftFunctor.{v}.obj (X i)) (SSet.uliftFunctor.{v}.obj B) :=
  NatIso.ofComponents fun d => Equiv.toIso
    { toFun := fun s =>
        { app := fun c f => ↾fun x => ⟨CatFamily.evalSimplex s.down c f fun i => (x i).down⟩
          naturality := fun g f => by
            refine ConcreteCategory.hom_ext _ _ fun x => ?_
            exact congrArg ULift.up (ConcreteCategory.congr_hom
              (Functor.HomObj.naturality s.down g f) fun i => (x i).down) }
      invFun := fun t => ⟨
        { app := fun c f => ↾fun x => (CatFamily.evalSimplex t c f fun i => ⟨x i⟩).down
          naturality := fun g f => by
            refine ConcreteCategory.hom_ext _ _ fun x => ?_
            exact congrArg ULift.down (ConcreteCategory.congr_hom
              (Functor.HomObj.naturality t g f) fun i => ⟨x i⟩) }⟩
      left_inv := fun s => rfl
      right_inv := fun t => rfl }

namespace CatFamily

/-- The family of the lifts of the members to a larger universe. -/
def uliftObj (X : CatFamily.{u}) : CatFamily.{max u v} :=
  ⟨X.card, fun i => (⟨SSet.uliftFunctor.{v}.obj (X.member i), inferInstance⟩ : SSet.QCat.{max u v})⟩

/-- Lifts of families have the same simplices of maps. -/
def uliftEquiv (X Y : CatFamily.{u}) (d : SimplexCategoryᵒᵖ) :
    (mapObj X Y).obj d ≃ (mapObj (uliftObj.{v} X) (uliftObj.{v} Y)).obj d where
  toFun s := ⟨s.1, fun j => ⟨(uliftMapsIso.{v} _ _).hom.app d ⟨(s.2 j).1⟩,
    (SSet.Ulift.mem_core_iff_of_iso (uliftMapsIso.{v} _ _) _).2 (s.2 j).2⟩⟩
  invFun t := ⟨t.1, fun j => ⟨((uliftMapsIso.{v} (fun i : {i : Fin X.card // t.1 i = some j} =>
      X.member i.1) (Y.member j)).inv.app d (t.2 j).1).down,
    (SSet.Ulift.mem_core_iff_of_iso (uliftMapsIso.{v} _ _) _).1 (t.2 j).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Families of infinity-categories in a larger universe. -/
def ulift : CoherentNerve.FunctorAcross CatFamily.{u} CatFamily.{max u v} where
  obj := uliftObj.{v}
  map {X Y d} s := uliftEquiv.{v} X Y d s
  map_map _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

/-- The lift is bijective on the mapping objects. -/
theorem bijective_ulift_map (X Y : CatFamily.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun s : (sHom X Y).obj d => ulift.{v}.map s :=
  (uliftEquiv.{v} X Y d).bijective

end CatFamily

/-- The infinity-categories of a universe are a full part of those of the next. -/
def CatInftyTimes.uliftIso : CatInftyTimes.{u} ≅
    SimplicialNerve (CoherentNerve.FunctorAcross.full CatFamily.uliftObj.{u + 1, u}).Obj :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun S => CatFamily.ulift.{u + 1}.toFull.onSimplex S
      invFun := fun S => (CatFamily.ulift.{u + 1}.ofFull CatFamily.bijective_ulift_map).onSimplex S
      left_inv := CatFamily.ulift.{u + 1}.ofFull_toFull CatFamily.bijective_ulift_map
      right_inv := CatFamily.ulift.{u + 1}.toFull_ofFull CatFamily.bijective_ulift_map })
    fun f => by
      ext S
      exact CatFamily.ulift.{u + 1}.toFull.onSimplex_map f.unop S

/-- The infinity-categories of a universe among those of the next. -/
def CatInftyTimes.raise :
    SSet.uliftFunctor.{u + 2}.obj CatInftyTimes.{u} ⟶ CatInftyTimes.{u + 1} where
  app _ := ↾fun S => CatFamily.ulift.{u + 1}.onSimplex S.down
  naturality _ _ f := by
    ext S
    exact CatFamily.ulift.{u + 1}.onSimplex_map f.unop S.down

end InfinityCat

end
