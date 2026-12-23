import Canon.Lemmas.InfinityCat.CoherentVertices
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Simplices of a coherent nerve with a constant face

The value of a simplicial functor from a simplicial thickening on a chain of paths is recorded
together with its source and target.  If the functor is constant below an element `t`, then its
value on a chain depends only on the part of the chain above an element below `t` that lies in all
its sets.

## Main results

* `value_congr`: the value on a chain depends only on its sets.
* `value_eq_of_agree`: chains that agree above a common element have the same value.
* `isConstantBelow_last`: a simplex with a constant face opposite to the last vertex is constant
  below the last vertex.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve
open AugmentedSimplexCategory (inl' inr' tensorObjOf)

namespace Published3.Links.ConstantBase

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]
  {d : SimplexCategoryᵒᵖ}

/-- The value of a simplicial functor on a chain of paths, with its source and target. -/
def value (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {a b : J}
    (s : (Chains a b).obj d) : Σ X Y : C, (sHom X Y).obj d :=
  ⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d s⟩

variable {F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

/-- The value on a chain depends only on its sets. -/
theorem value_congr {a b a' b' : J} {s : (Chains a b).obj d} {t : (Chains a' b').obj d}
    (h : ∀ l, (s.obj l).I = (t.obj l).I) : value F s = value F t := by
  obtain rfl : a = a' := le_antisymm ((s.obj 0).left_le _ (h 0 ▸ (t.obj 0).left))
    ((t.obj 0).left_le _ (h 0 ▸ (s.obj 0).left))
  obtain rfl : b = b' := le_antisymm ((t.obj 0).le_right _ (h 0 ▸ (s.obj 0).right))
    ((s.obj 0).le_right _ (h 0 ▸ (t.obj 0).right))
  rw [Chains.ext h]

/-- Simplices of one mapping space that are equal with their source and target are equal. -/
theorem eq_of_mk_eq {X Y : C} {f g : (sHom X Y).obj d}
    (h : (⟨X, Y, f⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X, Y, g⟩) : f = g := by
  cases h
  rfl

/-- An identity on the left does not change a composite. -/
theorem mk_sComp {X A B E : C} {f : (sHom A B).obj d} (g : (sHom B E).obj d)
    (h : (⟨A, B, f⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X, X, sId X d⟩) :
    (⟨A, E, sComp f g⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨B, E, g⟩ := by
  cases h
  rw [sId_comp]

/-- The functor `F` is constant at `X` below `t`. -/
def IsConstantBelow (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (t : J) (X : C) :
    Prop :=
  ∀ ⦃a b : J⦄ ⦃d : SimplexCategoryᵒᵖ⦄ (s : (Chains a b).obj d), b < t →
    value F s = ⟨X, X, sId X d⟩

/-- Chains that agree above a common element have the same value. -/
theorem value_eq_of_agree {t : J} {X : C} (hF : IsConstantBelow F t X) {a b a' b' : J}
    {s : (Chains a b).obj d} {s' : (Chains a' b').obj d} {i : J} (hi : i < t)
    (hs : ∀ l, i ∈ (s.obj l).I) (hs' : ∀ l, i ∈ (s'.obj l).I)
    (h : ∀ l, ∀ j, i < j → (j ∈ (s.obj l).I ↔ j ∈ (s'.obj l).I)) : value F s = value F s' := by
  have key : ∀ {a b : J} (s : (Chains a b).obj d) (hs : ∀ l, i ∈ (s.obj l).I),
      value F s = value F (Chains.cutRight i ((s.obj 0).le_right i (hs 0)) s) := fun s hs => by
    conv_lhs => rw [← Chains.comp_cutLeft_cutRight ((s.obj 0).left_le i (hs 0))
      ((s.obj 0).le_right i (hs 0)) s hs]
    refine Eq.trans ?_ (mk_sComp _ (hF (Chains.cutLeft i ((s.obj 0).left_le i (hs 0)) s) hi))
    unfold value
    rw [map_app_comp]
  rw [key s hs, key s' hs']
  refine value_congr fun l => ?_
  rw [Chains.cutRight_obj, Chains.cutRight_obj]
  congr 1
  ext j
  refine and_congr_left fun hj => ?_
  rcases hj.eq_or_lt with rfl | hj
  · exact iff_of_true (hs l) (hs' l)
  · exact h l j hj

/-- The value of a simplex with one vertex. -/
theorem value_point (x : (SimplicialNerve C) _⦋0⦌) {a b : ULift.{v} (Fin 1)}
    (s : (Chains a b).obj d) :
    value x s = ⟨x.obj ⟨⟨0⟩⟩, x.obj ⟨⟨0⟩⟩, sId (x.obj ⟨⟨0⟩⟩) d⟩ := by
  conv_lhs => rw [eq_vertexOf_obj x]
  exact vertexOf_sigma _ a b s

/-- A simplex whose face opposite to the last vertex is constant at `x` is constant below the last
vertex. -/
theorem isConstantBelow_last {n : SimplexCategory}
    {F : (SimplicialNerve C).obj (op (tensorObjOf n ⦋0⦌))} {x : (SimplicialNerve C) _⦋0⦌}
    (h : (SimplicialNerve C).map (inl' n ⦋0⦌).op F =
      (SimplicialNerve C).map (SimplexCategory.const n ⦋0⦌ 0).op x) :
    IsConstantBelow F ⟨Fin.last (n.len + 1)⟩ (x.obj ⟨⟨0⟩⟩) := by
  intro a b d s hb
  let f : ULift.{v} (Fin (n.len + 1)) →o ULift.{v} (Fin (n.len + 2)) :=
    (inl' n ⦋0⦌).toOrderHom.uliftMap
  let r : ULift.{v} (Fin (n.len + 2)) →o ULift.{v} (Fin (n.len + 1)) :=
    (SimplexCategory.σ (Fin.last n.len)).toOrderHom.uliftMap
  have hfr : ∀ t < (⟨Fin.last (n.len + 1)⟩ : ULift.{v} (Fin (n.len + 2))), f (r t) = t := by
    rintro ⟨t⟩ ht
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (show t < Fin.last _ from ht))
    refine ULift.ext _ _ ?_
    change (inl' n ⦋0⦌).toOrderHom ((Fin.last n.len).predAbove i.castSucc) = i.castSucc
    rw [Fin.predAbove_last_castSucc]
    exact Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval n ⦋0⦌ i))
  refine (value_congr (t := Chains.push f (Chains.push r s)) fun l => ?_).trans ?_
  · rw [Chains.push_obj, Chains.push_obj, Set.image_image,
      Set.image_congr fun t ht => hfr t (((s.obj l).le_right t ht).trans_lt hb), Set.image_id']
  · change value ((SimplicialNerve C).map (inl' n ⦋0⦌).op F) (Chains.push r s) = _
    rw [h]
    exact value_point x (Chains.push (SimplexCategory.const n ⦋0⦌ 0).toOrderHom.uliftMap
      (Chains.push r s))

/-- The first object of a simplex whose face opposite to the last vertex is constant at `x`. -/
theorem obj_zero {n : SimplexCategory} {F : (SimplicialNerve C).obj (op (tensorObjOf n ⦋0⦌))}
    {x : (SimplicialNerve C) _⦋0⦌} (h : (SimplicialNerve C).map (inl' n ⦋0⦌).op F =
      (SimplicialNerve C).map (SimplexCategory.const n ⦋0⦌ 0).op x) :
    F.obj ⟨⟨0⟩⟩ = x.obj ⟨⟨0⟩⟩ :=
  congrArg Sigma.fst (isConstantBelow_last h
    (Chains.id (⟨0⟩ : ULift.{v} (Fin (n.len + 2))) (op ⦋0⦌)) Fin.last_pos)

/-- The last object of a simplex with last vertex `y`. -/
theorem obj_last {n : SimplexCategory} {F : (SimplicialNerve C).obj (op (tensorObjOf n ⦋0⦌))}
    {y : (SimplicialNerve C) _⦋0⦌} (h : (SimplicialNerve C).map (inr' n ⦋0⦌).op F = y) :
    F.obj ⟨⟨Fin.last (n.len + 1)⟩⟩ = y.obj ⟨⟨0⟩⟩ := by
  subst h
  refine congrArg (fun i => F.obj ⟨⟨i⟩⟩) (Fin.ext ?_)
  exact (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval n ⦋0⦌ 0)).symm

/-- A simplex of a mapping space between equal objects. -/
theorem mk_eqToHom {A B X Y : C} (hA : A = X) (hB : B = Y) (f : (sHom A B).obj d) :
    (⟨X, Y, (eqToHom (congrArg₂ sHom hA hB)).app d f⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨A, B, f⟩ := by
  subst hA hB
  rfl

end Published3.Links.ConstantBase
