import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Nerves of equivalences that are surjective on objects

A fully faithful functor that is surjective on objects has the nerve of a trivial fibration: a
simplex of the target lifts once lifts of its vertices are chosen.

## Main results

* `InfinityCat.trivialFibrations_nerveMap`.
-/

universe v w

open CategoryTheory Simplicial Opposite SimplexCategory

namespace InfinityCat

/-- The nerve of a fully faithful functor that is surjective on objects is a trivial fibration. -/
theorem trivialFibrations_nerveMap {C D : Type w} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (hF : Function.Surjective F.obj) :
    SSet.trivialFibrations (nerveMap F) := by
  classical
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hw : ∀ (n : SimplexCategoryᵒᵖ) (s : A.obj n),
      (a.app n s : ComposableArrows C n.unop.len) ⋙ F = b.app n (i.app n s) :=
    fun n s => ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) s
  let g : B _⦋0⦌ → C := fun v =>
    if h : ∃ x : A _⦋0⦌, i.app _ x = v then
      (a.app _ h.choose : ComposableArrows C 0).obj 0
    else (hF ((b.app _ v : ComposableArrows D 0).obj 0)).choose
  have hga : ∀ x : A _⦋0⦌, g (i.app _ x) = (a.app _ x : ComposableArrows C 0).obj 0 := fun x => by
    have h : ∃ x' : A _⦋0⦌, i.app _ x' = i.app _ x := ⟨x, rfl⟩
    have e : h.choose = x := ((mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance)
      h.choose_spec
    simp only [g, dif_pos h, e]
  have hgF : ∀ v, F.obj (g v) = (b.app _ v : ComposableArrows D 0).obj 0 := fun v => by
    by_cases h : ∃ x : A _⦋0⦌, i.app _ x = v
    · obtain ⟨x, rfl⟩ := h
      rw [hga]
      exact Functor.congr_obj (hw _ x) 0
    · simp only [g, dif_neg h]
      exact (hF _).choose_spec
  have hobj : ∀ (n : SimplexCategoryᵒᵖ) (σ : B.obj n) (j : Fin (n.unop.len + 1)),
      F.obj (g (B.map (const ⦋0⦌ n.unop j).op σ)) =
        (b.app n σ : ComposableArrows D n.unop.len).obj j := fun n σ j =>
    (hgF _).trans (Functor.congr_obj (NatTrans.naturality_apply b (const ⦋0⦌ n.unop j).op σ) 0)
  let L : ∀ (n : SimplexCategoryᵒᵖ), B.obj n → ComposableArrows C n.unop.len := fun n σ =>
    { obj := fun j => g (B.map (const ⦋0⦌ n.unop j).op σ)
      map := fun {j j'} f => F.preimage (eqToHom (hobj n σ j) ≫
        (b.app n σ : ComposableArrows D n.unop.len).map f ≫ eqToHom (hobj n σ j').symm)
      map_id := fun j => F.map_injective (by
        rw [F.map_preimage, F.map_id]; erw [(b.app n σ : ComposableArrows D n.unop.len).map_id]; simp)
      map_comp := fun f f' => F.map_injective (by
        rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_preimage]
        erw [(b.app n σ : ComposableArrows D n.unop.len).map_comp f f']
        simp) }
  refine ⟨⟨{ l := { app := fun n => ↾fun σ => L n σ
                    naturality := fun n m θ => ?_ }
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    change L m (B.map θ σ) = (nerve C).map θ (L n σ)
    have ho : ∀ j, B.map (const ⦋0⦌ m.unop j).op (B.map θ σ) =
        B.map (const ⦋0⦌ n.unop (θ.unop.toOrderHom j)).op σ := fun j => by
      rw [← Functor.map_comp_apply]
      rfl
    refine CategoryTheory.Functor.ext (fun j => congrArg g (ho j)) fun j j' f =>
      F.map_injective ?_
    change F.map ((L m (B.map θ σ)).map f) = F.map (eqToHom _ ≫
      (L n σ).map (θ.unop.toOrderHom.monotone.functor.map f) ≫ eqToHom _)
    have h : (b.app m (B.map θ σ) : ComposableArrows D m.unop.len).map f = eqToHom _ ≫
        (b.app n σ : ComposableArrows D n.unop.len).map (θ.unop.toOrderHom.monotone.functor.map f) ≫
          eqToHom _ := Functor.congr_hom (NatTrans.naturality_apply b θ σ) f
    simp only [L, Functor.map_comp, Functor.map_preimage, h, Category.assoc]
    erw [eqToHom_map F, eqToHom_map F]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]
  · ext n s
    change L n (i.app n s) = a.app n s
    have ho : ∀ j, g (B.map (const ⦋0⦌ n.unop j).op (i.app n s)) =
        (a.app n s : ComposableArrows C n.unop.len).obj j := fun j => by
      rw [← NatTrans.naturality_apply i (const ⦋0⦌ n.unop j).op s, hga]
      exact Functor.congr_obj (NatTrans.naturality_apply a (const ⦋0⦌ n.unop j).op s) 0
    refine CategoryTheory.Functor.ext ho fun j j' f => F.map_injective ?_
    have h := Functor.congr_hom (hw n s).symm f
    simp only [L, Functor.map_comp, Functor.map_preimage, eqToHom_map]
    erw [h]
    simp
    rfl
  · ext n σ
    change L n σ ⋙ F = b.app n σ
    refine CategoryTheory.Functor.ext (hobj n σ) fun j j' f => ?_
    simp [L]

end InfinityCat
