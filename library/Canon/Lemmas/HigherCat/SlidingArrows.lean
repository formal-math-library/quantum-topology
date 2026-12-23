import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.SimplicialUnder

/-!
# Simplicial groupoids whose arrows slide to identities

If the arrows of a simplicial groupoid slide to identities, naturally and with a fixed source, the
classifying space is weakly equivalent to the simplicial set of objects.

## Main definitions and results

* `HigherCat.objects C`: the simplicial set of the objects of a simplicial category.
* `HigherCat.objectsToNerve C`: the objects as chains of identities.
* `HigherCat.isWeakEquivalence_objectsToNerve`
-/

universe v u

open CategoryTheory Opposite Simplicial MonoidalCategory
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)
open FurtherTheory.AnimatedEquivalence (diagConst diagFlip)

noncomputable section

namespace HigherCat

section Chain

variable {G : Type u} [Category.{v} G] [IsGroupoid G] {x : G} {n : ℕ}

/-- The chain of the targets of arrows from `x`, in a groupoid. -/
def targetChain (u : Fin (n + 1) → Σ z : G, x ⟶ z) : Fin (n + 1) ⥤ G where
  obj i := (u i).1
  map {i j} _ := inv (u i).2 ≫ (u j).2
  map_id i := IsIso.inv_hom_id _
  map_comp {i j k} _ _ := by simp

/-- A chain consists of the targets of the arrows from its first object. -/
theorem targetChain_map (F : Fin (n + 1) ⥤ G) :
    targetChain (fun i => ⟨F.obj i, F.map (homOfLE (Fin.zero_le i))⟩) = F := by
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (IsIso.inv_comp_eq _).2 (F.map_comp (homOfLE (Fin.zero_le i)) f)

/-- The targets of identities are a constant chain. -/
theorem targetChain_id : targetChain (fun _ : Fin (n + 1) => ⟨x, 𝟙 x⟩) = (Functor.const _).obj x :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (IsIso.inv_hom_id (𝟙 x))

/-- Functors take the chain of the targets of arrows to that of their images. -/
theorem targetChain_comp {G' : Type u} [Category.{v} G'] [IsGroupoid G'] (F : G ⥤ G')
    (u : Fin (n + 1) → Σ z : G, x ⟶ z) :
    targetChain u ⋙ F = targetChain fun i => ⟨F.obj (u i).1, F.map (u i).2⟩ :=
  Functor.hext (fun _ => rfl) fun i j _ => heq_of_eq <|
    (F.map_comp (inv (u i).2) (u j).2).trans (congrArg (· ≫ _) (F.map_inv (u i).2))

end Chain

variable (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- The simplicial set of the objects of a simplicial category. -/
def objects : SSet.{u} where
  obj l := C.obj l
  map e := TypeCat.ofHom (C.map e).toFunctor.obj
  map_id l := by
    ext x
    exact congrArg (fun G => G.toFunctor.obj x) (C.map_id l)
  map_comp e e' := by
    ext x
    exact congrArg (fun G => G.toFunctor.obj x) (C.map_comp e e')

/-- Constant chains are natural. -/
theorem const_comp {A B : Type u} [Category.{v} A] [Category.{v} B] {n : ℕ} (x : A) (F : A ⥤ B) :
    (Functor.const (Fin (n + 1))).obj x ⋙ F = (Functor.const (Fin (n + 1))).obj (F.obj x) :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (F.map_id x)

/-- The objects, as chains of identities of a given length. -/
def objectsToChains (a : SimplexCategoryᵒᵖ) : objects C ⟶ (C ⋙ nerveFunctor).flip.obj a where
  app l := TypeCat.ofHom fun x => (Functor.const (Fin (a.unop.len + 1))).obj x
  naturality l m e := by
    ext x
    exact (const_comp _ _).symm

/-- The objects, as chains of identities. -/
def objectsToNerve : objects C ⟶ diagNerve.obj C where
  app l := TypeCat.ofHom fun x => (Functor.const (Fin (l.unop.len + 1))).obj x
  naturality l m e := by
    ext x
    exact (const_comp _ _).symm

variable {C}

/-- **If the arrows of a simplicial groupoid slide to identities**, naturally and with a fixed
source, its classifying space is weakly equivalent to the simplicial set of its objects. -/
theorem isWeakEquivalence_objectsToNerve (hC : ∀ l, IsGroupoid (C.obj l))
    (s : ∀ {l : SimplexCategoryᵒᵖ}, (Δ[1] : SSet.{u}).obj l → ∀ {x y : C.obj l}, (x ⟶ y) →
      Σ z : C.obj l, x ⟶ z)
    (hs : ∀ {l m : SimplexCategoryᵒᵖ} (e : l ⟶ m) (β : (Δ[1] : SSet.{u}).obj l) {x y : C.obj l}
      (f : x ⟶ y), s ((Δ[1] : SSet.{u}).map e β) ((C.map e).toFunctor.map f) =
        ⟨(C.map e).toFunctor.obj (s β f).1, (C.map e).toFunctor.map (s β f).2⟩)
    (h₀ : ∀ {l : SimplexCategoryᵒᵖ} {x y : C.obj l} (f : x ⟶ y),
      s (SSet.stdSimplex.const 1 0 l) f = ⟨y, f⟩)
    (h₁ : ∀ {l : SimplexCategoryᵒᵖ} {x y : C.obj l} (f : x ⟶ y),
      s (SSet.stdSimplex.const 1 1 l) f = ⟨x, 𝟙 x⟩) :
    IsWeakEquivalence (objectsToNerve C) := by
  let Y := C ⋙ nerveFunctor
  let α : (Functor.const _).obj (objects C) ⟶ Y.flip :=
    { app := objectsToChains C, naturality := fun _ _ _ => rfl }
  have hα : ∀ a, IsWeakEquivalence (α.app a) := fun a => by
    let r : Y.flip.obj a ⟶ objects C :=
      { app := fun l => TypeCat.ofHom fun F : Fin (a.unop.len + 1) ⥤ C.obj l => F.obj 0
        naturality := fun _ _ _ => rfl }
    let slide (l : SimplexCategoryᵒᵖ)
        (z : (Fin (a.unop.len + 1) ⥤ C.obj l) × (Δ[1] : SSet.{u}).obj l) :
        Fin (a.unop.len + 1) ⥤ C.obj l :=
      targetChain fun i => s z.2 (z.1.map (homOfLE (Fin.zero_le i)))
    refine isWeakEquivalence_of_homotopyInverse (objectsToChains C a) r rfl
      (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds
        { app := fun l => TypeCat.ofHom (slide l), naturality := fun l m e => ?_ } ?_ ?_)).symm
    · ext z
      refine Eq.trans ?_ (targetChain_comp (C.map e).toFunctor _).symm
      exact congrArg targetChain (funext fun i => hs e z.2 (z.1.map (homOfLE (Fin.zero_le i))))
    · ext l F
      exact (congrArg targetChain (funext fun i => h₀ _)).trans (targetChain_map F)
    · ext l F
      exact (congrArg targetChain (funext fun i => h₁ _)).trans targetChain_id
  have e : objectsToNerve C = (diagConst _).inv ≫ diag.map α ≫ (diagFlip Y).hom :=
    SSet.hom_ext fun _ => rfl
  exact e ▸ (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_diag_map α hα).comp
    (isWeakEquivalence_of_isIso (diagFlip Y).hom))

end HigherCat

end
