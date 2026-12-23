/-
Tensor powers in the opposite category.
-/
import Canon.Lemmas.Kuperberg.IntegralsOpposite
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Merge

/-!
# Tensor powers in the opposite category

A Hopf object `H` gives one in the opposite category, with products and coproducts exchanged. The
tensor powers of the dual object are the duals of the tensor powers, and a rearrangement of the
factors becomes the inverse rearrangement.

## Main definitions

* `FurtherProofs.KuperbergFramed.opPow H n`: the tensor power of the dual object.

## Main results

* `FurtherProofs.KuperbergFramed.reorder_op`, `FurtherProofs.KuperbergFramed.tensorMap_op`,
  `FurtherProofs.KuperbergFramed.comulPow_op`, `FurtherProofs.KuperbergFramed.mulPow_op`.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type w} (H : C)

/-- The tensor powers of the dual object are the duals of the tensor powers. -/
def opPow : (n : ℕ) → (tensorPow (op H) n ≅ op (tensorPow H n))
  | 0 => Iso.refl (𝟙_ Cᵒᵖ)
  | n + 1 => whiskerLeftIso (op H) (opPow n)

/-- The endomorphisms of the factors in the opposite category. -/
@[reassoc]
theorem tensorMap_op (f : X → (H ⟶ H)) (l : List X) :
    tensorMap (op H) (fun x => (f x).op) l ≫ (opPow H l.length).hom =
      (opPow H l.length).hom ≫ (tensorMap H f l).op := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((f a).op ⊗ₘ tensorMap (op H) _ l) ≫ op H ◁ (opPow H l.length).hom =
      op H ◁ (opPow H l.length).hom ≫ ((f a).op ⊗ₘ (tensorMap H f l).op)
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, Category.id_comp,
      Category.comp_id]

/-- Joining two tensor powers in the opposite category. -/
@[reassoc]
theorem tensorPowAppend_op (l r : List X) :
    (tensorPowAppend (op H) l r).hom ≫ (opPow H (l ++ r).length).hom =
      ((opPow H l.length).hom ⊗ₘ (opPow H r.length).hom) ≫ (tensorPowAppend H l r).inv.op := by
  induction l with
  | nil =>
    change (λ_ (tensorPow (op H) r.length)).hom ≫ (opPow H r.length).hom =
      (𝟙 (𝟙_ Cᵒᵖ) ⊗ₘ (opPow H r.length).hom) ≫ (λ_ (op (tensorPow H r.length))).hom
    rw [id_tensorHom, leftUnitor_naturality]
  | cons a l ih =>
    change ((α_ (op H) _ _).hom ≫ op H ◁ (tensorPowAppend (op H) l r).hom) ≫
        op H ◁ (opPow H (l ++ r).length).hom =
      (op H ◁ (opPow H l.length).hom ⊗ₘ (opPow H r.length).hom) ≫
        (α_ (op H) (op (tensorPow H l.length)) (op (tensorPow H r.length))).hom ≫
          op H ◁ (tensorPowAppend H l r).inv.op
    rw [Category.assoc, ← whiskerLeft_comp, ih, ← id_tensorHom, ← id_tensorHom,
      associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

attribute [local instance] opHopfObj

section Hopf

variable [SymmetricCategory C] {H} [HopfObj H]

/-- The coproducts of the dual object are the duals of the products. -/
@[reassoc]
theorem comulPow_op (n : ℕ) : comulPow (op H) n ≫ (opPow H n).hom = (mulPow H n).op := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    change (μ[H].op ≫ op H ◁ comulPow (op H) n) ≫ op H ◁ (opPow H n).hom =
      μ[H].op ≫ op H ◁ (mulPow H n).op
    rw [Category.assoc, ← whiskerLeft_comp, ih]

/-- The products of the dual object are the duals of the coproducts. -/
theorem mulPow_op (n : ℕ) : mulPow (op H) n = (opPow H n).hom ≫ (comulPow H n).op := by
  induction n with
  | zero => exact (Category.id_comp _).symm
  | succ n ih =>
    change op H ◁ mulPow (op H) n ≫ Δ[H].op =
      op H ◁ (opPow H n).hom ≫ op H ◁ (comulPow H n).op ≫ Δ[H].op
    rw [ih, whiskerLeft_comp, Category.assoc]

end Hopf

section Reorder

variable [SymmetricCategory C] [DecidableEq X] {L U : List X}

/-- A rearrangement of the factors behind the first one. -/
theorem reorder_cons (a : X) (h : L.Perm U) (hL : (a :: L).Nodup) :
    reorder H (h.cons a) = H ◁ reorder H h := by
  rw [← behind_singleton H a, behind_reorder H [a] h hL]

/-- The exchange of the first two factors. -/
theorem reorder_swap (a b : X) (l : List X) (hL : (b :: a :: l).Nodup) :
    reorder H (List.Perm.swap a b l) = swap H (l.length + 2) 0 := by
  refine (reorder_eq_of_applyWord_eq H (.swap a b l) hL (s := [0]) rfl rfl).trans ?_
  change (swap H (l.length + 2) 0 ≫ 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.comp_id]

/-- A rearrangement in the opposite category is the dual of the inverse rearrangement. -/
@[reassoc]
theorem reorder_op (h : L.Perm U) (k : U.Perm L) (hL : L.Nodup) :
    reorder (op H) h ≫ (opPow H U.length).hom = (opPow H L.length).hom ≫ (reorder H k).op := by
  induction h with
  | nil =>
    rw [reorder_refl _ _ List.nodup_nil, reorder_refl _ _ List.nodup_nil, op_id, Category.id_comp,
      Category.comp_id]
  | @cons a L U h ih =>
    have hU : (a :: U).Nodup := (h.cons a).nodup_iff.1 hL
    rw [reorder_cons (op H) a h hL, show k = h.symm.cons a from rfl, reorder_cons H a h.symm hU]
    change op H ◁ reorder (op H) h ≫ op H ◁ (opPow H U.length).hom =
      op H ◁ (opPow H L.length).hom ≫ op H ◁ (reorder H h.symm).op
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ih h.symm (List.nodup_cons.1 hL).2]
  | swap a b l =>
    have hL' : (a :: b :: l).Nodup := (List.Perm.swap a b l).nodup_iff.1 hL
    rw [reorder_swap (op H) a b l hL, show k = .swap b a l from rfl, reorder_swap H b a l hL']
    change ((α_ (op H) (op H) _).inv ≫ (β_ (op H) (op H)).hom ▷ _ ≫ (α_ (op H) (op H) _).hom) ≫
        op H ◁ op H ◁ (opPow H l.length).hom =
      op H ◁ op H ◁ (opPow H l.length).hom ≫ ((α_ (op H) (op H) (op (tensorPow H l.length))).inv ≫
        (β_ (op H) (op H)).hom ▷ op (tensorPow H l.length)) ≫
        (α_ (op H) (op H) (op (tensorPow H l.length))).hom
    simp only [Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc]
  | @trans L M N h h' ih ih' =>
    have hM := h.nodup_iff.1 hL
    rw [← reorder_trans (op H) h h' hL, Category.assoc, ih' h'.symm hM,
      reassoc_of% (ih h.symm hL), ← op_comp, reorder_trans H _ _ (h'.nodup_iff.1 hM)]

end Reorder

end FurtherProofs.KuperbergFramed
