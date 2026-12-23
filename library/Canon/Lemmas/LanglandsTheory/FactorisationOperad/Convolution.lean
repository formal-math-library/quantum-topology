/-
Convolution in the factorisation operad.
-/
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# Convolution in the factorisation operad

A surjection `φ` of the labels `{0, …, m}` onto `n` positions splits them into the label sets of
`n` inputs.  The operad has exactly one operation that convolves these inputs in their order.

## Main result

* `LanglandsTheory.FactorisationOperad.existsUnique_convolution`

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
(3.1.21).
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperad (Hom Meets)

namespace LanglandsTheory.FactorisationOperad

/-- **The operation of a convolution space:** let `φ` be a surjection of the labels `{0, …, m}` onto
the positions of `X`, and let the input at the position `a`, of Hecke kind and with one cluster,
have the labels over `a`.  Then exactly one operation to the Hecke space of all labels takes every
input, keeps its labels and convolves in the order of the positions. -/
theorem existsUnique_convolution {m : ℕ} (X : LanglandsStatement.FactorisationOperad.{w})
    (φ : Fin (m + 1) → Fin X.index.card) (e : ∀ a, (X.colour a).Label ≃ {j // φ j = a})
    (hX : ∀ a, (X.colour a).isHecke = true) (hc : ∀ a i i', (X.colour a).cluster i i') :
    ∃! f : Hom X ⟨.of 1, fun _ => .whole m true⟩, (∀ a, f.index a = some (0 : Fin 1)) ∧
      (∀ a b h i, f.label a b h i = (e a i).1) ∧ ∀ b j a a', f.before b j a a' ↔ a < a' := by
  have hm (b : Fin 1) (j a) : Meets (Y := ⟨.of 1, fun _ => .whole m true⟩)
      (fun _ => some (0 : Fin 1)) (fun a _ _ i => (e a i).1) b j a :=
    ⟨hX a, congrArg some (Subsingleton.elim 0 b), 0, trivial⟩
  refine ⟨{ index := fun _ => some (0 : Fin 1)
            label := fun a _ _ i => (e a i).1
            reflects := fun a _ _ i i' _ => hc a i i'
            isHecke_eq_false := fun _ _ _ h => nomatch h
            exists_eq_label := fun b _ j =>
              ⟨φ j, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (e _).symm ⟨j, rfl⟩, hX _,
                congrArg Subtype.val ((e _).apply_symm_apply _)⟩
            before := fun _ _ a a' => a < a'
            before_congr := fun _ _ _ _ => rfl
            meets_of_before := fun b j a a' _ => ⟨hm b j a, hm b j a'⟩
            acyclic := fun a h => ?_
            before_trans := fun _ _ _ _ _ => lt_trans
            before_total := fun _ _ _ _ _ _ => lt_or_gt_of_ne },
    ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => .rfl⟩, fun f ⟨hi, hl, hb⟩ => ?_⟩
  · suffices ∀ x y, Relation.TransGen (fun a a' => ∃ (_ : Fin 1) (_ : Fin (m + 1)), a < a') x y →
        x < y from lt_irrefl a (this a a h)
    intro x y h
    induction h with
    | single h => exact h.elim fun _ ⟨_, h⟩ => h
    | tail _ h ih => exact h.elim fun _ ⟨_, h⟩ => ih.trans h
  · exact Hom.ext_of (funext hi) (fun a b h _ i => hl a b h i) hb

end LanglandsTheory.FactorisationOperad
