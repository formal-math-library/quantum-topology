/-
The walking cells and the representable n-uple simplicial spaces.
-/
import Canon.CobordismLow.Powers.Proofs.Cell
import Canon.HigherCat.Cell
import Canon.HigherCat.FunctorRestriction

/-!
# The walking cells and the representable n-uple simplicial spaces

The walking cell of a multi-index `k`, which the proofs about powers of higher categories use, is
the quotient of the official representable `n`-uple simplicial space of `k` in which, over each
object in a direction, the later directions are collapsed.  The two are isomorphic exactly when all
entries of `k` after the first one are zero.

## Main definitions and statements

* `Published2.Links.WalkingCell.collapse`: the quotient map.
* `Published2.Links.WalkingCell.collapse_eq_iff`: what it identifies.
* `Published2.Links.WalkingCell.nonempty_iso_iff`: for which multi-indices the two are isomorphic.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.Powers (cellShape)

namespace Published2.Links.WalkingCell

variable {n : ℕ} {k l : Fin n → SimplexCategory}

/-- The quotient map from the representable `n`-uple simplicial space of a multi-index to the
walking cell. -/
def collapse (k : Fin n → SimplexCategory) : representable.{0} k ⟶ cellShape k :=
  Functor.whiskerRight ((toCellSet n).app k) (uliftFunctor.{0, 0} ⋙ SimplicialObject.const Type)

/-- The relation of the walking cells is symmetric. -/
theorem cellRel_symm {f g : l ⟶ k} (h : CellRel f g) : CellRel g f := by
  obtain ⟨i, hi, c, hc⟩ := h
  exact ⟨i, fun j hj => (hi j hj).symm, c, (hi i le_rfl).symm.trans hc⟩

/-- The relation of the walking cells is transitive. -/
theorem cellRel_trans {f g h : l ⟶ k} (h₁ : CellRel f g) (h₂ : CellRel g h) : CellRel f h := by
  obtain ⟨i, hi, c, hc⟩ := h₁
  obtain ⟨i', hi', c', hc'⟩ := h₂
  rcases le_total i i' with hii | hii
  · exact ⟨i, fun j hj => (hi j hj).trans (hi' j (hj.trans hii)), c, hc⟩
  · exact ⟨i', fun j hj => (hi j (hj.trans hii)).trans (hi' j hj), c', (hi i' hii).trans hc'⟩

/-- **What the quotient map identifies.**  Two multi-simplices `f` and `g` of the representable of
`k` have the same image in the walking cell exactly when they are equal or agree up to a direction
in which they are constant. -/
theorem collapse_eq_iff {q : SimplexCategoryᵒᵖ} (f g : l ⟶ k) :
    ((collapse k).app (op l)).app q (ULift.up f) = ((collapse k).app (op l)).app q (ULift.up g) ↔
      f = g ∨ CellRel f g := by
  refine (ULift.up_injective.eq_iff (a := Quot.mk (CellRel (l := l) (k := k)) f)
    (b := Quot.mk _ g)).trans (Quot.eq.trans ⟨fun h => ?_, ?_⟩)
  · induction h with
    | rel f g h => exact Or.inr h
    | refl f => exact Or.inl rfl
    | symm f g _ ih => exact ih.imp Eq.symm cellRel_symm
    | trans f g h _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      · rcases ih₂ with rfl | h₂
        · exact Or.inr h₁
        · exact Or.inr (cellRel_trans h₁ h₂)
  · rintro (rfl | h)
    · exact .refl _
    · exact .rel _ _ h

/-- The quotient map is surjective at every level. -/
theorem collapse_surjective (m : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Function.Surjective (((collapse k).app m).app q) := by
  rintro ⟨⟨f⟩⟩
  exact ⟨ULift.up f, rfl⟩

/-- **For which multi-indices the two agree.**  The representable `n`-uple simplicial space of a
multi-index `k` is isomorphic to the walking cell of `k` exactly when all entries of `k` after the
first one are zero; then the quotient map is an isomorphism. -/
theorem nonempty_iso_iff (k : Fin n → SimplexCategory) :
    (Nonempty (representable.{0} k ≅ cellShape k) ↔ ∀ i j, i < j → k j = ⦋0⦌) ∧
      (IsIso (collapse k) ↔ ∀ i j, i < j → k j = ⦋0⦌) := by
  have h₁ : (∀ i j, i < j → k j = ⦋0⦌) → IsIso (collapse k) := fun h => by
    have key : ∀ m, IsIso ((collapse k).app m) := fun m => by
      have : ∀ q, IsIso (((collapse k).app m).app q) := fun q => by
        refine (isIso_iff_bijective _).2 ⟨?_, collapse_surjective m q⟩
        rintro ⟨f⟩ ⟨g⟩ hfg
        refine congrArg ULift.up (((collapse_eq_iff f g).1 hfg).elim id ?_)
        rintro ⟨i, hi, -⟩
        funext j
        rcases le_or_gt j i with hj | hj
        · exact hi j hj
        · exact (h i j hj ▸ SimplexCategory.isTerminalZero :
            Limits.IsTerminal (k j)).hom_ext _ _
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h₂ : Nonempty (representable.{0} k ≅ cellShape k) → ∀ i j, i < j → k j = ⦋0⦌ := by
    rintro ⟨φ⟩ i j hij
    by_contra hk
    let l : Fin n → SimplexCategory := fun _ => ⦋0⦌
    have : Finite (((representable.{0} k).obj (op l)).obj (op ⦋0⦌)) :=
      inferInstanceAs (Finite (ULift (∀ i, l i ⟶ k i)))
    have hs : Function.Surjective
        ((φ.inv.app (op l)).app (op ⦋0⦌) ∘ ((collapse k).app (op l)).app (op ⦋0⦌)) :=
      ((isIso_iff_bijective ((φ.inv.app (op l)).app (op ⦋0⦌))).1 inferInstance).2.comp
        (collapse_surjective _ _)
    have hi := (Finite.injective_iff_surjective.2 hs).of_comp
    let f : l ⟶ k := fun i => SimplexCategory.const ⦋0⦌ (k i) 0
    let g : l ⟶ k := fun i => SimplexCategory.const ⦋0⦌ (k i) (if i = j then Fin.last _ else 0)
    have hfg : f = g := ULift.up_injective (hi ((collapse_eq_iff f g).2 (Or.inr
      ⟨i, fun j' hj' => by simp [f, g, (hj'.trans_lt hij).ne], 0, rfl⟩)))
    have h0 : (0 : Fin ((k j).len + 1)) = if j = j then Fin.last _ else 0 :=
      congrArg (fun h : l ⟶ k => (h j).toOrderHom 0) hfg
    rw [if_pos rfl] at h0
    exact hk (SimplexCategory.ext (congrArg Fin.val h0).symm)
  exact ⟨⟨h₂, fun h => have := h₁ h; ⟨asIso (collapse k)⟩⟩,
    ⟨fun h => h₂ ⟨asIso (collapse k)⟩, h₁⟩⟩

end Published2.Links.WalkingCell
