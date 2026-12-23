/-
The terms of Rickard complexes that the foamation sends to zero.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FoamCategories.Sl2.RickardImages

/-!
# Terms of Rickard complexes under the foamation

Over the labels `ℓ` every term of a Rickard complex at a step goes to zero, except the one of
degree `0` and, when `ℓ` has `1`, `1` at the step, the neighbouring one of exponents `1`, `1`.

* `FoamCat.Sl2.isZero_foamation_rickardStep`: the terms that the foamation sends to zero.
* `FoamCat.Sl2.isZero_imageZero_rickard`: the same at parameter zero.
-/

open CategoryTheory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m N : ℕ} {lam : Fin (m - 1) → ℤ} {ℓ : Labels m}

/-- The coroot of a node takes a weight to the difference of the labels at its two uprights. -/
theorem slCoroot_eq_gap (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (a : Step m) :
    slCoroot m a.node lam = (upStep a.2).gap ℓ :=
  ((ofWeight_eq_some_iff.1 hℓ).2 a.2).symm

/-- The two uprights of a node are both labelled `1`. -/
abbrev BothOne (ℓ : Labels m) (i : Fin (m - 1)) : Prop :=
  ℓ (upStep i).source = 1 ∧ ℓ (upStep i).target = 1

/-- A product of two divided powers whose ladder leaves the labels goes to zero. -/
theorem isZero_foamation_blocks (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (a : Step m) (e : ℤˣ)
    (r s : ℕ) (hrs) (t : ℤ)
    (h : wordAct Rung.act (singles (List.replicate r ((e, a.2) : Step m) ++
      List.replicate s ((-e, a.2) : Step m))) (some ℓ) = none) :
    IsZero ((foamation N).1.map (blocksObj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m)
      (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous
      e a.node lam r s hrs t :)) :=
  isZero_foamation_map N _ fun _ => by
    change wordAct Rung.act (ladderOf true (KacMoody.plainWord (twoBlock e a.node r s)))
      (ofWeight N (lam ∘ Fin.rev)) = none
    rw [hℓ, plainWord_twoBlock, ← h]
    simp [nodeFrom, singles]

/-- **The terms of a Rickard complex that go to zero**: all but the term of degree `0` and, between
two uprights labelled `1`, the neighbouring one. -/
theorem isZero_foamation_rickardStep (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (a : Step m)
    (p : ℤ) (hp₀ : p ≠ 0) (hp₁ : p = (a.1 : ℤ) → ¬BothOne ℓ a.2) :
    IsZero ((foamation N).1.map ((rickardStep (a.1, a.node) lam).X p)) := by
  have hz : IsZero ((foamation N).1.map (reflectZero ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous a.node lam :)) := isZero_foamation_map N _ fun p => p.elim
  have hg := slCoroot_eq_gap hℓ a
  rcases Int.units_eq_one_or a.1 with he | he
  · rw [show rickardStep (a.1, a.node) lam = _ from if_pos he]
    rcases p with s | s
    · refine isZero_foamation_blocks hℓ a _ _ s (rickardSign_mul _ s) _ ?_
      rw [hg]
      refine wordAct_rickard_eq_none s (by simp at hp₀; omega) ?_
      by_cases hs : s = 1
      · exact Or.inr (hp₁ (by simp [hs, he]))
      · exact Or.inl (by simp at hp₀; omega)
    · exact hz
  · rw [show rickardStep (a.1, a.node) lam = _ from if_neg (by simp [he])]
    rcases p with (_ | s) | s
    · exact absurd rfl hp₀
    · exact hz
    · refine isZero_foamation_blocks hℓ a _ (s + 1) _ (rickardInvSign_mul _ (s + 1)) _ ?_
      rw [hg]
      refine wordAct_rickardInv_eq_none (s + 1) (by omega) ?_
      by_cases hs : s = 0
      · exact Or.inr (hp₁ (by simp [hs, he]))
      · exact Or.inl (by omega)

/-- **At parameter zero only the term of degree `0`, and between two uprights labelled `1` the
neighbouring one, of a Rickard complex is left.** -/
theorem isZero_imageZero_rickard (a : Step m) {x y : Option (Labels m)}
    (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N ((lam - slCoroot m a.node lam • slRoot m a.node) ∘ Fin.rev) = y)
    (p : ℤ) (hp₀ : p ≠ 0) (hp₁ : p = (a.1 : ℤ) → ¬BothOne ℓ a.2) :
    IsZero ((imageZero N lam (lam - slCoroot m a.node lam • slRoot m a.node) hx hy).obj
      ((rickardStep (a.1, a.node) lam).X p)) :=
  isZero_imageZero _ _ hx hy _ (isZero_foamation_rickardStep hℓ a p hp₀ hp₁)

end FoamCat.Sl2
