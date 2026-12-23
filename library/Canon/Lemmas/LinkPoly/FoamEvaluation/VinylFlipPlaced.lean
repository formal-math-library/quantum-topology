/-
The map of a changed letter as an elementary map below letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTraceCube

/-!
# The map of a change below letters

The map of the change of one letter is a thick edge that disappears or appears below the thick
edges before it.

* `GlFoam.Vinyl.placed_vertexFlip`: the map of the change at a vertex of the cube, followed by a
  change of the name of its target.
-/

open KhovanovRozansky

namespace GlFoam

namespace Vinyl

variable {m : ℕ}

/-- The change at the place of a letter below the letters before it. -/
theorem placed_flipMap (i : Fin (m - 1)) (b : Bool) (r₂ : List (Fin (m - 1) × Bool)) :
    ∀ r₁ : List (Fin (m - 1) × Bool),
      if b then
        Placed ((counitMap _ _ _ (letter_ne (succ_lt_of_fin i))).comp
          (consEquiv (resolvedWord r₂) (succ_lt_of_fin i)).toLinearMap)
          (flipMap (r₁ ++ (i, b) :: r₂) r₁.length)
      else
        Placed ((consEquiv (resolvedWord r₂) (succ_lt_of_fin i)).symm.toLinearMap.comp
          (unitMap _ _ _ (letter_ne (succ_lt_of_fin i))))
          (flipMap (r₁ ++ (i, b) :: r₂) r₁.length)
  | [] => by cases b <;> exact .here
  | (l, true) :: r₁ => by
    have := placed_flipMap i b r₂ r₁
    cases b <;> exact this.cons (succ_lt_of_fin l)
  | (_, false) :: r₁ => by
    have := placed_flipMap i b r₂ r₁
    cases b <;> exact this

/-- The thick edges of two lists, one after the other. -/
theorem wideLetters_append : ∀ r r' : List (Fin (m - 1) × Bool),
    wideLetters (r ++ r') = wideLetters r ++ wideLetters r'
  | [], _ => rfl
  | (i, true) :: r, r' => congrArg (i :: ·) (wideLetters_append r r')
  | (_, false) :: r, r' => wideLetters_append r r'

/-- A change of the name of the target keeps a map below its letters. -/
theorem Placed.wordCast_comp {v v' w w' w'' : List ℕ}
    {f : bottSamelson m v →ₗ[Sides m] bottSamelson m v'}
    {g : bottSamelson m w →ₗ[Sides m] bottSamelson m w'} (hg : Placed f g) (h : w' = w'') :
    Placed f ((wordCast h).toLinearMap.comp g) := by
  subst h
  exact hg

/-- The thick edges among the first letters. -/
theorem length_resolvedWord_take : ∀ {n : ℕ} (p : Fin n → Fin (m - 1)) (ε : Fin n → Bool) (j : ℕ),
    (resolvedWord ((List.ofFn fun d => (p d, ε d)).take j)).length =
      (Finset.univ.filter fun d : Fin n => d.1 < j ∧ ε d = true).card
  | 0, p, ε, j => by simp [wideLetters]
  | n + 1, p, ε, 0 => by simp [wideLetters]
  | n + 1, p, ε, j + 1 => by
    rw [List.ofFn_succ, List.take_succ_cons, Finset.card_filter, Fin.sum_univ_succ]
    have ih := length_resolvedWord_take (fun d => p d.succ) (fun d => ε d.succ) j
    rw [Finset.card_filter] at ih
    cases h : ε 0 <;> simp [resolvedWord, wideLetters] at ih ⊢ <;> simp [ih]; omega

variable (w : List (Fin (m - 1) × Bool))

/-- **The map of a change at a vertex.**  It is a thick edge that disappears below the letters
before it where the changed letter is wide, and one that appears where it is not. -/
theorem placed_vertexFlip (ε : Fin w.length → Bool) (j : Fin w.length) {u : List ℕ}
    (h : vertexWord w (Function.update ε j (!ε j)) = u) :
    ∃ t v, t.length = (Finset.univ.filter fun d => d < j ∧ ε d = true).card ∧ if ε j then
      vertexWord w ε = t ++ (w.get j).1.1 :: v ∧
        Placed ((counitMap _ _ _ (letter_ne (succ_lt_of_fin (w.get j).1))).comp
          (consEquiv v (succ_lt_of_fin (w.get j).1)).toLinearMap)
          ((wordCast h).toLinearMap.comp (vertexFlip w ε j))
      else
      vertexWord w ε = t ++ v ∧
        Placed ((consEquiv v (succ_lt_of_fin (w.get j).1)).symm.toLinearMap.comp
          (unitMap _ _ _ (letter_ne (succ_lt_of_fin (w.get j).1))))
          ((wordCast h).toLinearMap.comp (vertexFlip w ε j)) := by
  obtain ⟨r₁, r₂, hr, hs⟩ := Rasmussen.exists_resolved_update_eq w ε j
  have e := hs (ε j)
  rw [Function.update_eq_self] at e
  have key : ∀ (R : List (Fin (m - 1) × Bool)) (p : ℕ) (hR : resolvedWord (flipLetter R p) = u),
      R = r₁ ++ ((w.get j).1, ε j) :: r₂ → p = r₁.length →
      if ε j then
        Placed ((counitMap _ _ _ (letter_ne (succ_lt_of_fin (w.get j).1))).comp
          (consEquiv (resolvedWord r₂) (succ_lt_of_fin (w.get j).1)).toLinearMap)
          ((wordCast hR).toLinearMap.comp (flipMap R p))
      else
        Placed ((consEquiv (resolvedWord r₂) (succ_lt_of_fin (w.get j).1)).symm.toLinearMap.comp
          (unitMap _ _ _ (letter_ne (succ_lt_of_fin (w.get j).1))))
          ((wordCast hR).toLinearMap.comp (flipMap R p)) := by
    rintro R p hR rfl rfl
    have := placed_flipMap (w.get j).1 (ε j) r₂ r₁
    split_ifs with hb
    · exact (show Placed _ _ from (if_pos hb).mp this).wordCast_comp hR
    · exact (show Placed _ _ from (if_neg hb).mp this).wordCast_comp hR
  have hcomp : (wordCast h).toLinearMap.comp (vertexFlip w ε j) =
      (wordCast ((congrArg resolvedWord (flipLetter_resolved w ε j)).trans h)).toLinearMap.comp
        (flipMap (Rasmussen.resolved w ε) j) :=
    LinearMap.ext fun x => wordCast_wordCast _ _ _
  have hlen : (resolvedWord r₁).length =
      (Finset.univ.filter fun d => d < j ∧ ε d = true).card := by
    have h₁ : r₁ = (Rasmussen.resolved w ε).take j := by rw [e, ← hr, List.take_left']; rfl
    rw [h₁]
    exact length_resolvedWord_take (fun d => (w.get d).1) ε j
  refine ⟨resolvedWord r₁, resolvedWord r₂, hlen, ?_⟩
  have hv : vertexWord w ε = resolvedWord (r₁ ++ ((w.get j).1, ε j) :: r₂) :=
    congrArg resolvedWord e
  rw [hcomp]
  by_cases hb : ε j = true
  · rw [if_pos hb]
    exact ⟨by rw [hv, hb]; simp [resolvedWord, wideLetters_append, wideLetters],
      (if_pos hb).mp (key _ _ _ e hr.symm)⟩
  · rw [if_neg hb]
    exact ⟨by rw [hv, Bool.eq_false_iff.2 hb]; simp [resolvedWord, wideLetters_append, wideLetters],
      (if_neg hb).mp (key _ _ _ e hr.symm)⟩

end Vinyl

end GlFoam
