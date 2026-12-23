/-
The effect of four further insertions, for surfaces which are divided.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedPlaces

/-!
# The rate of a neck of genus two

Four further insertions in a neck of genus two multiply the numbers by a constant.  It is enough to
show this for two lists of further surfaces at a time, each of which lies in one of two disjoint
open sets off the neck.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.hasRate_of_divided`
-/

open Set Function MvPolynomial

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {K : SurfaceNeck} {R : ℚ}

/-- **The constant for four further insertions** is found from two lists of surfaces, each of which
lies in one of two open sets. -/
theorem SurfaceNeck.hasRate_of_divided (hn : IsInvariant n)
    (h : ∀ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄ (hk : Piece.IsPart k), X.IsConnected →
      ∃ V W : Set X.toPiece, (IsOpen V ∧ IsOpen W) ∧
        ((∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) ∧
        Disjoint V W ∧ (range k)ᶜ ⊆ V ∪ W ∧ ∀ l : Bool → List (Place X.toPiece),
          (∀ e, IsSeparated (l e)) → (∀ e, ∀ p ∈ l e, Disjoint p.zeros (range k)) →
          (∀ e, ∀ p ∈ l e, p.zeros ⊆ V ∨ p.zeros ⊆ W) → ∃ c : ℚ, |c| = R ∧ ∀ e m,
            (n X (K.places hk (m + 5) ++ l e) : ℚ) = c * n X (K.places hk (m + 1) ++ l e)) :
    K.HasRate n R := by
  intro X k hk hX
  obtain ⟨V, W, ⟨hV, hW⟩, ⟨hVG, hWG⟩, hVW, hkV, h⟩ := h hk hX
  let D (l : List (Place X.toPiece)) : Prop := IsSeparated l ∧
    (∀ p ∈ l, Disjoint p.zeros (range k)) ∧ ∀ p ∈ l, p.zeros ⊆ V ∨ p.zeros ⊆ W
  -- one constant for all lists of divided surfaces
  obtain ⟨c, hc, h1⟩ : ∃ c : ℚ, |c| = R ∧ ∀ l, D l → ∀ m,
      (n X (K.places hk (m + 5) ++ l) : ℚ) = c * n X (K.places hk (m + 1) ++ l) := by
    by_cases h0 : ∃ (l : List (Place X.toPiece)) (m : ℕ), D l ∧ n X (K.places hk (m + 1) ++ l) ≠ 0
    · obtain ⟨l₀, m₀, hl₀, hn₀⟩ := h0
      obtain ⟨c, hc, h1⟩ := h (fun _ => l₀) (fun _ => hl₀.1) (fun _ => hl₀.2.1) fun _ => hl₀.2.2
      refine ⟨c, hc, fun l hl m => ?_⟩
      have h2 : ∀ e, D (bif e then l₀ else l) := Bool.rec hl hl₀
      obtain ⟨c', -, h2⟩ := h _ (fun e => (h2 e).1) (fun e => (h2 e).2.1) fun e => (h2 e).2.2
      obtain rfl : c' = c := mul_right_cancel₀ (Int.cast_ne_zero.2 hn₀)
        ((h2 true m₀).symm.trans (h1 true m₀))
      exact h2 false m
    · push Not at h0
      obtain ⟨c, hc, -⟩ := h (fun _ => []) (fun _ => by simp [IsSeparated]) (by simp) (by simp)
      exact ⟨c, hc, fun l hl m => by
        rw [h0 l m hl, h0 l (m + 4) hl, Int.cast_zero, mul_zero]⟩
  refine ⟨c, hc, fun l hl hlk m => by_contra fun h2 => ?_⟩
  -- the surfaces are divided
  have hd : ∀ _ : Unit, Piece.IsPart k := fun _ => hk
  have h3 : ∀ (l : List (Place X.toPiece)) (m : ℕ),
      neckForm hd l n (monomial (Finsupp.single () m) 1) = n X (K.places hk m ++ l) := fun l m => by
    rw [neckForm_monomial]
    simp [allPlaces]
  have h4 : ∀ l : List (Place X.toPiece), neckForm hd l n (monomial (Finsupp.single () (m + 5)) 1 -
      (c : ℂ) • monomial (Finsupp.single () (m + 1)) 1) =
        ((n X (K.places hk (m + 5) ++ l) - c * n X (K.places hk (m + 1) ++ l) : ℚ) : ℂ) :=
    fun l => by
      rw [map_sub, map_smul, h3, h3]
      push_cast
      rfl
  obtain ⟨l₀, l₁, h5, h6, h7, h8, h9⟩ := exists_neckForm_ne_zero hd
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) hn hX hV hW hVG hWG hVW hl
    (fun p hp _ => hlk p hp) (fun p hp x hx => hkV (disjoint_left.1 (hlk p hp) hx))
    (P := monomial (Finsupp.single () (m + 5)) 1 -
      (c : ℂ) • monomial (Finsupp.single () (m + 1)) 1) (by
        rw [h4, Rat.cast_ne_zero]
        exact sub_ne_zero.2 h2)
  rw [h4, Rat.cast_ne_zero] at h9
  refine h9 (sub_eq_zero.2 (h1 _ ⟨h5, fun p hp => ?_,
    List.forall_mem_append.2 ⟨fun p hp => .inr (h6 p hp), fun p hp => .inl (h7 p hp)⟩⟩ m))
  obtain ⟨p', hp', hp''⟩ := h8 p hp
  exact (hlk p' hp').mono_left hp''

end FurtherProofs.PropertyP
