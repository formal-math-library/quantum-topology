/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesApproximation.PlatFormula.CapWord
import Canon.Published3.JonesApproximation.PlatLoops

/-!
# The loops of the plat closure of a word in the Temperley–Lieb generators

The proof of the formula for the Jones polynomial of a plat closure counts the loops of the plat
closure of a word of capcups by stacking diagrams of the Temperley–Lieb algebra.  The published
number is that of the classes of points joined by pieces of curve.  Both are found from the number
of colourings that are constant along the pieces, and so they agree.

## Main results

* `Published3.Links.PlatLoops.card_colourings`: the colourings that are constant along the pieces.
* `Published3.Links.PlatLoops.platLoops_eq_numLoops`: the two numbers of loops are equal.
-/

namespace Published3.Links.PlatLoops

open Published3.PlatLoops TemperleyLiebB

variable {n : ℕ}

/-- A product of colouring matrices between two weights, as a sum over the colourings of the lines
between the letters. -/
theorem sum_mul_wordMatrix_mul {C ι : Type*} [Fintype C] [DecidableEq C] (N : ℕ) (v : ι → ℕ)
    (A B : (Fin N → C) → ℕ) (T : List ι) :
    ∑ a, ∑ z, A a * wordMatrix C N (T.map v) a z * B z =
      ∑ f : Fin (T.length + 1) → Fin N → C, B (f 0) *
        (∏ l : Fin T.length,
          colMatrix C (Diagram.cupCapOrId N (v T[l])).1 (f l.succ) (f l.castSucc)) *
            A (f (Fin.last _)) := by
  induction T generalizing B with
  | nil =>
    rw [List.map_nil, wordMatrix_nil]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N → C)) _ (fun a => B a * A a)
        fun f => ?_).symm
    · rw [Finset.sum_eq_single a (fun z _ h => by rw [Matrix.one_apply_ne h.symm]; simp)
        fun h => absurd (Finset.mem_univ a) h, Matrix.one_apply_eq, mul_one, mul_comm]
    · simp
  | cons i T ih =>
    have h := ih fun y => ∑ z, colMatrix C (Diagram.cupCapOrId N (v i)).1 y z * B z
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h.trans ?_)
    · simp only [List.map_cons, wordMatrix_cons, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    · refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (T.length + 2) => Fin N → C)
        (fun q : (Fin N → C) × (Fin (T.length + 1) → Fin N → C) =>
          B q.1 * (colMatrix C (Diagram.cupCapOrId N (v i)).1 (q.2 0) q.1 *
            ∏ l : Fin T.length, colMatrix C (Diagram.cupCapOrId N (v T[l])).1 (q.2 l.succ)
              (q.2 l.castSucc)) * A (q.2 (Fin.last _))) _ fun q => ?_)
      · rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
      · show _ = B q.1 * (∏ l : Fin (T.length + 1), _) * A (q.2 (Fin.last _))
        rw [Fin.prod_univ_succ]
        rfl

/-- **Colourings.**  The number of colourings of the points that are constant along the pieces of
curve is the number of colours to the number of loops. -/
theorem card_colourings (C : Type*) [Finite C] (T : List (Fin (2 * n - 1))) :
    Nat.card {f : Fin (T.length + 1) × Fin (2 * n) → C // ∀ x y, Piece T x y → f x = f y} =
      Nat.card C ^ numLoops T := by
  let e : {f : Fin (T.length + 1) × Fin (2 * n) → C // ∀ x y, Piece T x y → f x = f y} ≃
      (Quot (Piece T) → C) :=
    { toFun f := Quot.lift f.1 f.2
      invFun g := ⟨fun x => g (Quot.mk _ x), fun x y h => congrArg g (Quot.sound h)⟩
      left_inv f := rfl
      right_inv g := funext fun q => Quot.inductionOn q fun x => rfl }
  rw [Nat.card_congr e, Nat.card_fun, numLoops]

/-- A colouring has equal colours at the two ends of every cap of the closure. -/
theorem isPairColouring_iff {C : Type*} (a : Fin (2 * n) → C) :
    Braid.IsPairColouring a ↔
      ∀ p q : Fin (2 * n), (p : ℕ) % 2 = 0 → (q : ℕ) = p + 1 → a p = a q := by
  refine ⟨fun h p q hp hq => h p q (by omega), fun h p q hpq => ?_⟩
  rcases Nat.lt_trichotomy (p : ℕ) q with hlt | heq | hgt
  · exact h p q (by omega) (by omega)
  · rw [Fin.ext heq]
  · exact (h q p (by omega) (by omega)).symm

/-- A colouring is constant along the pieces of curve exactly when it fits the caps, the letters and
the cups. -/
theorem forall_piece_iff {C : Type*} (T : List (Fin (2 * n - 1)))
    (f : Fin (T.length + 1) × Fin (2 * n) → C) :
    (∀ x y, Piece T x y → f x = f y) ↔
      Braid.IsPairColouring (fun p => f (0, p)) ∧
        (∀ l : Fin T.length, Braid.LetterCompat (2 * n) T[l] (fun p => f (l.succ, p))
          fun p => f (l.castSucc, p)) ∧ Braid.IsPairColouring fun p => f (Fin.last _, p) := by
  rw [isPairColouring_iff, isPairColouring_iff]
  refine ⟨fun h => ⟨fun p q hp hq => h _ _ (Or.inl ⟨rfl, Or.inl rfl, hp, hq⟩), fun l =>
    ⟨fun p q hp hq => ?_, fun p h1 h2 => ?_⟩, fun p q hp hq =>
      h _ _ (Or.inl ⟨rfl, Or.inr rfl, hp, hq⟩)⟩, ?_⟩
  · have hq' : (q : ℕ) = p + 1 := by omega
    exact ⟨h (l.succ, p) (l.succ, q) (Or.inr ⟨l, Or.inl ⟨rfl, Or.inr rfl, hp, hq'⟩⟩),
      h (l.castSucc, p) (l.castSucc, q) (Or.inr ⟨l, Or.inl ⟨rfl, Or.inl rfl, hp, hq'⟩⟩)⟩
  · exact (h (l.castSucc, p) (l.succ, p) (Or.inr ⟨l, Or.inr ⟨rfl, rfl, rfl, h1, h2⟩⟩)).symm
  · rintro ⟨h0, hl, h1⟩ ⟨a, p⟩ ⟨b, q⟩
      (⟨rfl, rfl | rfl, hp, hq⟩ | ⟨l, ⟨rfl, rfl | rfl, hp, hq⟩ | ⟨rfl, rfl, rfl, h2, h3⟩⟩)
    · exact h0 p q hp hq
    · exact h1 p q hp hq
    · exact ((hl l).1 p q hp (by simp only at hp hq; omega)).2
    · exact ((hl l).1 p q hp (by simp only at hp hq; omega)).1
    · exact ((hl l).2 p h2 h3).symm

/-- **The loops of a plat closure.**  The number of loops that the proof finds by stacking the
generators of a word between the caps and the cups is the published number of loops of the plat
closure of the word. -/
theorem platLoops_eq_numLoops (T : List (Fin (2 * n - 1))) : Braid.platLoops n T = numLoops T := by
  classical
  have h : 2 ^ Braid.platLoops n T = 2 ^ numLoops T := by
    refine (Braid.two_pow_platLoops n T).trans ((sum_mul_wordMatrix_mul _ _ _ _ T).trans
      (Eq.trans ?_ ((card_colourings Bool T).trans (by rw [Nat.card_eq_fintype_card]; rfl))))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun f => ?_
    have hcol : ∀ l : Fin T.length, colMatrix Bool (Diagram.cupCapOrId (2 * n) (T[l] : ℕ)).1
        (f l.succ) (f l.castSucc) =
          if Braid.LetterCompat (2 * n) T[l] (f l.succ) (f l.castSucc) then 1 else 0 := fun l => by
      rw [Braid.colMatrix_cupCapOrId_apply (by omega)]
    simp only [hcol]
    rw [Finset.prod_ite_zero, Finset.prod_const_one, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero,
      mul_one, mul_one]
    simp only [forall_piece_iff, and_assoc]
    simp
  exact Nat.pow_right_injective (le_refl 2) h

end Published3.Links.PlatLoops
