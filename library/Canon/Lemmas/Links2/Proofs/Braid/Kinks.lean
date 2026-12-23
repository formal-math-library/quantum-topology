import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.MarkovConj
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.Links2.Proofs.Braid.ParallelCopies
import Canon.Published2.Braid.LabelledStabilisation

/-!
# Kinks in labelled braid words

The proofs about the integrality of link invariants add a positive kink to a strand of a labelled
braid word: the strand runs over the strands behind it to the last place, makes one positive
crossing with a new strand, and runs back.  The official positive stabilisations at this strand are
the same up to conjugation, except that the strand may take any way to the last place.  So they are
the conjugates of the braids with a kink, after a conjugation that keeps the place of the strand.

## Main results

* `Published2.Links.CableWords.isPositiveStabilisationAt_iff`: the positive stabilisations are the
  braids with a kink, up to conjugations before and after.
* `Published2.Links.CableWords.exists_word_addKink`: the word, the labels and the sizes of a
  labelled word with a kink.
-/

noncomputable section

open Garside LMOV.Cable LMOV.Configuration Published2.Braid
open Braid.BraidGroup (inclSucc σNat toPerm)

namespace Published2.Links.CableWords

variable {n : ℕ}

/-- The last place of a braid that has a place `p`. -/
def lastPlace (p : Fin n) : Fin n :=
  ⟨n - 1, Nat.sub_lt p.pos one_pos⟩

/-- The braid that carries the place `p` to the last place, behind the other places. -/
def toLast (p : Fin n) : Braid.BraidGroup n :=
  evalWord (σNat n) (moveUp p (n - 1 - p))

/-- The braid `x` with a positive kink at the place `p`. -/
def kink (p : Fin n) (x : Braid.BraidGroup n) : Braid.BraidGroup (n + 1) :=
  inclSucc n (toLast p) * Braid.BraidGroup.σ (n := n + 1) (lastPlace p) *
    (inclSucc n (toLast p))⁻¹ * inclSucc n x

/-- The value of the opposite word is the inverse. -/
theorem evalWord_invLetters {G : Type*} [Group G] (s : ℕ → G) (w : List (ℕ × Bool)) :
    evalWord s (invLetters w) = (evalWord s w)⁻¹ := by
  induction w with
  | nil => simp [invLetters]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [evalWord_cons, mul_inv_rev, ← ih]
    cases b <;> simp [invLetters]

/-- The braid of a word, from its letters as natural numbers. -/
theorem mk_eq_evalWord (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.mk n (FreeGroup.mk w) = evalWord (σNat n) (letters w) := by
  rw [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk, evalWord, letters, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  obtain ⟨i, b⟩ := l
  cases b <;> simp [Braid.BraidGroup.σNat_val]

/-- The permutation of the braid of a word, from its letters as natural numbers. -/
theorem toPerm_evalWord {w : List (ℕ × Bool)} (hw : IsWordOn n w) (j : Fin n) :
    (toPerm n (evalWord (σNat n) w) j).val = wordPerm w j := by
  induction w with
  | nil => simp [wordPerm]
  | cons l w ih =>
    obtain ⟨hl, hw'⟩ := isWordOn_cons.1 hw
    obtain ⟨i, b⟩ := l
    have hi : i < n - 1 := by
      dsimp only at hl
      omega
    have h : toPerm n (evalLetter (σNat n) (i, b)) = Braid.BraidGroup.adjSwap n ⟨i, hi⟩ := by
      cases b <;> simp [Braid.BraidGroup.σNat_of_lt hi, Braid.BraidGroup.toPerm_σ]
    rw [evalWord_cons, map_mul, Equiv.Perm.mul_apply, h, ← swapPos_val, ih hw', wordPerm_cons,
      Equiv.Perm.mul_apply]

/-- The braid `toLast p` carries the place `p` to the last place. -/
theorem toPerm_toLast (p : Fin n) : toPerm n (toLast p) (lastPlace p) = p := by
  have hp := p.2
  have hU : IsWordOn n (moveUp p (n - 1 - p)) := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hj
    show p + j + 1 < n
    omega
  have h := wordPerm_moveUp_top p (n - 1 - p)
  rw [show (p : ℕ) + (n - 1 - p) = n - 1 by omega] at h
  exact Fin.ext ((toPerm_evalWord hU _).trans h)

/-- The labels of a braid with a kink, along the way of the strand to the last place and over the
new crossing. -/
theorem snoc_comp_toPerm {ι : Type*} {p : Fin n} {u : Braid.BraidGroup n} (hu : toPerm n u p = p)
    (c : Fin n → ι) : (Fin.snoc (c ∘ toPerm n u) (c p) : Fin (n + 1) → ι) ∘
      toPerm (n + 1) (inclSucc n (toLast p) * Braid.BraidGroup.σ (n := n + 1) (lastPlace p)) =
        Fin.snoc (c ∘ toPerm n (u * toLast p)) (c p) := by
  have hG := toPerm_toLast p
  have hi : (lastPlace p).val + 1 = n := Nat.sub_add_cancel p.pos
  funext k
  refine (congrArg (Fin.snoc (α := fun _ => ι) (c ∘ toPerm n u) (c p))
    (Braid.toPerm_inclSucc_mul_σ_apply (toLast p) (lastPlace p) hi true k)).trans ?_
  induction k using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_right, Braid.BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc, hG,
      Fin.snoc_last, Function.comp_apply, hu]
  | cast k =>
    rw [Fin.snoc_castSucc, Function.comp_apply, map_mul, Equiv.Perm.mul_apply]
    obtain rfl | hk := eq_or_ne k (lastPlace p)
    · rw [Equiv.swap_apply_left, Braid.BraidGroup.toPerm_inclSucc_last, Fin.snoc_last, hG, hu]
    · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne hk)
        (Fin.castSucc_lt_last k).ne, Braid.BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc,
        Function.comp_apply]

/-- **Positive stabilisations and kinks.** The positive stabilisations of a labelled braid `x` at
the place `p` are the braids with a kink at `p`, up to two conjugations of labelled braids: one of
`x` by a braid `u` that keeps the place `p`, and one of the braid with the kink. -/
theorem isPositiveStabilisationAt_iff {ι : Type*} (p : Fin n) (x : Braid.BraidGroup n)
    (c : Fin n → ι) (y : Braid.BraidGroup (n + 1)) (d : Fin (n + 1) → ι) :
    IsPositiveStabilisationAt p x c y d ↔
      ∃ (u : Braid.BraidGroup n) (h : Braid.BraidGroup (n + 1)), toPerm n u p = p ∧
        y = h * kink p (u⁻¹ * x * u) * h⁻¹ ∧
        d ∘ toPerm (n + 1) h = Fin.snoc (c ∘ toPerm n u) (c p) := by
  have hG := toPerm_toLast p
  constructor
  · rintro ⟨g, h, hg, ⟨i, hi, e⟩, hd⟩
    obtain rfl : i = lastPlace p := Fin.ext (Nat.eq_sub_of_add_eq hi)
    have hg' : toPerm n g (lastPlace p) = p := by
      rw [← Equiv.Perm.eq_inv_iff_eq]
      exact Fin.ext (by simp only [lastPlace]; omega)
    have hu : toPerm n (g * (toLast p)⁻¹) p = p := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 hG.symm, hg']
    have e' : h⁻¹ * y * h =
        inclSucc n (g⁻¹ * x * g) * Braid.BraidGroup.σ (n := n + 1) (lastPlace p) := by
      simpa using e
    refine ⟨g * (toLast p)⁻¹, h * (inclSucc n (toLast p) *
      Braid.BraidGroup.σ (n := n + 1) (lastPlace p))⁻¹, hu, ?_, ?_⟩
    · rw [show y = h * (h⁻¹ * y * h) * h⁻¹ by group, e', kink]
      simp only [map_mul, map_inv]
      group
    · have h1 := snoc_comp_toPerm hu c
      rw [inv_mul_cancel_right, ← hd] at h1
      rw [map_mul, map_inv, Equiv.Perm.coe_mul, ← Function.comp_assoc, ← h1, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]
  · rintro ⟨u, h, hu, rfl, hd⟩
    refine ⟨u * toLast p, h * (inclSucc n (toLast p) *
      Braid.BraidGroup.σ (n := n + 1) (lastPlace p)), ?_,
      ⟨lastPlace p, Nat.sub_add_cancel p.pos, ?_⟩, ?_⟩
    · rw [map_mul, show (toPerm n u * toPerm n (toLast p))⁻¹ p = lastPlace p by
        rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply, hG, hu]]
      exact Nat.sub_add_cancel p.pos
    · simp only [kink, map_mul, map_inv]
      congr 1
      group
    · rw [map_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, hd, snoc_comp_toPerm hu]

/-- **Kinks.** Let `B` be a labelled word that comes from the braid word `w`, and `p` one of its
places.  The word with a kink at `p` represents the braid with a kink at the place `p`.  Its labels
are those of `B`, and the new strand has the label of the strand at `p`.  The bundle sizes of the
classes stay. -/
theorem exists_word_addKink (B : Bundled) {w : List (Fin (B.k - 1) × Bool)}
    (hw : B.word = letters w) (p : Fin B.k) :
    ∃ v : List (Fin ((B.addKink p).k - 1) × Bool), (B.addKink p).word = letters v ∧
      Braid.BraidGroup.mk (B.addKink p).k (FreeGroup.mk v) =
        kink p (Braid.BraidGroup.mk _ (FreeGroup.mk w)) ∧
      (fun i : Fin (B.k + 1) => (B.addKink p).lab i) =
        Fin.snoc (fun i : Fin B.k => B.lab i) (B.lab p) ∧
      (B.addKink p).size = B.size := by
  have hB : IsWordOn B.k B.word := fun l hl => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hw ▸ hl)
    have := x.1.2
    simp only [Prod.map_fst]
    omega
  have hp := p.2
  have hU : IsWordOn B.k (moveUp p (B.k - 1 - p)) := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hj
    show p + j + 1 < B.k
    omega
  obtain ⟨v, hv⟩ := exists_letters (N := B.k + 1) (u := (B.addKink p).word)
    (isWordOn_append.2 ⟨isWordOn_kinkWord hp, fun l hl => (hB l hl).trans B.k.lt_succ_self⟩)
  refine ⟨v, hv.symm, ?_, ?_, rfl⟩
  · show Braid.BraidGroup.mk (B.k + 1) (FreeGroup.mk v) = _
    rw [kink, toLast, mk_eq_evalWord, mk_eq_evalWord, Braid.BraidGroup.inclSucc_evalWord hU,
      Braid.BraidGroup.inclSucc_evalWord (hw ▸ hB), ← hw, hv]
    show evalWord _ (kinkWord B.k p ++ B.word) = _
    rw [kinkWord, evalWord_append, evalWord_append, evalWord_cons, evalWord_invLetters,
      evalLetter_true, Braid.BraidGroup.σNat_of_lt (by omega), mul_assoc _ _ (_)⁻¹]
    rfl
  · funext j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact if_pos rfl
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact Bundled.lab_addKink_of_lt j.2

end Published2.Links.CableWords
