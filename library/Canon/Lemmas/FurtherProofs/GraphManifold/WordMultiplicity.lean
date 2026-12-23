/-
The signed count of the generators of a type D structure by the letters of its curves.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge
import Canon.Lemmas.FurtherProofs.GraphManifold.Multiplicity

/-!
# Multiplicities of words

For a type D structure with a parity that is homotopy equivalent to the structure of a simple family
of reduced words, each word has one multiplicity, at most its rank, and the signed count of the
generators in an idempotent is the sum of the signed numbers of letters with these multiplicities.

## Main definitions

* `FurtherProofs.GraphManifold.letterSum`: the letters `d` of a word minus the opposite ones.

## Main results

* `FurtherProofs.GraphManifold.exists_wordMultiplicity`: the multiplicities of the words.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.CurveClassification

/-- The number of letters `d` of a word minus the number of opposite letters. -/
def letterSum {k : ℕ} (w : Fin (k + 1) → ZMod 4) (d : ZMod 4) : ℤ :=
  ∑ i, ((if w i = d then 1 else 0) - if w i = d + 2 then 1 else 0)

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {σ : Fin 4 → G → ZMod 2} {r : ℕ}
  {k rk : Fin r → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4}

/-- **The multiplicities of the words** of a simple family for a structure with a parity. -/
theorem exists_wordMultiplicity (hσ : IsGraded N σ 1 fun _ => 1) (hs : IsSimpleFamily w)
    (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2))
    (h : N.IsHomotopyEquivalent (wordTypeD w hw Φ)) :
    ∃ m : Fin r → ℤ, (∀ c, |m c| ≤ rk c) ∧ ∀ d : ZMod 4,
      ∑ x with N.idem x = sideIdem (inSide d), (-1 : ℤ) ^ (σ (inSide d) x).val =
        ∑ c, m c * letterSum (w c) d := by
  let B := wordBands w hw Φ (wordTypeD w hw Φ) (fun _ => rfl) rfl
  have hB : B.IsSeparated := isSeparated_wordBands w hw Φ _ _ _ hs
  obtain ⟨m, hm, hlink, hflip, hsum⟩ := exists_multiplicity hB h hσ
  have hfalse : ∀ c i, m (⟨c, i⟩, false) = -m (⟨c, i⟩, true) := fun c i => hflip (⟨c, i⟩, true)
  have hnext : ∀ c i, m (⟨c, i + 1⟩, true) = m (⟨c, i⟩, true) := fun c i => by
    have h1 : m (⟨c, i + 1⟩, false) = -m (⟨c, i⟩, true) := hlink (⟨c, i⟩, true)
    rw [hfalse] at h1
    exact neg_injective h1
  have hconst : ∀ c i, m (⟨c, i⟩, true) = m (⟨c, 0⟩, true) := fun c i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← ih, ← hnext c i.castSucc, Fin.coeSucc_eq_succ]
  refine ⟨fun c => m (⟨c, 0⟩, true), fun c => hm (⟨c, 0⟩, true), fun d => ?_⟩
  have key : ∀ p d : ZMod 4,
      (inSide p = inSide d ↔ p = d) ∧ (outSide p = inSide d ↔ p = d + 2) := by
    decide
  rw [hsum, Finset.sum_filter]
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_sigma _).trans ?_)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [letterSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  show (if inSide (w c i) = inSide d then m (⟨c, i⟩, true) else 0) +
    (if outSide (w c i) = inSide d then m (⟨c, i⟩, false) else 0) = _
  simp only [(key _ _).1, (key _ _).2, hfalse, hconst c i]
  split_ifs <;> ring

end FurtherProofs.GraphManifold
