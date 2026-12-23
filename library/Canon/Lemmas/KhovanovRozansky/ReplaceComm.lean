/-
Exchanges of basis elements in two tensor factors commute up to the signs of both gradings.
-/
import Canon.Lemmas.KhovanovRozansky.ReplaceGen

/-!
# Exchanges in two factors

In the tensor product of the complexes of the pieces of a marked link diagram the exchange of a
basis element in one factor passes that in another with the Koszul signs of the parity and of the
cohomological degree.

## Main results

* `KhovanovRozansky.LinkMarking.replaceGen_replaceGen`
-/

open MatrixFactorization

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

open Classical in
/-- Changing the choice in an earlier factor changes the sign of passing the factors before one. -/
theorem passSign_update_of_ne {r s : m.Position} (γ : m.Index n) (g : FactorGen n (m.kind s))
    (p : ZMod 2) (h : ℤ) :
    m.passSign n r (Function.update γ s g) p h = m.passSign n r γ p h *
      if m.positionEquiv s < m.positionEquiv r then
        paritySign (p * (genParity n (m.kind s) g - genParity n (m.kind s) (γ s))) *
          (h * (genHeight n (m.kind s) g - genHeight n (m.kind s) (γ s))).negOnePow
      else 1 := by
  have key : ∀ {A : Type} [AddCommGroup A] (F : ∀ t, FactorGen n (m.kind t) → A),
      (∑ t, if m.positionEquiv t < m.positionEquiv r then F t (Function.update γ s g t) else 0) =
        (∑ t, if m.positionEquiv t < m.positionEquiv r then F t (γ t) else 0) +
          if m.positionEquiv s < m.positionEquiv r then F s g - F s (γ s) else 0 := by
    intro A _ F
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · rw [Function.update_self]
      split_ifs <;> simp
    · intro t _ ht
      rw [Function.update_of_ne ht, sub_self]
    · exact fun hs => absurd (Finset.mem_univ s) hs
  have hadd (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
    revert a b
    decide
  rw [passSign, passSign, key fun t => genParity n (m.kind t), key fun t => genHeight n (m.kind t),
    mul_add, mul_add, hadd, Int.negOnePow_add, Units.val_mul]
  split_ifs
  · ring
  · simp [paritySign]

open Classical in
/-- Exchanges in two factors commute up to the Koszul signs of their parities and degrees. -/
theorem replaceGen_replaceGen {r s : m.Position} (hrs : r ≠ s) (a b : FactorGen n (m.kind r))
    (c d : FactorGen n (m.kind s)) (v : m.Chain n) :
    m.replaceGen n r a b (m.replaceGen n s c d v) =
      (paritySign ((genParity n (m.kind r) a + genParity n (m.kind r) b) *
          (genParity n (m.kind s) c + genParity n (m.kind s) d)) *
        ((genHeight n (m.kind r) b - genHeight n (m.kind r) a) *
          (genHeight n (m.kind s) d - genHeight n (m.kind s) c)).negOnePow : ℤ) •
        m.replaceGen n s c d (m.replaceGen n r a b v) := by
  have hsub (x y : ZMod 2) : x - y = x + y := by
    revert x y
    decide
  have hsq (x : ZMod 2) : paritySign x * paritySign x = 1 := by
    revert x
    decide
  have hsq' (x : ℤ) : (x.negOnePow : ℤ) * x.negOnePow = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨x, rfl⟩, Units.val_one]
  ext1 γ
  rw [Finsupp.smul_apply, replaceGen_apply, replaceGen_apply, replaceGen_apply, replaceGen_apply,
    Function.update_of_ne hrs.symm, Function.update_of_ne hrs]
  by_cases hb : γ r = b
  · by_cases hd : γ s = d
    · rw [if_pos hb, if_pos hd, if_pos hd, if_pos hb, smul_smul, smul_smul, smul_smul,
        Function.update_comm hrs.symm, passSign_update_of_ne, passSign_update_of_ne, hb, hd, hsub,
        hsub]
      refine congrArg (· • _) ?_
      set P := genParity n (m.kind r) a + genParity n (m.kind r) b
      set P' := genParity n (m.kind s) c + genParity n (m.kind s) d
      set H := genHeight n (m.kind r) b - genHeight n (m.kind r) a with hH
      set H' := genHeight n (m.kind s) d - genHeight n (m.kind s) c with hH'
      have e₁ : (H' * (genHeight n (m.kind r) a - genHeight n (m.kind r) b)).negOnePow =
          (H * H').negOnePow := by
        rw [← neg_sub, ← hH, mul_neg, Int.negOnePow_neg, mul_comm]
      have e₂ : (H * (genHeight n (m.kind s) c - genHeight n (m.kind s) d)).negOnePow =
          (H * H').negOnePow := by
        rw [← neg_sub, ← hH', mul_neg, Int.negOnePow_neg]
      rw [e₁, e₂, mul_comm P']
      rcases lt_or_gt_of_ne (m.positionEquiv.injective.ne hrs) with h | h
      · rw [if_pos h, if_neg h.not_gt]
        ring
      · rw [if_pos h, if_neg h.not_gt]
        linear_combination -(m.passSign n r γ P H * m.passSign n s γ P' H') *
          (hsq (P * P') * ((H * H').negOnePow * (H * H').negOnePow : ℤ) + hsq' (H * H'))
    · simp [hd]
  · simp [hb]

end KhovanovRozansky.LinkMarking
