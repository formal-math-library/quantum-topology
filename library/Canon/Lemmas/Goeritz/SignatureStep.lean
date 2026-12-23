/-
The corner signature and the writhe under a crossing change and an oriented smoothing.
-/
import Canon.Lemmas.Goeritz.ResolveSignature
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# The diagram signature in a skein triple

For an oriented diagram of nonzero determinant, minus half the sum of the corner signature and
the writhe plays the part of the signature.  A crossing change and an oriented smoothing move it
as they move the signature of a link, and it gives the phase of the Jones polynomial at
`t^(1/2) = I`.

## Main results

* `Goeritz.exists_jonesAt_eq_zpow_mul_norm`: the phase of the Jones polynomial at `I`.
* `Goeritz.cornerSig_crossingChange_cases`: the corner signature under a crossing change.
* `Goeritz.cornerSig_add_writhe_crossingChange_cases`: a change of a positive crossing.
* `Goeritz.cornerSig_add_writhe_skein_plus`, `Goeritz.cornerSig_add_writhe_skein_minus`: the
  oriented smoothing.
-/

open Diagram

namespace Goeritz

variable {D : PD}

/-- The Jones state sum at `I` is a power of `I` times the sum over the states with one circle. -/
theorem jonesAt_eq_mul_oneCircleSum (o : D.Orientation) (hD : 0 < D.numComponentsB) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.I) :
    LinkPoly.jonesAt x D o =
      Complex.I ^ (3 * (Finset.univ.filter fun c => D.sign o c = 1).card) * oneCircleSum D := by
  have hsq : (x : ℂ) ^ 2 = -1 := by rw [hx, Complex.I_sq]
  have hn : (-1 : ℂ) ^ D.numCrossings = (-1) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
      (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card := by
    rw [← pow_add, LinkPoly.card_pos_add_card_neg D o]
  unfold LinkPoly.jonesAt oneCircleSum
  rw [sum_state_eq_sum_oneCircle hD x hsq, hn, Units.val_inv_eq_inv_val, hx, Complex.inv_I,
    pow_mul, neg_sq, Complex.I_sq, pow_mul Complex.I 3,
    show Complex.I ^ 3 = (-1) * Complex.I by rw [pow_succ, Complex.I_sq], mul_pow]
  have hm : (-1 : ℂ) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
      (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination ((-1 : ℂ) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    Complex.I ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    ∑ s : D.State, Complex.I ^ (Finset.univ.filter fun c => s c = true).card *
      if D.numCircles s = 1 then 1 else 0) * hm

/-- **The phase of the Jones polynomial at `I`.**  If it is not zero, it is its absolute value
times `I` to minus half the sum of the corner signature and the writhe. -/
theorem exists_jonesAt_eq_zpow_mul_norm (o : D.Orientation) (hD : 0 < D.numComponentsB) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.I) (h : LinkPoly.jonesAt x D o ≠ 0) :
    ∃ σ : ℤ, 2 * σ = -(cornerSig D + D.writhe o) ∧
      LinkPoly.jonesAt x D o = Complex.I ^ σ * (‖LinkPoly.jonesAt x D o‖ : ℂ) := by
  have hJ := jonesAt_eq_mul_oneCircleSum o hD x hx
  obtain ⟨k, hk, hval⟩ := exists_oneCircleSum_eq_zpow_mul_norm (D := D) fun h0 => h (by
    rw [hJ, h0, mul_zero])
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  have hpm := LinkPoly.card_pos_add_card_neg D o
  have hw := LinkPoly.writhe_eq_sub D o
  rw [← hp] at hw hpm
  refine ⟨k - p, by omega, ?_⟩
  have hI : Complex.I ^ (3 * p) = Complex.I ^ (-(p : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show 3 * p + p = 4 * p by ring, pow_mul, Complex.I_pow_four, one_pow]
  rw [norm_jonesAt_eq_norm_oneCircleSum o hD x (by rw [hx, Complex.I_sq]), hJ]
  nth_rewrite 1 [hval]
  rw [hI, sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero]
  ring

/-- **A crossing change moves the corner signature by two.** -/
theorem cornerSig_crossingChange_cases (c : D.Crossing) (hD : oneCircleSum D ≠ 0)
    (hD' : oneCircleSum (D.crossingChange c) ≠ 0) :
    cornerSig (D.crossingChange c) = cornerSig D + 2 ∨
      cornerSig (D.crossingChange c) = cornerSig D - 2 := by
  have h := cornerSig_resolve_cases c hD
  have h' := cornerSig_resolve_cases (D := D.crossingChange c) c hD'
  simp only [D.resolve_crossingChange c, Bool.not_false, Bool.not_true] at h'
  rcases h with ⟨hz, e, s⟩ | ⟨hz, e, s⟩ | ⟨hz0, hz1, hc⟩
  · rcases h' with ⟨hz', e', s'⟩ | ⟨-, -, s'⟩ | ⟨hz0', -, -⟩
    · exact absurd (hz'.symm ▸ e) (fun e => hD (norm_eq_zero.1 (by simpa using e.symm)))
    · exact Or.inr (by omega)
    · exact absurd hz hz0'
  · rcases h' with ⟨-, -, s'⟩ | ⟨hz', e', s'⟩ | ⟨-, hz1', -⟩
    · exact Or.inl (by omega)
    · exact absurd (hz'.symm ▸ e) (fun e => hD (norm_eq_zero.1 (by simpa using e.symm)))
    · exact absurd hz hz1'
  · rcases h' with ⟨hz', -⟩ | ⟨hz', -⟩ | ⟨-, -, hc'⟩
    · exact absurd hz' hz0
    · exact absurd hz' hz1
    · rcases hc with ⟨e, s0, s1⟩ | ⟨e, s0, s1⟩ | ⟨e, s0, s1⟩ <;>
        rcases hc' with ⟨e', t1, t0⟩ | ⟨e', t1, t0⟩ | ⟨e', t1, t0⟩ <;>
        omega

/-- **A change of a positive crossing.**  Twice the signature of the diagram, that is minus the
sum of the corner signature and the writhe, does not decrease and grows by at most four. -/
theorem cornerSig_add_writhe_crossingChange_cases (o : D.Orientation) (c : D.Crossing)
    (hc : D.sign o c = 1) (hD : oneCircleSum D ≠ 0)
    (hD' : oneCircleSum (D.crossingChange c) ≠ 0) :
    cornerSig (D.crossingChange c) + (D.crossingChange c).writhe (o.crossingChange c) =
        cornerSig D + D.writhe o ∨
      cornerSig (D.crossingChange c) + (D.crossingChange c).writhe (o.crossingChange c) =
        cornerSig D + D.writhe o - 4 := by
  have h := D.writhe_crossingChange o c
  rw [hc] at h
  rcases cornerSig_crossingChange_cases c hD hD' with h' | h'
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **The oriented smoothing of a positive crossing** moves the sum of the corner signature and
the writhe by two. -/
theorem cornerSig_add_writhe_skein_plus {P M Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple P M Z) (hP : oneCircleSum P.1 ≠ 0) (hZ : oneCircleSum Z.1 ≠ 0) :
    cornerSig Z.1 + Z.1.writhe Z.2 = cornerSig P.1 + P.1.writhe P.2 + 2 ∨
      cornerSig Z.1 + Z.1.writhe Z.2 = cornerSig P.1 + P.1.writhe P.2 - 2 := by
  have hw := h.writhe_zero
  obtain ⟨c, hc, -, o', -, rfl⟩ := h
  have e := PD.orientedState_of_sign_eq_one P.1 P.2 c hc
  simp only at hZ hw ⊢
  have hcs : cornerSig (P.1.resolve c (P.1.orientedState P.2 c)) = cornerSig P.1 - 1 ∨
      cornerSig (P.1.resolve c (P.1.orientedState P.2 c)) = cornerSig P.1 + 3 := by
    rw [e] at hZ ⊢
    rcases cornerSig_resolve_cases c hP with ⟨-, -, hs⟩ | ⟨hz, -⟩ | ⟨-, -, h'⟩
    · exact Or.inl hs
    · exact absurd hz hZ
    · rcases h' with ⟨-, hs, -⟩ | ⟨-, hs, -⟩ | ⟨-, hs, -⟩
      exacts [Or.inl hs, Or.inl hs, Or.inr hs]
  omega

/-- **The oriented smoothing of a negative crossing** moves the sum of the corner signature and
the writhe by two. -/
theorem cornerSig_add_writhe_skein_minus {P M Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple P M Z) (hM : oneCircleSum M.1 ≠ 0) (hZ : oneCircleSum Z.1 ≠ 0) :
    cornerSig Z.1 + Z.1.writhe Z.2 = cornerSig M.1 + M.1.writhe M.2 + 2 ∨
      cornerSig Z.1 + Z.1.writhe Z.2 = cornerSig M.1 + M.1.writhe M.2 - 2 := by
  have hw := h.writhe_zero
  have hw' := h.writhe_minus
  obtain ⟨c, hc, rfl, o', -, rfl⟩ := h
  have e := PD.orientedState_of_sign_eq_one P.1 P.2 c hc
  simp only at hM hZ hw hw' ⊢
  have hcs : cornerSig (P.1.resolve c (P.1.orientedState P.2 c)) =
        cornerSig (P.1.crossingChange c) + 1 ∨
      cornerSig (P.1.resolve c (P.1.orientedState P.2 c)) =
        cornerSig (P.1.crossingChange c) - 3 := by
    rw [e] at hZ ⊢
    have hr := cornerSig_resolve_cases (D := P.1.crossingChange c) c hM
    simp only [P.1.resolve_crossingChange c, Bool.not_false, Bool.not_true] at hr
    rcases hr with ⟨hz, -⟩ | ⟨-, -, hs⟩ | ⟨-, -, h'⟩
    · exact absurd hz hZ
    · exact Or.inl hs
    · rcases h' with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩
      exacts [Or.inl hs, Or.inr hs, Or.inl hs]
  omega

end Goeritz
