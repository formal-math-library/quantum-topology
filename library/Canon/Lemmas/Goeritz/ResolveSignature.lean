/-
The corner signature at a resolved crossing and the phase of the state sum at minus one.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Goeritz.TaitForms
import Canon.Lemmas.LinkPoly.JonesTree
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Khovanov.ResolveLift
import Mathlib.Analysis.Complex.Basic

/-!
# The corner signature at a resolved crossing

At `t = -1` only the states with one circle count in the Jones state sum; their sum
`Goeritz.oneCircleSum` has as absolute value the determinant.  For a diagram `D` with a crossing
whose smoothings `D₀`, `D₁` and itself have nonzero sums, the largest of the three absolute
values is the sum of the other two.  If it is that of `D`, the corner signature of `D₀` is one
less and that of `D₁` one more than that of `D`.

The proof uses the two checkerboard graphs: the determinants of their rooted Laplacians are the
state sums, a smoothing deletes an edge of one and contracts it in the other, and the signatures
of the two forms differ by the sum of the weights when the determinant is not zero.

## Main results

* `Goeritz.norm_jonesAt_eq_norm_oneCircleSum`: the absolute value of the Jones polynomial at `-1`.
* `Goeritz.checkerSig_sub_checkerSig_not`: the two checkerboard signatures.
* `Goeritz.cornerSig_resolve_of_norm_add`: the corner signatures at a crossing where the
  determinant is additive.
* `Goeritz.cornerSig_resolve_cases`: all cases of a crossing.
* `Goeritz.exists_oneCircleSum_eq_zpow_mul_norm`: the phase of the state sum.
-/

open Diagram Matrix Module Function

namespace Goeritz

/-- The sum, over the states with one circle, of `I` to the number of `B`-smoothings: the state
sum of the Jones polynomial at `t = -1` without its orientation factor. -/
noncomputable def oneCircleSum (D : PD) : ℂ :=
  ∑ s : D.State, Complex.I ^ (Finset.univ.filter fun c => s c = true).card *
    if D.numCircles s = 1 then 1 else 0

variable {D : PD}

/-- At a square root of `-1` only the states with one circle count in the Jones state sum. -/
theorem sum_state_eq_sum_oneCircle (hD : 0 < D.numComponentsB) (x : ℂˣ)
    (hx : (x : ℂ) ^ 2 = -1) :
    ∑ s : D.State, (x : ℂ) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ)) ^ (D.numCircles s - 1) =
      ∑ s : D.State, (x : ℂ) ^ (Finset.univ.filter fun c => s c = true).card *
        if D.numCircles s = 1 then 1 else 0 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := D.one_le_numCircles hD s
  rw [show -(x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ) = 0 by
    rw [Units.inv_eq_of_mul_eq_one_right (a := -(x : ℂ)) (by linear_combination -hx)]; ring]
  congr 1
  by_cases h : D.numCircles s = 1
  · rw [if_pos h, h, Nat.sub_self, pow_zero]
  · rw [if_neg h, zero_pow (by omega)]

/-- The absolute value of the Jones polynomial at a square root of `-1`. -/
theorem norm_jonesAt_eq_norm_oneCircleSum (o : D.Orientation) (hD : 0 < D.numComponentsB)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    ‖LinkPoly.jonesAt x D o‖ = ‖oneCircleSum D‖ := by
  have hn : ‖(x : ℂ)‖ = 1 := by
    have h := congrArg norm hx
    rw [norm_pow, norm_neg, norm_one] at h
    exact (sq_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (x : ℂ)])
  unfold LinkPoly.jonesAt
  rw [sum_state_eq_sum_oneCircle hD x hx]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hn,
    Units.val_inv_eq_inv_val, norm_inv, inv_one]
  unfold oneCircleSum
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (x : ℂ) ^ 2 = Complex.I ^ 2 by rw [hx, Complex.I_sq])
    with h | h
  · rw [h]
  · rw [h, ← Complex.norm_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow, map_neg, Complex.conj_I, neg_neg]
    split_ifs <;> simp

/-- A nonzero sum of a diagram with a crossing leaves no room for components without
crossings. -/
theorem loops_eq_zero_of_oneCircleSum_ne_zero (h : oneCircleSum D ≠ 0) (c : D.Crossing) :
    D.loops = 0 := by
  by_contra hl
  refine h (Finset.sum_eq_zero fun s _ => ?_)
  have h1 : 1 ≤ StateCircles.numCircles D.edge (D.smooth s) := by
    have : Nonempty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨Quotient.mk _ (c, 0)⟩
    have : Finite (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      Finite.of_surjective _ Quotient.mk_surjective
    exact Nat.card_pos
  rw [if_neg (by rw [D.numCircles_eq]; omega), mul_zero]

/-- The sum splits at a crossing. -/
theorem oneCircleSum_eq_add (c : D.Crossing) :
    oneCircleSum D =
      oneCircleSum (D.resolve c false) + Complex.I * oneCircleSum (D.resolve c true) := by
  have h := D.sum_state_resolve (1 : ℂ) Complex.I (fun k => if k = 1 then 1 else 0) c
  simpa [oneCircleSum] using h

/-- The states with the value `e` at a crossing give the sum of that smoothing. -/
theorem sum_ite_state_eq_oneCircleSum (c : D.Crossing) (e : Bool) :
    ∑ s : D.State, (if s c = e then Complex.I ^ (Finset.univ.filter fun k => s k = true).card *
        (if D.numCircles s = 1 then 1 else 0) else 0) =
      (if e = true then Complex.I else 1) * oneCircleSum (D.resolve c e) := by
  rw [oneCircleSum, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => fun i => s (PD.skip c i)) (fun t _ => D.insertState c e t)
    (fun s _ => Finset.mem_univ _)
    (fun t _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, D.insertState_self c e t⟩)
    (fun s hs => ?_) (fun t _ => D.insertState_comp_skip c e t) (fun s hs => ?_)
  · funext k
    by_cases hk : k = c
    · subst hk
      rw [D.insertState_self, (Finset.mem_filter.1 hs).2]
    · obtain ⟨j, rfl⟩ : ∃ j, PD.skip c j = k := ⟨PD.unskip c k hk, PD.skip_unskip c k hk⟩
      exact D.insertState_skip c e _ j
  · have hsc := (Finset.mem_filter.1 hs).2
    rw [KhovanovB.card_filter_of_skip c e s (fun i => s (PD.skip c i)) hsc (fun _ => rfl),
      D.numCircles_resolve_of_eq c e s hsc]
    cases e <;> simp [pow_succ'] <;> rfl

section Trees

variable {χ : D.Dart → Bool} {V : Type*} [Fintype V] [DecidableEq V] {r : D.Dart → V}

/-- **The weighted sum over the one-circle states is a determinant.**  A factor `f` at the
crossings where a state differs from the state of the colouring multiplies the weights. -/
theorem sum_oneCircle_select (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (hl : D.loops = 0)
    (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r) (r₀ : V)
    (f : D.Crossing → ℝ) :
    ∑ s : D.State, Complex.I ^ (Finset.univ.filter fun k => s k = true).card *
        (if D.numCircles s = 1 then 1 else 0) *
        ((∏ k ∈ Finset.univ.filter fun k => s k ≠ D.checkerState χ k, f k : ℝ) : ℂ) =
      Complex.I ^ ((Finset.univ.filter fun k => D.checkerState χ k = true).card +
          (Fintype.card V - 1)) *
        ((fixMatrix (fun i => i = r₀) (MatrixTree.laplacian (fun k => r (k, 0)) (fun k => r (k, 2))
          fun k => stateWeight (D.checkerState χ k) * f k)).det : ℂ) := by
  classical
  let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hinv : ((x⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp [x]
  have hdet := MatrixTree.det_of_ite_laplacian (fun k : D.Crossing => r (k, 0))
    (fun k => r (k, 2)) r₀ (fun k => stateWeight (D.checkerState χ k) * f k)
  have hfix : fixMatrix (fun i => i = r₀) (MatrixTree.laplacian (fun k => r (k, 0))
      (fun k => r (k, 2)) fun k => stateWeight (D.checkerState χ k) * f k) =
      Matrix.of fun i j => if i = r₀ ∨ j = r₀ then (if i = j then 1 else 0)
        else MatrixTree.laplacian (fun k => r (k, 0)) (fun k => r (k, 2))
          (fun k => stateWeight (D.checkerState χ k) * f k) i j := rfl
  rw [hfix, hdet, Complex.ofReal_sum, Finset.mul_sum]
  unfold MatrixTree.spanningTrees
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (D.checkerEquiv χ) _ _ fun s => ?_
  have hflip : D.checkerFlip χ (D.checkerEquiv χ s) = s := (D.checkerEquiv χ).left_inv s
  have hT : (D.checkerEquiv χ s) = Finset.univ.filter fun k => s k ≠ D.checkerState χ k := rfl
  have hc := D.numCircles_checkerFlip h1 h2 (D.checkerEquiv χ s)
  have e := hr.natCard_quotient_add (D.checkerEquiv χ s)
  rw [Nat.card_eq_fintype_card (α := V)] at e
  have hV := hr.card_eq hs
  have ev := D.numCircles_eq (D.checkerState χ)
  have htree := MatrixTree.card_add_two_mul_natCard_quotient_eq_iff
    (s := fun k : D.Crossing => r (k, 0)) (t := fun k => r (k, 2)) (S := D.checkerEquiv χ s)
    (p := fun a b => ∃ k ∈ D.checkerEquiv χ s, a = r (k, 0) ∧ b = r (k, 2))
    (by rintro a b ⟨k, hk, rfl, rfl⟩; exact ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
    fun k hk => Relation.EqvGen.rel _ _ ⟨k, hk, rfl, rfl⟩
  rw [hflip] at hc
  have hone : D.numCircles s = 1 ↔ MatrixTree.IsSpanningTree (fun k : D.Crossing => r (k, 0))
      (fun k => r (k, 2)) (D.checkerEquiv χ s) := by
    rw [← htree]
    omega
  by_cases h : D.numCircles s = 1
  · have hcard : (D.checkerEquiv χ s).card = Fintype.card V - 1 := by
      have := (hone.1 h).1
      omega
    have hpow := LinkPoly.pow_card_filter_checkerFlip D χ x (D.checkerEquiv χ s)
    rw [hflip] at hpow
    have hpow' : Complex.I ^ (Finset.univ.filter fun k => s k = true).card =
        Complex.I ^ (Finset.univ.filter fun k => D.checkerState χ k = true).card *
          (Complex.I ^ (Fintype.card V - 1) *
            ∏ k ∈ D.checkerEquiv χ s, (stateWeight (D.checkerState χ k) : ℂ)) := by
      refine hpow.trans ?_
      rw [← hcard, show Complex.I ^ (D.checkerEquiv χ s).card =
        ∏ _k ∈ D.checkerEquiv χ s, Complex.I from (Finset.prod_const _).symm,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hinv]
      cases D.checkerState χ k <;> simp [stateWeight, x]
    rw [if_pos h, if_pos (hone.1 h), mul_one, hpow', ← hT]
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hone.2 h')), mul_zero, zero_mul]

variable (c : D.Crossing)

/-- The selection of the states that keep the smoothing of the colouring at `c`. -/
theorem prod_update_one_zero (s : D.State) :
    ((∏ k ∈ Finset.univ.filter fun k => s k ≠ D.checkerState χ k,
        update (fun _ => (1 : ℝ)) c 0 k : ℝ) : ℂ) =
      if s c = D.checkerState χ c then 1 else 0 := by
  by_cases h : s c = D.checkerState χ c
  · rw [if_pos h, Finset.prod_eq_one]
    · simp
    · intro k hk
      exact update_of_ne (fun (e : k = c) => (Finset.mem_filter.1 hk).2 (e ▸ h)) _ _
  · rw [if_neg h, Finset.prod_eq_zero (i := c) (by simp [h]) (update_self _ _ _)]
    simp

end Trees

section Step

variable {χ : D.Dart → Bool}

/-- **One edge of one checkerboard graph.**  Let the state of the colouring have the smoothing
`e` at `c`, and let `e'` be the other.  If the sum of the contracted diagram `D.resolve c e'` is
zero, deleting the edge keeps the absolute value and the signature; otherwise there is `σ` with
`|σ|` and `|σ - w|` the ratios of the absolute values to that of the contraction, `w` the weight
of the edge, whose signs give the signatures. -/
theorem checkerSig_step (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (hD : oneCircleSum D ≠ 0) (c : D.Crossing) {e e' : Bool}
    (he : D.checkerState χ c = e) (he' : e' = !e) :
    (oneCircleSum (D.resolve c e') = 0 →
      ‖oneCircleSum (D.resolve c e)‖ = ‖oneCircleSum D‖ ∧
        checkerSig (D.resolve c e) (resolveColour χ c e) = checkerSig D χ) ∧
    (oneCircleSum (D.resolve c e') ≠ 0 → ∃ σ : ℝ,
      |σ| * ‖oneCircleSum (D.resolve c e')‖ = ‖oneCircleSum D‖ ∧
      |σ - stateWeight e| * ‖oneCircleSum (D.resolve c e')‖ = ‖oneCircleSum (D.resolve c e)‖ ∧
      checkerSig D χ = checkerSig (D.resolve c e') (resolveColour χ c e') +
        ((SignType.sign σ : SignType) : ℤ) ∧
      checkerSig (D.resolve c e) (resolveColour χ c e) =
        checkerSig (D.resolve c e') (resolveColour χ c e') +
          ((SignType.sign (σ - stateWeight e) : SignType) : ℤ)) := by
  classical
  subst he' he
  set t := D.checkerState χ with ht
  have hl := loops_eq_zero_of_oneCircleSum_ne_zero hD c
  let r : D.Dart → {d : D.Dart // D.IsFirstOnCircle t d} :=
    fun d => ⟨D.circleRoot t d, D.isFirstOnCircle_circleRoot t d⟩
  have hr : D.IsCircleLabel t r := fun d d' => by
    rw [Subtype.mk.injEq]
    exact D.circleRoot_eq_iff t d d'
  have hs : Surjective r := fun v => ⟨v.1, Subtype.ext ((D.circleRoot_eq_self_iff t v.1).2 v.2)⟩
  set u : D.Crossing → {d : D.Dart // D.IsFirstOnCircle t d} := fun k => r (k, 0) with hu
  set v : D.Crossing → {d : D.Dart // D.IsFirstOnCircle t d} := fun k => r (k, 2) with hv
  let w : D.Crossing → ℝ := fun k => stateWeight (t k)
  let P : {d : D.Dart // D.IsFirstOnCircle t d} → Prop := fun i => i = v c
  set N : ℕ := (Finset.univ.filter fun k => t k = true).card +
    (Fintype.card {d : D.Dart // D.IsFirstOnCircle t d} - 1)
  have htot : oneCircleSum D =
      Complex.I ^ N * ((fixMatrix P (MatrixTree.laplacian u v w)).det : ℂ) := by
    have h := sum_oneCircle_select h1 h2 hl hr hs (v c) (fun _ => 1)
    simpa [oneCircleSum, w, P, u, v, N] using h
  have hupd : (fun k => w k * update (fun _ => (1 : ℝ)) c 0 k) = update w c 0 := by
    funext k
    by_cases hk : k = c
    · subst hk; simp
    · simp [hk]
  have hdel : (if t c = true then Complex.I else 1) * oneCircleSum (D.resolve c (t c)) =
      Complex.I ^ N * ((fixMatrix P (MatrixTree.laplacian u v (update w c 0))).det : ℂ) := by
    rw [← sum_ite_state_eq_oneCircleSum, ← hupd]
    refine Eq.trans ?_ (sum_oneCircle_select h1 h2 hl hr hs (v c) (update (fun _ => 1) c 0))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [prod_update_one_zero c s]
    by_cases h : s c = D.checkerState χ c <;> simp [h, t]
  have hcon : (if (!t c) = true then Complex.I else 1) * oneCircleSum (D.resolve c (!t c)) =
      Complex.I ^ N * (((fixMatrix P (MatrixTree.laplacian u v w)).det -
        (fixMatrix P (MatrixTree.laplacian u v (update w c 0))).det : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, mul_sub, ← htot, ← hdel, oneCircleSum_eq_add c]
    cases t c <;> simp
  have nA : ‖oneCircleSum D‖ = |(fixMatrix P (MatrixTree.laplacian u v w)).det| := by
    rw [htot]; simp
  have nB : ‖oneCircleSum (D.resolve c (t c))‖ =
      |(fixMatrix P (MatrixTree.laplacian u v (update w c 0))).det| := by
    have h := congrArg norm hdel
    rcases Bool.eq_false_or_eq_true (t c) with h' | h' <;> simp [h'] at h ⊢ <;> exact h
  have nC : ‖oneCircleSum (D.resolve c (!t c))‖ =
      |(fixMatrix P (MatrixTree.laplacian u v w)).det -
        (fixMatrix P (MatrixTree.laplacian u v (update w c 0))).det| := by
    have h := congrArg norm hcon
    rcases Bool.eq_false_or_eq_true (t c) with h' | h' <;>
      simp [h', -Complex.ofReal_sub] at h ⊢ <;> exact h
  have hform : checkerSig D χ = sig (edgeForm u v w) := checkerSig_eq hr
  have hdelForm : checkerSig (D.resolve c (t c)) (resolveColour χ c (t c)) =
      sig (edgeForm u v (update w c 0)) := checkerSig_resolve_self c hr
  by_cases hab : u c = v c
  · -- the edge is a loop
    have hlap : MatrixTree.laplacian u v (update w c 0) = MatrixTree.laplacian u v w := by
      ext i j
      simp only [MatrixTree.laplacian, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = c
      · subst hk; simp [MatrixTree.inc, hab]
      · simp [hk]
    rw [hlap] at nB nC
    rw [sub_self, abs_zero] at nC
    refine ⟨fun _ => ⟨nB.trans nA.symm, ?_⟩, fun hne => absurd (norm_eq_zero.1 nC) hne⟩
    rw [hdelForm, hform]
    congr 1
    refine QuadraticMap.ext fun y => ?_
    rw [edgeForm_update, hab]
    ring
  · have hb : P (v c) := rfl
    have ha : ¬ P (u c) := hab
    have hP : ∀ i, P i → i = v c ∨ ∀ k, u k ≠ i ∧ v k ≠ i := fun i hi => Or.inl hi
    set C := (fixMatrix (fun i => P i ∨ i = u c) (MatrixTree.laplacian u v w)).det with hCdef
    have hdd : (fixMatrix P (MatrixTree.laplacian u v (update w c 0))).det =
        (fixMatrix P (MatrixTree.laplacian u v w)).det - w c * C := by
      rw [det_fixed_delete u v w hab hb ha 0]
      ring
    have habs : |w c| = 1 := by
      simp only [w, stateWeight]
      split_ifs <;> simp
    rw [hdd, show (fixMatrix P (MatrixTree.laplacian u v w)).det -
      ((fixMatrix P (MatrixTree.laplacian u v w)).det - w c * C) = w c * C by ring, abs_mul,
      habs, one_mul] at nC
    refine ⟨fun h0 => ?_, fun hne => ?_⟩
    · have hC : C = 0 := by
        rw [h0, norm_zero] at nC
        exact abs_eq_zero.1 nC.symm
      have hA : (fixMatrix P (MatrixTree.laplacian u v w)).det ≠ 0 := fun h => hD (by
        rw [← norm_eq_zero, nA, h, abs_zero])
      refine ⟨?_, ?_⟩
      · rw [nB, nA, hdd, hC, mul_zero, sub_zero]
      · rw [hdelForm, hform]
        exact sig_edgeForm_delete_of_det_eq_zero u v w hb hP hC hA
    · have hC : C ≠ 0 := fun h => hne (by rw [← norm_eq_zero, nC, h, abs_zero])
      obtain ⟨σ, hσ, hsL, hsD⟩ := exists_pivot_signature u v w hab hb ha hP hC
      refine ⟨σ, ?_, ?_, ?_, ?_⟩
      · rw [nC, nA, hσ, abs_mul]
      · rw [nC, nB, hdd, hσ, ← sub_mul, abs_mul]
      · rw [hform, hsL, checkerSig_resolve_not c h1 h2 hr hab]
      · rw [hdelForm, hsD, checkerSig_resolve_not c h1 h2 hr hab]

end Step

/-- The signs of two numbers that differ by `η = ± 1`, from their absolute values. -/
theorem sign_cases_of_abs {η σ A B C : ℝ} (hη : η = 1 ∨ η = -1) (hA : 0 < A) (hB : 0 < B)
    (_hC : 0 < C) (h1 : |σ| * C = A) (h2 : |σ - η| * C = B) :
    (A = B + C ∧ ((SignType.sign σ : SignType) : ℝ) = η ∧
        ((SignType.sign (σ - η) : SignType) : ℝ) = η) ∨
      (C = A + B ∧ ((SignType.sign σ : SignType) : ℝ) = η ∧
        ((SignType.sign (σ - η) : SignType) : ℝ) = -η) ∨
      (B = A + C ∧ ((SignType.sign σ : SignType) : ℝ) = -η ∧
        ((SignType.sign (σ - η) : SignType) : ℝ) = -η) := by
  have hσ : σ ≠ 0 := fun h => by rw [h, abs_zero, zero_mul] at h1; linarith
  have hσ' : σ - η ≠ 0 := fun h => by rw [h, abs_zero, zero_mul] at h2; linarith
  rcases hη with rfl | rfl <;> rcases lt_or_gt_of_ne hσ with hs | hs <;>
    rcases lt_or_gt_of_ne hσ' with hs' | hs' <;>
    simp only [sign_pos, sign_neg, hs, hs', abs_of_pos, abs_of_neg, SignType.coe_one,
      SignType.coe_neg_one, neg_neg] at h1 h2 ⊢ <;>
    first
      | exact Or.inl ⟨by nlinarith, trivial, trivial⟩
      | exact Or.inr (Or.inl ⟨by nlinarith, trivial, trivial⟩)
      | exact Or.inr (Or.inr ⟨by nlinarith, trivial, trivial⟩)
      | (exfalso; linarith)

/-- The weight of a smoothing is `± 1`, and that of the other smoothing is its opposite. -/
theorem stateWeight_cases (b : Bool) :
    (stateWeight b = 1 ∨ stateWeight b = -1) ∧ stateWeight (!b) = -stateWeight b := by
  cases b <;> simp [stateWeight]

/-- Rewriting the inherited colouring of the opposite colour. -/
theorem resolveColour_not (χ : D.Dart → Bool) (c : D.Crossing) (e : Bool) :
    resolveColour (fun d => !χ d) c e = fun x => !resolveColour χ c e x :=
  rfl

/-- **The two checkerboard signatures.**  If the determinant is not zero, the signature of the
graph of one colour exceeds that of the other by the sum of the weights of its edges. -/
theorem checkerSig_sub_checkerSig_not {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (hD : oneCircleSum D ≠ 0) :
    ((checkerSig D χ : ℝ) - checkerSig D fun d => !χ d) =
      ∑ k, stateWeight (D.checkerState χ k) := by
  suffices H : ∀ n (D : PD) (χ : D.Dart → Bool), (∀ d, χ (D.rot (D.edge d)) = χ d) →
      (∀ d, χ (D.edge d) = !χ d) → oneCircleSum D ≠ 0 → D.numCrossings = n →
      ((checkerSig D χ : ℝ) - checkerSig D fun d => !χ d) =
        ∑ k, stateWeight (D.checkerState χ k) from H _ D χ h1 h2 hD rfl
  clear! D
  intro n
  induction n with
  | zero =>
    intro D χ h1 h2 hD hn
    have : IsEmpty D.Crossing := ⟨fun k => (hn ▸ k : Fin 0).elim0⟩
    have h0 : ∀ η : D.Dart → Bool, checkerSig D η = 0 := by
      intro η
      unfold checkerSig taitForm edgeForm
      rw [Finset.univ_eq_empty, Finset.sum_empty, sig_zero]
    simp [h0]
  | succ n ih =>
    intro D χ h1 h2 hD hn
    obtain ⟨c⟩ : Nonempty D.Crossing := ⟨⟨0, by omega⟩⟩
    obtain ⟨h1', h2'⟩ := not_checkerboard h1 h2
    set e := D.checkerState χ c with he
    obtain ⟨hz, hnz⟩ := checkerSig_step h1 h2 hD c (e := e) (e' := !e) rfl rfl
    obtain ⟨hz', hnz'⟩ := checkerSig_step (χ := fun d => !χ d) h1' h2' hD c (e := !e) (e' := e)
      (by rw [checkerState_not]; rfl) (Bool.not_not e).symm
    simp only [resolveColour_not] at hz' hnz'
    have hsum : ∀ e₀, ∑ k, stateWeight (D.checkerState χ k) = stateWeight e +
        ∑ i, stateWeight ((D.resolve c e₀).checkerState (resolveColour χ c e₀) i) := fun e₀ => by
      rw [sum_crossing_skip c e₀]
      rfl
    have hn' : ∀ e₀, (D.resolve c e₀).numCrossings = n := fun e₀ => by
      show D.numCrossings - 1 = n
      omega
    have IH : ∀ e₀, oneCircleSum (D.resolve c e₀) ≠ 0 →
        ((checkerSig (D.resolve c e₀) (resolveColour χ c e₀) : ℝ) -
          checkerSig (D.resolve c e₀) fun x => !resolveColour χ c e₀ x) =
        ∑ i, stateWeight ((D.resolve c e₀).checkerState (resolveColour χ c e₀) i) := fun e₀ h =>
      ih _ _ (resolveColour_checkerboard c e₀ h1 h2).1 (resolveColour_checkerboard c e₀ h1 h2).2
        h (hn' e₀)
    obtain ⟨hw, hw'⟩ := stateWeight_cases e
    have hA : 0 < ‖oneCircleSum D‖ := norm_pos_iff.2 hD
    by_cases hC : oneCircleSum (D.resolve c (!e)) = 0
    · obtain ⟨hBA, hdelsig⟩ := hz hC
      have hB : oneCircleSum (D.resolve c e) ≠ 0 := by
        rw [← norm_ne_zero_iff, hBA]; exact hA.ne'
      obtain ⟨σ, hσ1, hσ2, hsig, -⟩ := hnz' hB
      rw [hC, norm_zero, hw', sub_neg_eq_add] at hσ2
      have hσ : σ = -stateWeight e := by
        rcases mul_eq_zero.1 hσ2 with h | h
        · linarith [abs_eq_zero.1 h]
        · exact absurd (norm_eq_zero.1 h) hB
      have hs : ((SignType.sign σ : SignType) : ℝ) = -stateWeight e := by
        rw [hσ]; rcases hw with h | h <;> simp [h]
      rw [hsum e, ← IH e hB, ← hdelsig, hsig]
      push_cast
      rw [hs]
      ring
    · obtain ⟨σ, hσ1, hσ2, hsig, hdelsig⟩ := hnz hC
      by_cases hB : oneCircleSum (D.resolve c e) = 0
      · obtain ⟨-, hdel'⟩ := hz' hB
        rw [hB, norm_zero] at hσ2
        have hσ : σ = stateWeight e := by
          rcases mul_eq_zero.1 hσ2 with h | h
          · linarith [abs_eq_zero.1 h]
          · exact absurd (norm_eq_zero.1 h) hC
        have hs : ((SignType.sign σ : SignType) : ℝ) = stateWeight e := by
          rw [hσ]; rcases hw with h | h <;> simp [h]
        rw [hsum (!e), ← IH (!e) hC, ← hdel', hsig]
        push_cast
        rw [hs]
        ring
      · obtain ⟨σ', hσ1', hσ2', hsig', hdel'⟩ := hnz' hB
        rw [hsum (!e), ← IH (!e) hC, hsig, hsig', hdel']
        push_cast
        have hB' := norm_pos_iff.2 hB
        have hC' := norm_pos_iff.2 hC
        rcases sign_cases_of_abs hw hA hB' hC' hσ1 hσ2 with
          ⟨e1, s1, -⟩ | ⟨e1, s1, -⟩ | ⟨e1, s1, -⟩ <;>
        rcases sign_cases_of_abs (stateWeight_cases (!e)).1 hA hC' hB' hσ1' hσ2' with
          ⟨f1, t1, t2⟩ | ⟨f1, t1, t2⟩ | ⟨f1, t1, t2⟩ <;>
        first
          | (exfalso; linarith)
          | (rw [hw'] at t1 t2 ⊢; rw [s1, t1, t2]; ring)

/-- The corner signature from one checkerboard graph, when the determinant is not zero. -/
theorem cornerSig_eq_of_oneCircleSum_ne_zero {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (hD : oneCircleSum D ≠ 0) :
    (cornerSig D : ℝ) = ∑ k, stateWeight (D.checkerState χ k) - 2 * checkerSig D χ := by
  rw [cornerSig_eq_neg_checkerSig_add h1 h2, ← checkerSig_sub_checkerSig_not h1 h2 hD]
  push_cast
  ring

/-- Every crossing has a checkerboard colouring whose state has the `0`-smoothing there. -/
theorem exists_checkerboard_false (c : D.Crossing) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.rot (D.edge d)) = χ d) ∧ (∀ d, χ (D.edge d) = !χ d) ∧
      D.checkerState χ c = false := by
  obtain ⟨χ, h1, h2⟩ := PD.IsPlanar.exists_checkerboard D.isPlanar
  cases h : D.checkerState χ c
  · exact ⟨χ, h1, h2, h⟩
  · obtain ⟨h1', h2'⟩ := not_checkerboard h1 h2
    exact ⟨_, h1', h2', by rw [checkerState_not, PD.compState, h]; rfl⟩

/-- **The corner signatures at a crossing.**  If the sum of `D` is not zero: with one smoothing
of sum zero, the other signature is known; with none, the largest absolute value is the sum of
the other two and decides both signatures. -/
theorem cornerSig_resolve_cases (c : D.Crossing) (hD : oneCircleSum D ≠ 0) :
    (oneCircleSum (D.resolve c true) = 0 ∧
        ‖oneCircleSum (D.resolve c false)‖ = ‖oneCircleSum D‖ ∧
        cornerSig (D.resolve c false) = cornerSig D - 1) ∨
    (oneCircleSum (D.resolve c false) = 0 ∧
        ‖oneCircleSum (D.resolve c true)‖ = ‖oneCircleSum D‖ ∧
        cornerSig (D.resolve c true) = cornerSig D + 1) ∨
    (oneCircleSum (D.resolve c false) ≠ 0 ∧ oneCircleSum (D.resolve c true) ≠ 0 ∧
      ((‖oneCircleSum D‖ =
            ‖oneCircleSum (D.resolve c false)‖ + ‖oneCircleSum (D.resolve c true)‖ ∧
          cornerSig (D.resolve c false) = cornerSig D - 1 ∧
          cornerSig (D.resolve c true) = cornerSig D + 1) ∨
        (‖oneCircleSum (D.resolve c false)‖ =
            ‖oneCircleSum D‖ + ‖oneCircleSum (D.resolve c true)‖ ∧
          cornerSig (D.resolve c false) = cornerSig D - 1 ∧
          cornerSig (D.resolve c true) = cornerSig D - 3) ∨
        (‖oneCircleSum (D.resolve c true)‖ =
            ‖oneCircleSum D‖ + ‖oneCircleSum (D.resolve c false)‖ ∧
          cornerSig (D.resolve c false) = cornerSig D + 3 ∧
          cornerSig (D.resolve c true) = cornerSig D + 1))) := by
  obtain ⟨χ, h1, h2, ht⟩ := exists_checkerboard_false c
  obtain ⟨hz, hnz⟩ := checkerSig_step h1 h2 hD c (e := false) (e' := true) ht rfl
  have hw : stateWeight false = 1 := if_neg Bool.false_ne_true
  have hcs := cornerSig_eq_of_oneCircleSum_ne_zero h1 h2 hD
  have hres : ∀ e, oneCircleSum (D.resolve c e) ≠ 0 → (cornerSig (D.resolve c e) : ℝ) =
      (∑ k, stateWeight (D.checkerState χ k)) - 1 -
        2 * checkerSig (D.resolve c e) (resolveColour χ c e) := by
    intro e he
    rw [cornerSig_eq_of_oneCircleSum_ne_zero (resolveColour_checkerboard c e h1 h2).1
      (resolveColour_checkerboard c e h1 h2).2 he, sum_crossing_skip c e, ht, hw]
    simp only [checkerState_resolveColour]
    ring
  have hA : 0 < ‖oneCircleSum D‖ := norm_pos_iff.2 hD
  by_cases hC : oneCircleSum (D.resolve c true) = 0
  · obtain ⟨hBA, hsig⟩ := hz hC
    have hB : oneCircleSum (D.resolve c false) ≠ 0 := by
      rw [← norm_ne_zero_iff, hBA]; exact hA.ne'
    refine Or.inl ⟨hC, hBA, ?_⟩
    have h := hres false hB
    rw [hsig] at h
    exact_mod_cast (by push_cast; linarith :
      ((cornerSig (D.resolve c false) : ℤ) : ℝ) = ((cornerSig D - 1 : ℤ) : ℝ))
  · obtain ⟨σ, hσ1, hσ2, hsig, hdel⟩ := hnz hC
    rw [hw] at hσ2 hdel
    have hC' := norm_pos_iff.2 hC
    have h1c := hres true hC
    have hsigR := congrArg (Int.cast : ℤ → ℝ) hsig
    push_cast [SignType.intCast_cast] at hsigR
    by_cases hB : oneCircleSum (D.resolve c false) = 0
    · rw [hB, norm_zero] at hσ2
      have hσ : σ = 1 := by
        rcases mul_eq_zero.1 hσ2 with h | h
        · linarith [abs_eq_zero.1 h]
        · linarith
      refine Or.inr (Or.inl ⟨hB, by rw [← hσ1, hσ, abs_one, one_mul], ?_⟩)
      rw [hσ, sign_one, SignType.coe_one] at hsigR
      exact_mod_cast (by push_cast; linarith :
        ((cornerSig (D.resolve c true) : ℤ) : ℝ) = ((cornerSig D + 1 : ℤ) : ℝ))
    · have hB' := norm_pos_iff.2 hB
      have h0c := hres false hB
      have hdelR := congrArg (Int.cast : ℤ → ℝ) hdel
      push_cast [SignType.intCast_cast] at hdelR
      refine Or.inr (Or.inr ⟨hB, hC, ?_⟩)
      rcases sign_cases_of_abs (Or.inl rfl) hA hB' hC' hσ1 hσ2 with
        ⟨hsum, s1, s2⟩ | ⟨hsum, s1, s2⟩ | ⟨hsum, s1, s2⟩ <;> rw [s1] at hsigR <;>
        rw [s2] at hdelR
      · refine Or.inl ⟨hsum, ?_, ?_⟩
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c false) : ℤ) : ℝ) = ((cornerSig D - 1 : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c true) : ℤ) : ℝ) = ((cornerSig D + 1 : ℤ) : ℝ))
      · refine Or.inr (Or.inr ⟨hsum, ?_, ?_⟩)
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c false) : ℤ) : ℝ) = ((cornerSig D + 3 : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c true) : ℤ) : ℝ) = ((cornerSig D + 1 : ℤ) : ℝ))
      · refine Or.inr (Or.inl ⟨hsum, ?_, ?_⟩)
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c false) : ℤ) : ℝ) = ((cornerSig D - 1 : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; linarith :
            ((cornerSig (D.resolve c true) : ℤ) : ℝ) = ((cornerSig D - 3 : ℤ) : ℝ))

/-- **The crossing step.**  At a crossing where the determinant is the sum of the nonzero
determinants of the two smoothings, the corner signature of the `0`-smoothing is one less and
that of the `1`-smoothing one more than that of the diagram. -/
theorem cornerSig_resolve_of_norm_add (c : D.Crossing)
    (h0 : oneCircleSum (D.resolve c false) ≠ 0) (h1 : oneCircleSum (D.resolve c true) ≠ 0)
    (h : ‖oneCircleSum D‖ =
      ‖oneCircleSum (D.resolve c false)‖ + ‖oneCircleSum (D.resolve c true)‖) :
    cornerSig (D.resolve c false) = cornerSig D - 1 ∧
      cornerSig (D.resolve c true) = cornerSig D + 1 := by
  have p0 := norm_pos_iff.2 h0
  have p1 := norm_pos_iff.2 h1
  have hD : oneCircleSum D ≠ 0 := norm_pos_iff.1 (by linarith)
  rcases cornerSig_resolve_cases c hD with ⟨hz, -⟩ | ⟨hz, -⟩ | ⟨-, -, h'⟩
  · exact absurd hz h1
  · exact absurd hz h0
  · rcases h' with ⟨-, hr⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hr
    · linarith
    · linarith

/-- **The phase of the state sum.**  A nonzero sum is its absolute value times a power of `I`,
whose exponent is half the difference of the number of crossings and the corner signature. -/
theorem exists_oneCircleSum_eq_zpow_mul_norm (hD : oneCircleSum D ≠ 0) :
    ∃ k : ℤ, 2 * k = (D.numCrossings : ℤ) - cornerSig D ∧
      oneCircleSum D = Complex.I ^ k * (‖oneCircleSum D‖ : ℂ) := by
  suffices H : ∀ n (D : PD), oneCircleSum D ≠ 0 → D.numCrossings = n →
      ∃ k : ℤ, 2 * k = (n : ℤ) - cornerSig D ∧
        oneCircleSum D = Complex.I ^ k * (‖oneCircleSum D‖ : ℂ) from H _ D hD rfl
  clear! D
  intro n
  induction n with
  | zero =>
    intro D hD hn
    have hE : IsEmpty D.Crossing := ⟨fun k => (hn ▸ k : Fin 0).elim0⟩
    have hcs : cornerSig D = 0 := by
      obtain ⟨χ, h1, h2⟩ := PD.IsPlanar.exists_checkerboard D.isPlanar
      have h := cornerSig_eq_of_oneCircleSum_ne_zero h1 h2 hD
      have h0 : checkerSig D χ = 0 := by
        unfold checkerSig taitForm edgeForm
        rw [Finset.univ_eq_empty, Finset.sum_empty, sig_zero]
      rw [h0, Finset.univ_eq_empty, Finset.sum_empty] at h
      exact_mod_cast (by simpa using h : ((cornerSig D : ℤ) : ℝ) = ((0 : ℤ) : ℝ))
    refine ⟨0, by rw [hcs]; rfl, ?_⟩
    have h1 : oneCircleSum D = 1 := by
      have hu : (Finset.univ : Finset D.State) = {fun k => isEmptyElim k} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun s _ => funext isEmptyElim⟩
      unfold oneCircleSum at hD ⊢
      rw [hu, Finset.sum_singleton] at hD ⊢
      rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul] at hD ⊢
      by_cases h : D.numCircles (fun k => isEmptyElim k) = 1
      · rw [if_pos h]
      · rw [if_neg h] at hD
        exact absurd rfl hD
    simp [h1]
  | succ n ih =>
    intro D hD hn
    obtain ⟨c⟩ : Nonempty D.Crossing := ⟨⟨0, by omega⟩⟩
    have hn' : ∀ e, (D.resolve c e).numCrossings = n := fun e => by
      show D.numCrossings - 1 = n
      omega
    have hsplit := oneCircleSum_eq_add c
    have IH : ∀ e (d : ℤ), oneCircleSum (D.resolve c e) ≠ 0 →
        cornerSig (D.resolve c e) = cornerSig D + d → ∃ k : ℤ,
          2 * k = (n : ℤ) - cornerSig D - d ∧
          oneCircleSum (D.resolve c e) =
            Complex.I ^ k * (‖oneCircleSum (D.resolve c e)‖ : ℂ) := fun e d he hd => by
      obtain ⟨k, hk, hval⟩ := ih _ he (hn' e)
      exact ⟨k, by rw [hd] at hk; omega, hval⟩
    have hI : ∀ k : ℤ, Complex.I * Complex.I ^ k = Complex.I ^ (k + 1) := fun k => by
      rw [zpow_add_one₀ Complex.I_ne_zero, mul_comm]
    have hneg : ∀ k : ℤ, Complex.I ^ (k + 2) = -Complex.I ^ k := fun k => by
      rw [zpow_add₀ Complex.I_ne_zero, zpow_two, Complex.I_mul_I]; ring
    push_cast
    rcases cornerSig_resolve_cases c hD with ⟨hz, hn0, hs⟩ | ⟨hz, hn0, hs⟩ | ⟨h0, h1, h'⟩
    · obtain ⟨k, hk, hval⟩ := IH false (-1) (norm_ne_zero_iff.1 (by
        rw [hn0]; exact norm_ne_zero_iff.2 hD)) (by omega)
      refine ⟨k, by omega, ?_⟩
      rw [hn0] at hval
      rw [← hval, hsplit, hz, mul_zero, add_zero]
    · obtain ⟨k, hk, hval⟩ := IH true 1 (norm_ne_zero_iff.1 (by
        rw [hn0]; exact norm_ne_zero_iff.2 hD)) (by omega)
      refine ⟨k + 1, by omega, ?_⟩
      rw [hn0] at hval
      rw [← hI, mul_assoc, ← hval, hsplit, hz, zero_add]
    · rcases h' with ⟨hs, e0, e1⟩ | ⟨hs, e0, e1⟩ | ⟨hs, e0, e1⟩
      · obtain ⟨k, hk, hv0⟩ := IH false (-1) h0 (by omega)
        obtain ⟨l, hl, hv1⟩ := IH true 1 h1 (by omega)
        obtain rfl : k = l + 1 := by omega
        refine ⟨l + 1, by omega, ?_⟩
        rw [hs, hsplit]
        nth_rewrite 1 [hv0]
        nth_rewrite 1 [hv1]
        push_cast
        rw [← mul_assoc, hI]
        ring
      · obtain ⟨k, hk, hv0⟩ := IH false (-1) h0 (by omega)
        obtain ⟨l, hl, hv1⟩ := IH true (-3) h1 (by omega)
        obtain rfl : l = k + 1 := by omega
        refine ⟨k, by omega, ?_⟩
        rw [hsplit]
        nth_rewrite 1 [hv0]
        nth_rewrite 1 [hv1]
        rw [← mul_assoc, hI, show k + 1 + 1 = k + 2 by ring, hneg, hs, ← hsplit]
        push_cast
        ring
      · obtain ⟨k, hk, hv0⟩ := IH false 3 h0 (by omega)
        obtain ⟨l, hl, hv1⟩ := IH true 1 h1 (by omega)
        obtain rfl : l = k + 1 := by omega
        refine ⟨k + 2, by omega, ?_⟩
        rw [hsplit]
        nth_rewrite 1 [hv0]
        nth_rewrite 1 [hv1]
        rw [← mul_assoc, hI, show k + 1 + 1 = k + 2 by ring, hneg, hs, ← hsplit]
        push_cast
        ring

end Goeritz
