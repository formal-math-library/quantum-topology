/-
The framed cobracket of a word as the divergence of the exponential field.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceCocycle
import Canon.Lemmas.GoldmanTuraev.Bridge.FieldCut
import Canon.Lemmas.GoldmanTuraev.Geometry.SideLinking

/-!
# The bridge for the cobracket

The image of the gap formula of the framed cobracket of a word is minus the pair of classes of the
divergence of the exponential field of the gradient of its value.  A letter with index `k` in a
turned word gives in `[xₖ, ∂ₖ]` the cuts after and before it, so the divergence is a sum over the
pairs of a turned word and a letter; sorted by the pairs of letters, the terms agree with those of
the gap formula, those of a letter with itself giving the exponent sum.

## Main definitions

* `GoldmanTuraev.letterDeriv k`: `f ↦ [xₖ, ∂ₖ f]` up to the pair of classes.
* `GoldmanTuraev.pairExp`: the pair of images of two classes.

## Main results

* `GoldmanTuraev.linearCombination_cobracket`: the bridge.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The derivation `xₖ ↦ [xₖ, T]` that kills the other letters. -/
def letterDeriv (k : Fin n) : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  tupleDer (Fin.snoc (fun j : Fin n => if j = k then extra else 0) 0) ∘ₗ extend

theorem letterDeriv_mul (k : Fin n) (f g : Ass K (Fin n)) :
    letterDeriv k (f * g) = letterDeriv k f * extend g + extend f * letterDeriv k g := by
  rw [letterDeriv, LinearMap.comp_apply, extend_mul, tupleDer_mul]
  exact add_comm _ _

theorem letterDeriv_gen (k i : Fin n) :
    letterDeriv k (Ass.gen i : Ass K (Fin n)) = if i = k then
      extend (Ass.gen k) * extra - extra * extend (Ass.gen k) else 0 := by
  simp only [letterDeriv, LinearMap.comp_apply, extend_gen, tupleDer_gen, Fin.snoc_castSucc]
  split_ifs with h
  · rw [h]
  · simp

/-- The commutator of `xₖ` and `∂ₖ f` has the pair of classes of `letterDeriv k f`. -/
theorem pairClass_commutator_doubleDeriv (k : Fin n) (f : Ass K (Fin n)) :
    pairClass (extend (Ass.gen k) * doubleDeriv k f - doubleDeriv k f * extend (Ass.gen k)) =
      pairClass (letterDeriv k f) := by
  set h : Ass K (Fin (n + 1)) := extend (Ass.gen k) * extra - extra * extend (Ass.gen k)
  have hh : Ass.coeff [] h = 0 := by
    simp [h, extra, extend_gen, Ass.coeff_mul, Ass.coeff_gen]
  have e1 : pairClass (extend (Ass.gen k) * doubleDeriv k f - doubleDeriv k f *
      extend (Ass.gen k)) = pairClass (insertExtra h (doubleDeriv k f)) := by
    have hg := isLinearExtra_doubleDeriv k f
    have hl := pairClass_extend_mul_extend hg (Ass.gen k) 1
    have hr := pairClass_extend_mul_extend hg 1 (Ass.gen k)
    rw [extend_one, mul_one, mul_one] at hl
    rw [extend_one, one_mul, one_mul] at hr
    have he : insertExtra h (doubleDeriv k f) =
        insertExtra (extend (Ass.gen k) * extra) (doubleDeriv k f) -
          insertExtra (extra * extend (Ass.gen k)) (doubleDeriv k f) :=
      (insertExtra.flip (doubleDeriv k f)).map_sub _ _
    rw [map_sub, hl, hr, he, map_sub]
  have e2 : insertExtra h ∘ₗ doubleDeriv k - letterDeriv k = 0 := by
    refine eq_zero_of_leibniz_extend (fun m g hg => ?_) (fun a b => ?_) fun i => ?_
    · exact Submodule.sub_mem _ (Ass.der_mem_degreeGE _ (doubleDeriv_mem_degreeGE k hg))
        (tupleDer_mem_degreeGE _ (Ass.subst_mem_degreeGE _ hg))
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, doubleDeriv_mul, letterDeriv_mul,
        map_add, insertExtra_extend_mul, insertExtra_mul_extend, mul_sub, sub_mul]
      abel
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, doubleDeriv_gen, letterDeriv_gen]
      split_ifs
      · rw [insertExtra_extra hh, sub_self]
      · simp
  have e3 := LinearMap.congr_fun e2 f
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_eq_zero] at e3
  rw [e1, e3]

variable [CharZero K]

/-- The value of a letter under `letterDeriv`. -/
theorem letterDeriv_letterElt (k : Fin n) (l : Gap.Letter n) :
    letterDeriv k (thetaExp (K := K) (letterElt l)) = if l.1 = k then
      extend (thetaExp (letterElt l)) * extra - extra * extend (thetaExp (letterElt l)) else 0 := by
  have hp : letterDeriv k (exp (Ass.gen l.1) : Ass K (Fin n)) = if l.1 = k then
      extend (exp (Ass.gen l.1)) * extra - extra * extend (exp (Ass.gen l.1)) else 0 := by
    rw [letterDeriv, LinearMap.comp_apply, extend_exp_gen, tupleDer_exp_gen, Fin.snoc_castSucc]
    split_ifs
    · rfl
    · simp
  rw [thetaExp_letterElt]
  rcases l with ⟨i, _ | _⟩
  · rw [if_neg Bool.false_ne_true, eq_neg_mul_mul_of_mul_eq_one (letterDeriv_mul k)
      (exp_gen_mul_exp_neg_gen i) (exp_neg_gen_mul_exp_gen i), hp]
    split_ifs
    · simp only [mul_sub, sub_mul, ← mul_assoc, ← extend_mul, exp_neg_gen_mul_exp_gen, extend_one,
        one_mul]
      simp [mul_assoc, ← extend_mul, exp_gen_mul_exp_neg_gen, extend_one]
    · simp
  · simpa using hp

/-- The pair of images of two classes of loops. -/
def pairExp (z : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n))) :
    Cycle (Fin n) × Cycle (Fin n) → K :=
  fun cd => expClass z.1 cd.1 * expClass z.2 cd.2

/-- The pairs of classes of the value of a word cut once. -/
theorem pairClass_thetaExp_split (u v : List (Gap.Letter n)) :
    pairClass (extend (thetaExp (K := K) (FreeGroup.mk u)) * extra *
        extend (thetaExp (FreeGroup.mk v)) : Ass K (Fin (n + 1))) =
      pairExp (Gap.wordClass u, Gap.wordClass v) := by
  funext cd
  rw [pairClass_split]
  rfl

/-- The divergence on the value of a word: the cuts after and before the letters. -/
theorem pairClass_commutator_doubleDeriv_thetaExp (k : Fin n) (R : List (Gap.Letter n)) :
    pairClass (extend (Ass.gen k) * doubleDeriv k (thetaExp (K := K) (FreeGroup.mk R)) -
        doubleDeriv k (thetaExp (FreeGroup.mk R)) * extend (Ass.gen k)) =
      ∑ j : Fin R.length, if R[j.val].1 = k then
        pairExp (K := K) (Gap.wordClass (R.take (j + 1)), Gap.wordClass (R.drop (j + 1))) -
          pairExp (Gap.wordClass (R.take j), Gap.wordClass (R.drop j))
      else 0 := by
  rw [pairClass_commutator_doubleDeriv, leibniz_thetaExp (letterDeriv_mul k), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [letterDeriv_letterElt]
  split_ifs with h
  · have e : ∀ a b c : Ass K (Fin (n + 1)), a * (b * extra - extra * b) * c =
        a * b * extra * c - a * extra * (b * c) := fun a b c => by
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [e, ← extend_mul, ← extend_mul, ← map_mul (thetaExp (K := K)) (FreeGroup.mk _),
      ← map_mul (thetaExp (K := K)) (letterElt _), ← mk_cons, ← List.drop_eq_getElem_cons j.isLt,
      letterElt, FreeGroup.mul_mk, ← List.take_succ_eq_append_getElem j.isLt, map_sub,
      pairClass_thetaExp_split, pairClass_thetaExp_split]
  · simp

/-- The sign of the side `2 k` seen from the side `a`. -/
def Gap.sideSign (k : ℕ) (a : ℤ) : ℤ :=
  2 * Gap.below k a - 1

theorem gapStart_nextGap_one (w : List (Gap.Letter n)) (P : Fin w.length) :
    Gap.gapStart w (nextGap P 1) = Gap.exit w[P.val] :=
  congrArg Prod.fst (startEnd_nextGap_one w (fun _ => 0) P)

/-- Two letters on different rays: the sides are in the order of the rays. -/
theorem Gap.sideSign_eq_sign_of_ne {l m : Gap.Letter n} (h : l.1 ≠ m.1) :
    Gap.sideSign m.1 (Gap.exit l) = SignType.sign (Gap.exit m - Gap.exit l) ∧
    Gap.sideSign m.1 (Gap.exit l) = SignType.sign (Gap.entry m - Gap.exit l) ∧
    Gap.sideSign m.1 (Gap.entry l) = SignType.sign (Gap.exit m - Gap.entry l) ∧
    Gap.sideSign m.1 (Gap.entry l) = SignType.sign (Gap.entry m - Gap.entry l) := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := m
  have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · cases b <;> cases c <;>
      simp only [Gap.sideSign, Gap.below, Gap.exit, Gap.entry, if_true, Bool.false_eq_true,
        if_false] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [if_pos (by omega), sign_pos (by omega)] <;> simp
  · cases b <;> cases c <;>
      simp only [Gap.sideSign, Gap.below, Gap.exit, Gap.entry, if_true, Bool.false_eq_true,
        if_false] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [if_neg (by omega), sign_neg (by omega)] <;> simp

variable (w : List (Gap.Letter n))

omit [CharZero K] in
/-- The terms of a letter and a later one agree. -/
theorem sideSign_smul_eq_of_pair {M : Type*} [AddCommGroup M]
    (Z : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) → M) (i : Fin w.length)
    {d : ℕ} (hd : d + 1 < w.length) :
    let j := nextGap i (d + 1)
    Gap.sideSign w[j.val].1 (Gap.exit w[i.val]) •
          (Z (splitPair w (nextGap i 1) (d + 1)) - Z (splitPair w (nextGap i 1) d)) -
        Gap.sideSign w[j.val].1 (Gap.entry w[i.val]) •
          (Z (splitPair w i (d + 2)) - Z (splitPair w i (d + 1))) =
      (SignType.sign (Gap.exit w[j.val] - Gap.exit w[i.val]) : ℤ) •
          Z (splitPair w (nextGap i 1) (d + 1)) -
        (SignType.sign (Gap.entry w[j.val] - Gap.exit w[i.val]) : ℤ) •
          Z (splitPair w (nextGap i 1) d) -
        (SignType.sign (Gap.exit w[j.val] - Gap.entry w[i.val]) : ℤ) • Z (splitPair w i (d + 2)) +
        (SignType.sign (Gap.entry w[j.val] - Gap.entry w[i.val]) : ℤ) •
          Z (splitPair w i (d + 1)) := by
  intro j
  by_cases hk : w[i.val].1 = w[j.val].1
  · have h1 := fun he => congrArg Z (splitPair_nextGap_of_eq i hd he)
    have h2 := fun he => congrArg Z (splitPair_nextGap_of_inv i hd he)
    change (w[j.val] = w[i.val]) → _ at h1
    change (w[j.val] = _) → _ at h2
    rcases hi : w[i.val] with ⟨a, b⟩
    rcases hj : w[j.val] with ⟨a', c⟩
    rw [hi, hj] at hk h1 h2
    dsimp only at hk h2
    subst hk
    cases b <;> cases c
    · rw [h1 rfl]
      simp [Gap.sideSign, Gap.below, Gap.exit, Gap.entry]
      abel
    · rw [h2 rfl]
      simp [Gap.sideSign, Gap.below, Gap.exit, Gap.entry]
      abel
    · rw [h2 rfl]
      simp [Gap.sideSign, Gap.below, Gap.exit, Gap.entry]
      abel
    · rw [h1 rfl]
      simp [Gap.sideSign, Gap.below, Gap.exit, Gap.entry]
  · obtain ⟨h1, h2, h3, h4⟩ := Gap.sideSign_eq_sign_of_ne hk
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [smul_sub]
    abel

omit [CharZero K] in
/-- The terms of a letter with itself give the exponent. -/
theorem sideSign_smul_eq_of_self {M : Type*} [AddCommGroup M] (l : Gap.Letter n)
    (A A' B B' : M) :
    Gap.sideSign l.1 (Gap.exit l) • (B - A) - Gap.sideSign l.1 (Gap.entry l) • (A' - B') =
      -((SignType.sign (Gap.entry l - Gap.exit l) : ℤ) • A) -
        (SignType.sign (Gap.exit l - Gap.entry l) : ℤ) • A' +
          (if l.2 then (1 : ℤ) else -1) • (B' - B) := by
  obtain ⟨a, b⟩ := l
  cases b <;> simp [Gap.sideSign, Gap.below, Gap.exit, Gap.entry] <;> abel

omit [CharZero K] in
/-- The gap formula of the cobracket with twice the coefficients, pair of letters by pair. -/
theorem sum_sideSign_eq {M : Type*} [AddCommGroup M]
    (Z : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) → M) :
    ∑ P : Fin w.length, ∑ d ∈ range w.length,
        (Gap.sideSign w[(nextGap P d).val].1 (Gap.gapStart w P) -
          Gap.sideSign w[(nextGap P d).val].1 (Gap.gapEnd w P)) •
            (Z (splitPair w P (d + 1)) - Z (splitPair w P d)) =
      -((∑ P : Fin w.length, ∑ Q : Fin w.length, if P = Q then 0 else
          Gap.linking (Gap.gapStart w P) (Gap.gapEnd w P) (Gap.gapStart w Q) (Gap.gapEnd w Q) •
            Z (Gap.wordClass (Gap.between w P Q), Gap.wordClass (Gap.between w Q P))) +
        ((∑ P : Fin w.length, (SignType.sign (Gap.gapEnd w P - Gap.gapStart w P) : ℤ)) -
          Gap.exponentSum w) •
            (Z (ConjClasses.mk (1 : FreeGroup (Fin n)), Gap.wordClass w) -
              Z (Gap.wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n))))) := by
  rcases Nat.eq_zero_or_pos w.length with hk | hk
  · have : IsEmpty (Fin w.length) := hk ▸ inferInstanceAs (IsEmpty (Fin 0))
    simp [Gap.exponentSum, List.length_eq_zero_iff.1 hk]
  set m := w.length - 1 with hm
  have hlen : w.length = m + 1 := by omega
  have hends : ∀ P : Fin w.length,
      splitPair w P 0 = (ConjClasses.mk (1 : FreeGroup (Fin n)), Gap.wordClass w) ∧
        splitPair w P w.length = (Gap.wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n))) := by
    intro P
    have hl : (w.rotate P.val).length = w.length := List.length_rotate ..
    simp only [splitPair, List.take_zero, List.drop_zero, List.take_of_length_le hl.le,
      List.drop_of_length_le hl.le, wordClass_rotate]
    exact ⟨rfl, rfl⟩
  -- the four families of the gap formula
  set W : Fin w.length → ℕ → M := fun P d => Z (splitPair w P d)
  set s : ℤ → ℤ → ℤ := fun a b => (SignType.sign (b - a) : ℤ)
  set S := Gap.gapStart w
  set E := Gap.gapEnd w
  have hrhs : (∑ P : Fin w.length, ∑ Q : Fin w.length, if P = Q then 0 else
        Gap.linking (S P) (E P) (S Q) (E Q) •
          Z (Gap.wordClass (Gap.between w P Q), Gap.wordClass (Gap.between w Q P))) +
      ((∑ P : Fin w.length, (SignType.sign (E P - S P) : ℤ)) - Gap.exponentSum w) •
          (Z (ConjClasses.mk (1 : FreeGroup (Fin n)), Gap.wordClass w) -
            Z (Gap.wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n)))) =
      -∑ P, ((∑ d ∈ range w.length, s (S P) (S (nextGap P d)) • W P d) -
          (∑ d ∈ range w.length, s (S P) (E (nextGap P d)) • W P d) -
          (∑ d ∈ range w.length, s (E P) (S (nextGap P (d + 1))) • W P (d + 1)) +
          (∑ d ∈ range w.length, s (E P) (E (nextGap P d)) • W P d) +
          (if w[P.val].2 then (1 : ℤ) else -1) • (W P 0 - W P w.length)) := by
    have hexp : Gap.exponentSum w = ∑ P : Fin w.length, if w[P.val].2 then (1 : ℤ) else -1 := by
      rw [Gap.exponentSum, ← List.sum_ofFn]
      congr 1
      rw [← List.ofFn_getElem_eq_map]
    rw [hexp, ← sum_sub_distrib, sum_smul, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_eq_sum_range_nextGap P, congrArg range hlen, sum_range_succ', nextGap_zero,
      if_pos rfl, add_zero, sum_range_succ (fun d => s (E P) (S (nextGap P (d + 1))) • W P (d + 1)),
      sum_range_succ', sum_range_succ', sum_range_succ']
    have hl : ∀ d ∈ range m, (if P = nextGap P (d + 1) then 0 else
        Gap.linking (S P) (E P) (S (nextGap P (d + 1))) (E (nextGap P (d + 1))) •
          Z (Gap.wordClass (Gap.between w P (nextGap P (d + 1))),
            Gap.wordClass (Gap.between w (nextGap P (d + 1)) P))) =
        -(s (S P) (S (nextGap P (d + 1))) • W P (d + 1)) +
          s (S P) (E (nextGap P (d + 1))) • W P (d + 1) +
          s (E P) (S (nextGap P (d + 1))) • W P (d + 1) -
          s (E P) (E (nextGap P (d + 1))) • W P (d + 1) := fun d hd => by
      obtain ⟨e, hne⟩ := between_nextGap_eq_splitPair P (d := d) (by rw [mem_range] at hd; omega)
      rw [if_neg hne, e]
      simp only [Gap.linking, W, s]
      simp only [neg_smul, add_smul, sub_smul]
      abel
    rw [sum_congr rfl hl]
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, nextGap_zero, ← hlen,
      nextGap_length]
    have hz : ∀ a, s a a = 0 := fun a => by simp [s]
    simp only [hz, zero_smul, add_zero, W, (hends P).1, (hends P).2, s]
    rw [← neg_sub (E P) (S P), Left.sign_neg]
    cases SignType.sign (E P - S P) <;> simp [sub_smul] <;> abel
  rw [hrhs, neg_neg]
  -- both sides, letter by letter
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [show (∑ P : Fin w.length, ∑ d ∈ range w.length,
      (Gap.sideSign w[(nextGap P d).val].1 (Gap.gapStart w P) -
        Gap.sideSign w[(nextGap P d).val].1 (Gap.gapEnd w P)) •
          (Z (splitPair w P (d + 1)) - Z (splitPair w P d))) =
      (∑ i : Fin w.length, ∑ d ∈ range w.length,
        Gap.sideSign w[(nextGap i (d + 1)).val].1 (Gap.exit w[i.val]) •
          (W (nextGap i 1) (d + 1) - W (nextGap i 1) d)) -
      ∑ i : Fin w.length, ∑ d ∈ range w.length,
        Gap.sideSign w[(nextGap i d).val].1 (Gap.entry w[i.val]) • (W i (d + 1) - W i d) from by
    simp only [sub_smul, sum_sub_distrib]
    congr 1
    rw [← sum_nextGap 1]
    simp only [gapStart_nextGap_one, nextGap_nextGap, add_comm 1]
    rfl]
  rw [← sum_nextGap 1 fun P => ∑ d ∈ range w.length, s (S P) (S (nextGap P d)) • W P d,
    ← sum_nextGap 1 fun P => ∑ d ∈ range w.length, s (S P) (E (nextGap P d)) • W P d]
  have eS : ∀ (i : Fin w.length) (d : ℕ),
      S (nextGap (nextGap i 1) d) = Gap.exit w[(nextGap i d).val] := fun i d => by
    rw [nextGap_nextGap, add_comm, ← nextGap_nextGap]
    exact gapStart_nextGap_one w _
  have eS' : ∀ (i : Fin w.length) (d : ℕ),
      S (nextGap i (d + 1)) = Gap.exit w[(nextGap i d).val] := fun i d => by
    rw [← nextGap_nextGap]
    exact gapStart_nextGap_one w _
  have eE : ∀ (i : Fin w.length) (d : ℕ),
      E (nextGap (nextGap i 1) d) = Gap.entry w[(nextGap i (d + 1)).val] := fun i d => by
    rw [nextGap_nextGap, add_comm]
    rfl
  have eE' : ∀ i : Fin w.length, E i = Gap.entry w[i.val] := fun i => rfl
  simp only [eS, eS', eE, eE', nextGap_zero]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  -- split off the letter with itself
  have hsplit : ∀ (F G H I J L : ℕ → M) (e : M),
      (∀ x < m, F x - G (x + 1) = H (x + 1) - I x - J (x + 1) + L (x + 1)) →
      F m - G 0 = H 0 - I m - J 0 + L 0 + e →
      ∑ x ∈ range (m + 1), F x - ∑ x ∈ range (m + 1), G x =
        ∑ x ∈ range (m + 1), (H x - I x - J x + L x) + e := fun F G H I J L e hpw hself => by
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_range_succ F, sum_range_succ' G,
      sum_range_succ' H, sum_range_succ I, sum_range_succ' J, sum_range_succ' L]
    have h := sum_congr rfl fun x hx => hpw x (mem_range.1 hx)
    simp only [sum_add_distrib, sum_sub_distrib] at h
    calc _ = (∑ x ∈ range m, F x - ∑ x ∈ range m, G (x + 1)) + (F m - G 0) := by abel
      _ = _ := by rw [h, hself]; abel
  rw [congrArg range hlen, sum_sub_distrib]
  refine hsplit _ _ _ _ _ _ _ (fun x hx => ?_) ?_
  · exact sideSign_smul_eq_of_pair w Z i (by omega)
  · have hlast : nextGap i (m + 1) = i := by rw [← hlen, nextGap_length]
    have hB : W (nextGap i 1) (m + 1) = W i w.length := by
      simp only [W, ← hlen, (hends _).2]
    simp only [hlast, nextGap_zero, hB, zero_add, s, sub_self, sign_zero, SignType.coe_zero,
      zero_smul, add_zero, zero_sub]
    exact sideSign_smul_eq_of_self w[i.val] _ _ _ _

/-- **The bridge for the cobracket.**  The image of the gap formula of the framed cobracket of a
word is minus the divergence of the exponential field of the gradient of its value. -/
theorem linearCombination_cobracket :
    Finsupp.linearCombination K pairExp (Gap.cobracket K w) =
      -pairClass (tdivLift fun k => forgetExtra (expField
        (fun j => extraGradient j (thetaExp (K := K) (FreeGroup.mk w))) k.castSucc)) := by
  set c : Fin n → Fin w.length → ℤ := fun k Q =>
    Gap.below k (Gap.gapStart w Q) - Gap.below k (Gap.gapEnd w Q)
  set R : Fin w.length → Ass K (Fin n) := fun Q => thetaExp (FreeGroup.mk (w.rotate Q.val))
  have hv : ∀ k : Fin n, forgetExtra (expField
      (fun j => extraGradient j (thetaExp (K := K) (FreeGroup.mk w))) k.castSucc) =
      ∑ Q, c k Q • R Q := fun k => by
    rw [forgetExtra_expField_thetaExp, sum_sub_distrib]
    simp only [c, sub_smul, sum_sub_distrib]
    congr 1
    rw [← sum_nextGap 1 fun Q => Gap.below k (Gap.gapStart w Q) • R Q]
    refine sum_congr rfl fun P _ => ?_
    rw [gapStart_nextGap_one]
    simp only [R, nextGap, List.rotate_mod]
  set Z := pairExp (K := K) (n := n)
  have hterm : ∀ Q : Fin w.length, ∀ k : Fin n,
      pairClass (extend (Ass.gen k) * doubleDeriv k (R Q) -
        doubleDeriv k (R Q) * extend (Ass.gen k)) =
      ∑ d ∈ range w.length, if w[(nextGap Q d).val].1 = k then
        Z (splitPair w Q (d + 1)) - Z (splitPair w Q d) else 0 := fun Q k => by
    have hl : (w.rotate Q.val).length = w.length := List.length_rotate ..
    rw [pairClass_commutator_doubleDeriv_thetaExp, sum_range]
    refine Fintype.sum_equiv (finCongr hl) _ _ fun d => ?_
    simp only [List.getElem_rotate, finCongr_apply, Fin.val_cast, nextGap, add_comm Q.val]
    rfl
  have hdiv : pairClass (tdivLift fun k => ∑ Q, c k Q • R Q) =
      ∑ Q, ∑ d ∈ range w.length,
        c w[(nextGap Q d).val].1 Q • (Z (splitPair w Q (d + 1)) - Z (splitPair w Q d)) := by
    have e : ∀ k : Fin n, extend (Ass.gen k) * doubleDeriv k (∑ Q, c k Q • R Q) -
        doubleDeriv k (∑ Q, c k Q • R Q) * extend (Ass.gen k) =
        ∑ Q, c k Q • (extend (Ass.gen k) * doubleDeriv k (R Q) -
          doubleDeriv k (R Q) * extend (Ass.gen k)) := fun k => by
      simp only [map_sum, map_zsmul, mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm,
        smul_mul_assoc]
      exact sum_congr rfl fun Q _ => (smul_sub ..).symm
    rw [tdivLift_apply]
    simp only [e]
    simp only [map_sum, map_zsmul, hterm, smul_sum, smul_ite, smul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => by simp
  have hσ : ∀ (k : Fin n) Q (X : Cycle (Fin n) × Cycle (Fin n) → K),
      (Gap.sideSign k (Gap.gapStart w Q) - Gap.sideSign k (Gap.gapEnd w Q)) • X =
        (2 : K) • (c k Q • X) := fun k Q X => by
    simp only [Gap.sideSign, c, ← Int.cast_smul_eq_zsmul K, smul_smul]
    congr 1
    push_cast
    ring
  have h := sum_sideSign_eq w Z
  simp only [hσ, ← smul_sum] at h
  simp only [hv]
  rw [hdiv]
  refine smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) ?_
  simp only [smul_neg]
  rw [h, neg_neg, Gap.cobracket, map_add, map_smul, map_sub, smul_add]
  simp only [map_sum, apply_ite (Finsupp.linearCombination K Z), map_zero,
    Finsupp.linearCombination_single, smul_sum, smul_ite, smul_zero, one_smul, smul_smul,
    mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0), Int.cast_smul_eq_zsmul]

end GoldmanTuraev

end
