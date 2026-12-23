/-
The strands of a word in blocks in general position.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Blocks
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Ripple
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Blocks in general position

The two strands of a letter turn about each other while the others rest, so two strands have the
same height, or three lie on a line, only at finitely many times of a half turn.  Hence the half
turns can be placed in their blocks in such a way that this never happens at a rational angle.

## Main results

* `KnotContact.Thin.Blocks.exists_isGeneralAt`
* `KnotContact.Thin.Blocks.exists_isSliced`
-/

open Filter Set

noncomputable section

namespace KnotContact.Thin.Blocks

open Braid

variable {n : ℕ}

/-- Points of the picture plane, bent away from the axis, are in general position. -/
def IsGeneral (P : Fin n → ℂ) : Prop :=
  IsGeneralAt (fun i _ => n ^ 2 - (P i).re ^ 2 + (P i).im) (fun i _ => -(P i).re) 0

/-- The angle at which two strands of a letter stand in line with a third one. -/
def IsBadAngle (a : Fin (n - 1) × Bool) (φ : ℝ) : Prop :=
  Real.cos φ = 0 ∨ ∃ l : Fin n, ¬ (l.val = a.1.val ∨ l.val = a.1.val + 1) ∧
    Real.sin φ * (a.1 + 1 / 2 - l) = Real.cos φ * ((a.1 + 1 / 2 - l) ^ 2 - Real.cos φ ^ 2 / 4)

/-- Except at these angles the points are in general position. -/
theorem isGeneral_halfTurn (a : Fin (n - 1) × Bool) {s : ℝ}
    (hs : ¬ IsBadAngle a (turnAngle a.2 s)) : IsGeneral fun k => halfTurn a k s := by
  obtain ⟨hC, hl⟩ := not_or.1 hs
  set C := Real.cos (turnAngle a.2 s)
  set S := Real.sin (turnAngle a.2 s)
  have hO (t : Fin n) (h : ¬ (t.val = a.1.val ∨ t.val = a.1.val + 1)) :
      (halfTurn a t s).re = t ∧ (halfTurn a t s).im = 0 := by
    rw [halfTurn_other a (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')]
    simp
  have hL (t : Fin n) (h : t.val = a.1.val) :
      (halfTurn a t s).re = a.1 + 1 / 2 - C / 2 ∧ (halfTurn a t s).im = - (S / 2) := by
    rw [halfTurn_left a h]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, C, S]
    constructor <;> ring
  have hR (t : Fin n) (h : t.val = a.1.val + 1) :
      (halfTurn a t s).re = a.1 + 1 / 2 + C / 2 ∧ (halfTurn a t s).im = S / 2 := by
    rw [halfTurn_right a h]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, C, S]
    constructor <;> ring
  have hC1 := abs_le.1 (Real.abs_cos_le_one (turnAngle a.2 s))
  have hS1 := abs_le.1 (Real.abs_sin_le_one (turnAngle a.2 s))
  -- the moving strands are far from the others and near the plane of the axis
  have hM (t : Fin n) (h : t.val = a.1.val ∨ t.val = a.1.val + 1) :
      (a.1 : ℝ) ≤ (halfTurn a t s).re ∧ (halfTurn a t s).re ≤ a.1 + 1 ∧
        (halfTurn a t s).im ^ 2 ≤ 1 / 4 := by
    rcases h with h | h
    · rw [(hL t h).1, (hL t h).2]
      refine ⟨by linarith, by linarith, by nlinarith⟩
    · rw [(hR t h).1, (hR t h).2]
      refine ⟨by linarith, by linarith, by nlinarith⟩
  have hfar (t p : Fin n) (h : t.val = a.1.val ∨ t.val = a.1.val + 1)
      (hp : ¬ (p.val = a.1.val ∨ p.val = a.1.val + 1)) : 1 ≤ |(halfTurn a t s).re - p| := by
    obtain ⟨h1, h2, -⟩ := hM t h
    obtain h' | h' : p.val + 1 ≤ a.1.val ∨ a.1.val + 2 ≤ p.val := by omega
    · have : (p : ℝ) + 1 ≤ a.1 := by exact_mod_cast h'
      exact le_trans (by linarith) (le_abs_self _)
    · have : (a.1 : ℝ) + 2 ≤ p := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
  have hinj : Function.Injective fun t => (halfTurn a t s).re := by
    intro i j hij
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only at hij
    by_cases hi : i.val = a.1.val ∨ i.val = a.1.val + 1 <;>
      by_cases hj : j.val = a.1.val ∨ j.val = a.1.val + 1
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · omega
      · rw [(hL i hi).1, (hR j hj).1] at hij
        exact hC (by linarith)
      · rw [(hR i hi).1, (hL j hj).1] at hij
        exact hC (by linarith)
      · omega
    · have := hfar i j hi hj
      rw [hij, (hO j hj).1, sub_self, abs_zero] at this
      linarith
    · have := hfar j i hj hi
      rw [← hij, (hO i hi).1, sub_self, abs_zero] at this
      linarith
    · rw [(hO i hi).1, (hO j hj).1] at hij
      exact hne' (by exact_mod_cast hij)
  refine ⟨fun i j hij => hinj (neg_injective hij), fun i j k hij hjk hki h => ?_⟩
  -- the line through the three points
  have hx : (halfTurn a j s).re - (halfTurn a i s).re ≠ 0 := sub_ne_zero.2 (hinj.ne hij.symm)
  obtain ⟨α, β, h1, h2, h3⟩ : ∃ α β : ℝ,
      (halfTurn a i s).re ^ 2 - (halfTurn a i s).im = α * (halfTurn a i s).re + β ∧
      (halfTurn a j s).re ^ 2 - (halfTurn a j s).im = α * (halfTurn a j s).re + β ∧
      (halfTurn a k s).re ^ 2 - (halfTurn a k s).im = α * (halfTurn a k s).re + β := by
    let f (t : Fin n) : ℝ := (halfTurn a t s).re ^ 2 - (halfTurn a t s).im
    let α := (f j - f i) / ((halfTurn a j s).re - (halfTurn a i s).re)
    refine ⟨α, f i - α * (halfTurn a i s).re, by ring, ?_, ?_⟩
    · simp only [α, f]
      field_simp
      ring
    · simp only [α, f]
      field_simp
      linear_combination -h
  -- two resting strands
  have h2r (p q m : Fin n) (hpq : p ≠ q) (hqm : q ≠ m) (hmp : m ≠ p)
      (hp : ¬ (p.val = a.1.val ∨ p.val = a.1.val + 1))
      (hq : ¬ (q.val = a.1.val ∨ q.val = a.1.val + 1))
      (ep : (halfTurn a p s).re ^ 2 - (halfTurn a p s).im = α * (halfTurn a p s).re + β)
      (eq : (halfTurn a q s).re ^ 2 - (halfTurn a q s).im = α * (halfTurn a q s).re + β)
      (em : (halfTurn a m s).re ^ 2 - (halfTurn a m s).im = α * (halfTurn a m s).re + β) :
      False := by
    have hpq' : (p : ℝ) - q ≠ 0 := sub_ne_zero.2 fun h => hpq (Fin.ext (by exact_mod_cast h))
    rw [(hO p hp).1, (hO p hp).2] at ep
    rw [(hO q hq).1, (hO q hq).2] at eq
    have hα : α = p + q := mul_left_cancel₀ hpq' (by linear_combination eq - ep)
    have hy : (halfTurn a m s).im = ((halfTurn a m s).re - p) * ((halfTurn a m s).re - q) := by
      rw [hα] at ep em
      linear_combination ep - em
    by_cases hm : m.val = a.1.val ∨ m.val = a.1.val + 1
    · have h1 := mul_le_mul (hfar m p hm hp) (hfar m q hm hq) zero_le_one (abs_nonneg _)
      rw [← abs_mul, ← hy, one_mul] at h1
      have h2 := (hM m hm).2.2
      nlinarith [sq_abs (halfTurn a m s).im]
    · rw [(hO m hm).1, (hO m hm).2] at hy
      rcases mul_eq_zero.1 hy.symm with h | h
      · exact hmp (Fin.ext (by exact_mod_cast sub_eq_zero.1 h))
      · exact hqm.symm (Fin.ext (by exact_mod_cast sub_eq_zero.1 h))
  -- two moving strands
  have h2m (p q m : Fin n) (hp : p.val = a.1.val) (hq : q.val = a.1.val + 1)
      (hm : ¬ (m.val = a.1.val ∨ m.val = a.1.val + 1))
      (ep : (halfTurn a p s).re ^ 2 - (halfTurn a p s).im = α * (halfTurn a p s).re + β)
      (eq : (halfTurn a q s).re ^ 2 - (halfTurn a q s).im = α * (halfTurn a q s).re + β)
      (em : (halfTurn a m s).re ^ 2 - (halfTurn a m s).im = α * (halfTurn a m s).re + β) :
      False := by
    rw [(hL p hp).1, (hL p hp).2] at ep
    rw [(hR q hq).1, (hR q hq).2] at eq
    rw [(hO m hm).1, (hO m hm).2] at em
    refine hl ⟨m, hm, ?_⟩
    linear_combination (ep - em) * (a.1 + 1 / 2 - m + C / 2 : ℝ) -
      (eq - em) * (a.1 + 1 / 2 - m - C / 2 : ℝ)
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  by_cases hi : i.val = a.1.val ∨ i.val = a.1.val + 1 <;>
    by_cases hj : j.val = a.1.val ∨ j.val = a.1.val + 1 <;>
    by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · omega
  · rcases hi with hi | hi
    · exact h2m i j k hi (by omega) hk h1 h2 h3
    · exact h2m j i k (by omega) hi hk h2 h1 h3
  · rcases hi with hi | hi
    · exact h2m i k j hi (by omega) hj h1 h3 h2
    · exact h2m k i j (by omega) hi hj h3 h1 h2
  · exact h2r j k i hjk hki hij hj hk h2 h3 h1
  · rcases hj with hj | hj
    · exact h2m j k i hj (by omega) hi h2 h3 h1
    · exact h2m k j i (by omega) hj hi h3 h2 h1
  · exact h2r k i j hki hij hjk hk hi h3 h1 h2
  · exact h2r i j k hij hjk hki hi hj h1 h2 h3
  · exact h2r i j k hij hjk hki hi hj h1 h2 h3

/-- During a half turn the points are in general position except at finitely many times. -/
theorem finite_not_isGeneral_halfTurn (a : Fin (n - 1) × Bool) :
    {s : ℝ | ¬ IsGeneral fun k => halfTurn a k s}.Finite := by
  have hroots (d : ℝ) (hd : d ≠ 0) :
      {C : ℝ | (1 - C ^ 2) * d ^ 2 = (C * (d ^ 2 - C ^ 2 / 4)) ^ 2}.Finite := by
    let p : Polynomial ℝ :=
      (1 - .X ^ 2) * .C (d ^ 2) - (.X * (.C (d ^ 2) - .X ^ 2 * .C (1 / 4))) ^ 2
    have hp : p ≠ 0 := fun h => hd (by simpa [p] using congrArg (Polynomial.eval 0) h)
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun C hC => ?_
    have hC' : (1 - C ^ 2) * d ^ 2 = (C * (d ^ 2 - C ^ 2 / 4)) ^ 2 := hC
    show Polynomial.eval C p = 0
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hC'
  have hd (l : Fin n) (hl : ¬ (l.val = a.1.val ∨ l.val = a.1.val + 1)) :
      1 < (a.1 + 1 / 2 - l : ℝ) ^ 2 := by
    obtain h' | h' : l.val + 1 ≤ a.1.val ∨ a.1.val + 2 ≤ l.val := by omega
    · have : (l : ℝ) + 1 ≤ a.1 := by exact_mod_cast h'
      nlinarith
    · have : (a.1 : ℝ) + 2 ≤ l := by exact_mod_cast h'
      nlinarith
  have hmem (s : ℝ) (hs : ¬ IsGeneral fun k => halfTurn a k s) : s ∈ Icc 0 1 := by
    have hbad := not_imp_comm.1 (isGeneral_halfTurn a) hs
    by_contra hs'
    have hsin : Real.sin (turnAngle a.2 s) = 0 := by
      rcases le_total s 0 with h | h
      · rw [turnAngle_of_nonpos _ h, Real.sin_zero]
      · have h1 : 1 ≤ s := le_of_lt (not_le.1 fun h' => hs' ⟨h, h'⟩)
        cases a.2
        · rw [turnAngle_false_of_one_le h1, Real.sin_pi]
        · rw [turnAngle_true_of_one_le h1, Real.sin_neg, Real.sin_pi, neg_zero]
    have hcos : Real.cos (turnAngle a.2 s) ^ 2 = 1 := by
      simpa [hsin] using Real.sin_sq_add_cos_sq (turnAngle a.2 s)
    rcases hbad with h | ⟨l, hl, h⟩
    · simp [h] at hcos
    · have h1 := hd l hl
      rw [hsin, zero_mul, hcos] at h
      rcases mul_eq_zero.1 h.symm with h | h
      · simp [h] at hcos
      · linarith
  have hcos (s : ℝ) :
      Real.cos (turnAngle a.2 s) = Real.cos (Real.pi * Real.smoothTransition s) := by
    cases h : a.2 <;> simp [turnAngle]
  have hfin := finite_iUnion fun l : {l : Fin n // ¬ (l.val = a.1.val ∨ l.val = a.1.val + 1)} =>
    hroots (a.1 + 1 / 2 - l.1) fun h => absurd (hd l.1 l.2) (by rw [h]; norm_num)
  refine Finite.of_finite_image (f := fun s => Real.cos (turnAngle a.2 s))
    (((finite_singleton (0 : ℝ)).union hfin).subset ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    rcases not_imp_comm.1 (isGeneral_halfTurn a) hs with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · refine Or.inr (mem_iUnion.2 ⟨⟨l, hl⟩, ?_⟩)
      show (1 - _) * _ = _
      rw [← h, mul_pow, Real.sin_sq]
  · intro s hs t ht h
    simp only [hcos] at h
    have hI (s : ℝ) : Real.pi * Real.smoothTransition s ∈ Icc 0 Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s),
        mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one s)⟩
    have h1 := mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hI s) (hI t) h)
    rcases lt_trichotomy s t with h2 | h2 | h2
    · exact absurd h1 (Real.smoothTransition_lt_of_lt (hmem s hs).1 (hmem t ht).2 h2).ne
    · exact h2
    · exact absurd h1 (Real.smoothTransition_lt_of_lt (hmem t ht).1 (hmem s hs).2 h2).ne'

/-- Points in general position stay so under a permutation of their names. -/
theorem IsGeneral.isGeneralAt {P : Fin n → ℂ} (hP : IsGeneral P) {β : Blocks n} {δ θ : ℝ}
    (σ : Equiv.Perm (Fin n)) (h : ∀ k, β.turn δ k θ = P (σ k)) :
    IsGeneralAt (β.radius δ) (β.height δ) θ := by
  refine ⟨fun i j hij => ?_, fun i j k hij hjk hki => ?_⟩
  · simp only [height, h] at hij
    exact σ.injective (hP.injective hij)
  · simp only [radius, height, h]
    exact hP.line (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hki)

/-- At rest the points are in general position. -/
theorem isGeneral_natCast : IsGeneral fun k : Fin n => (k.val : ℂ) := by
  refine ⟨fun i j hij => Fin.ext (by simpa using hij), fun i j k hij hjk hki h => ?_⟩
  have hne {i j : Fin n} (h : i ≠ j) : (i.val : ℝ) - j.val ≠ 0 :=
    sub_ne_zero.2 fun h' => h (Fin.ext (by exact_mod_cast h'))
  simp only [Complex.natCast_re, Complex.natCast_im] at h
  refine mul_ne_zero (mul_ne_zero (hne hij) (hne hjk)) (hne hki) ?_
  linear_combination -h

/-- The strands can be put in general position at the rational angles. -/
theorem exists_isGeneralAt (n : ℕ) : ∃ δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ (β : Blocks n) (q : ℚ),
    IsGeneralAt (β.radius δ) (β.height δ) (q * Real.pi) := by
  have hbad : (⋃ (a : Fin (n - 1) × Bool) (x : ℚ),
      {δ : ℝ | ¬ IsGeneral fun k : Fin n => halfTurn a k (3 * x - δ)}).Countable := by
    refine countable_iUnion fun a => countable_iUnion fun x => ?_
    exact (finite_not_isGeneral_halfTurn a).countable.preimage (f := fun δ : ℝ => 3 * x - δ)
      (sub_right_injective)
  obtain ⟨δ, hδ, hδ'⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (by norm_num : (1 / 2 : ℝ) < 3 / 2))
  refine ⟨δ, Ioo_subset_Icc_self hδ', fun β q => ?_⟩
  have hδ' (a : Fin (n - 1) × Bool) (x : ℚ) : IsGeneral fun k : Fin n => halfTurn a k (3 * x - δ) :=
    not_not.1 fun h => hδ (mem_iUnion₂.2 ⟨a, x, h⟩)
  let x : ℚ := 2 * β.length * Int.fract (q / 2)
  have hx : 2 * β.length * Int.fract (q * Real.pi / (2 * Real.pi)) = (x : ℝ) := by
    rw [mul_comm (q : ℝ), mul_comm 2 Real.pi, mul_div_mul_left _ _ Real.pi_ne_zero]
    push_cast [x, Rat.cast_fract]
    rfl
  have hfr : Int.fract (x : ℝ) = (Int.fract x : ℚ) := (Rat.cast_fract x).symm
  cases h : β.getD ⌊(x : ℝ)⌋₊ none with
  | none =>
    refine isGeneral_natCast.isGeneralAt
      (β.slot ⌊(x : ℝ)⌋₊ * β.slot β.length ^ ⌊(q * Real.pi) / (2 * Real.pi)⌋) fun k => ?_
    rw [turn, hx, place, h]
    rfl
  | some a =>
    refine (hδ' a (Int.fract x)).isGeneralAt
      (β.slot ⌊(x : ℝ)⌋₊ * β.slot β.length ^ ⌊(q * Real.pi) / (2 * Real.pi)⌋) fun k => ?_
    rw [turn, hx, place, h, hfr]
    rfl

/-- Small waves slice the strands of all blocks of one length. -/
theorem exists_isSliced {δ : ℝ}
    (hδ : ∀ (β : Blocks n) (q : ℚ), IsGeneralAt (β.radius δ) (β.height δ) (q * Real.pi))
    (hc : ∀ β : Blocks n, IsConfLoop (β.slot β.length) (β.radius δ) (β.height δ)) (M : ℕ) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∀ᶠ m : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      IsSliced m (β.slot β.length) (ripple m a (a ^ 2) (β.radius δ))
        (ripple m a 0 (β.height δ)) := by
  have hM : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  choose a₀ ha₀ using fun β : Blocks n => Thin.exists_isSliced (hc β) (hδ β)
  obtain ⟨A, hA⟩ := (hM.image a₀).bddAbove
  exact ⟨A, fun a ha => (eventually_all_finite hM).2 fun β hβ =>
    ha₀ β a ((hA (mem_image_of_mem _ hβ)).trans ha)⟩

end KnotContact.Thin.Blocks
