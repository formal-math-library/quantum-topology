/-
The identity of labelled moves read at the label of each generator.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepMatrices

/-!
# An identity of moves at the labels of the generators

A differential may carry labels that are not zero, if they are the differences of a function of
the generators.  An identity of moves `F T + u • F' = D H + H E'` then gives at the value of this
function on each generator an identity of convolutions, with the coefficients of `D` at the
differences.  So on a class of generators in which the function is given on a part that the
differential keeps, the counts read there are homotopic.

The counts may be read at a point that is moved by the labels: for a homomorphism `σ` of the labels
into the integers a matrix is shifted when it has no coefficient of a multiplicity below `σ` of its
label, and at the label `ℓ` its coefficient of `n + σ ℓ` is then read as that of `n`.

## Main definitions

* `KnotFloer.SurgeryFormula.IsShifted`: no coefficients below the shift of their labels.

## Main results

* `KnotFloer.SurgeryFormula.exists_null_of_moves`: the homotopy on the class.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {N m : ℕ} {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y']

omit [Fintype Y] [Fintype Y'] in
/-- A product after a differential with labels the differences of `ℓ`, at the value of `ℓ`. -/
theorem convolve_twistedCoeff_graded {D : Matrix X X (TwistedRing N m)} {ℓ : X → ZMod m} {x : X}
    (hD : ∀ x' l, (D x x').coeff l ≠ 0 → l = ℓ x - ℓ x') (H : Matrix X Y (TwistedRing N m)) (z : Y)
    {n : ℤ} (hn : n < N) :
    convolve (fun x x' n => twistedCoeff N n (ℓ x - ℓ x') (D x x'))
        (fun x' z n => twistedCoeff N n (ℓ x') (H x' z)) x z n =
      twistedCoeff N n (ℓ x) ((D * H) x z) := by
  simp only [convolve, finsum_eq_sum_of_fintype, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [mul_comm (D x x'), twistedCoeff_mul_homogeneous (b := ℓ x - ℓ x') _
    (fun l hl => by_contra fun h => hl (hD x' l h)) hn, sub_sub_cancel]
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k _
    omega
  · intro k _
    omega
  · intro k _
    rw [sub_sub_cancel, mul_comm]

variable {σ : ZMod m →+ ℤ}

/-- *Shifted*: no coefficient of a multiplicity below `σ` of its label. -/
def IsShifted (σ : ZMod m →+ ℤ) (M : Matrix X Y (TwistedRing N m)) : Prop :=
  ∀ x y (n : ℤ) ℓ, n < N → n < σ ℓ → twistedCoeff N n ℓ (M x y) = 0

omit [Fintype X] [Fintype Y] in
/-- Sums of shifted matrices are shifted. -/
theorem IsShifted.add {M M' : Matrix X Y (TwistedRing N m)} (h : IsShifted σ M)
    (h' : IsShifted σ M') : IsShifted σ (M + M') := fun x y n ℓ hn hℓ => by
  rw [Matrix.add_apply, map_add, h x y n ℓ hn hℓ, h' x y n ℓ hn hℓ, add_zero]

omit [Fintype X] [Fintype Y'] in
/-- A shifted matrix after one of label zero is shifted. -/
theorem IsShifted.mul {M : Matrix X Y (TwistedRing N m)} {M' : Matrix Y Y' (TwistedRing N m)}
    (h : IsShifted σ M) (h' : IsUntwisted M') : IsShifted σ (M * M') := fun x z n ℓ hn hℓ => by
  rw [← convolve_twistedCoeff_right M h' ℓ x z hn, convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [h x y k ℓ (by omega) (by omega), zero_mul]

/-- A sum over an interval read from `a`, when the terms off the two intervals vanish. -/
private theorem sum_Icc_shift {f : ℤ → ZMod 2} {n m a : ℤ}
    (h : ∀ k ∈ Finset.Icc 0 m, k ∉ Finset.Icc a (a + n) → f k = 0)
    (h' : ∀ k ∈ Finset.Icc a (a + n), k ∉ Finset.Icc 0 m → f k = 0) :
    ∑ k ∈ Finset.Icc 0 m, f k = ∑ j ∈ Finset.Icc 0 n, f (j + a) := by
  have e : ∑ j ∈ Finset.Icc 0 n, f (j + a) = ∑ k ∈ Finset.Icc a (a + n), f k := by
    refine Finset.sum_nbij' (fun j => j + a) (fun k => k - a) ?_ ?_ ?_ ?_ ?_ <;>
      intro k hk <;> simp only [Finset.mem_Icc] at hk ⊢ <;> omega
  rw [e, ← Finset.sum_subset Finset.inter_subset_left fun k hk hn =>
      h k hk fun hk' => hn (Finset.mem_inter.2 ⟨hk, hk'⟩),
    Finset.sum_subset Finset.inter_subset_right fun k hk hn =>
      h' k hk fun hk' => hn (Finset.mem_inter.2 ⟨hk', hk⟩)]

omit [Fintype X] [Fintype Y'] in
/-- A product of a shifted matrix with counts of label zero, read at the moved point. -/
theorem convolve_shifted_right {M : Matrix X Y (TwistedRing N m)}
    {M' : Matrix Y Y' (TwistedRing N m)} (hM : IsShifted σ M) (hM' : IsUntwisted M') (ℓ : ZMod m)
    (x : X) (z : Y') {n : ℤ} (hn : n + σ ℓ < N) :
    convolve (fun x y k => twistedCoeff N (k + σ ℓ) ℓ (M x y)) (coefficientsAt M') x z n =
      twistedCoeff N (n + σ ℓ) ℓ ((M * M') x z) := by
  rw [← convolve_twistedCoeff_right M hM' ℓ x z hn]
  simp only [convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Eq.trans ?_ (sum_Icc_shift (n := n) (a := σ ℓ) ?_ ?_).symm
  · exact Finset.sum_congr rfl fun j _ => by rw [add_sub_add_right_eq_sub]
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rw [hM x y k ℓ (by omega) (by omega), zero_mul]
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rw [twistedCoeff_of_neg (show k < 0 by omega), zero_mul]

omit [Fintype Y] [Fintype Y'] in
/-- A product after a differential with labels the differences of `ℓ`, read at the moved point. -/
theorem convolve_shifted_graded {D : Matrix X X (TwistedRing N m)} {ℓ : X → ZMod m} {x : X}
    (hD : ∀ x' l, (D x x').coeff l ≠ 0 → l = ℓ x - ℓ x') (hsD : IsShifted σ D)
    {H : Matrix X Y (TwistedRing N m)} (hH : IsShifted σ H) (z : Y) {n : ℤ}
    (hn : n + σ (ℓ x) < N) :
    convolve (fun x x' k => twistedCoeff N (k + σ (ℓ x - ℓ x')) (ℓ x - ℓ x') (D x x'))
        (fun x' z k => twistedCoeff N (k + σ (ℓ x')) (ℓ x') (H x' z)) x z n =
      twistedCoeff N (n + σ (ℓ x)) (ℓ x) ((D * H) x z) := by
  rw [← convolve_twistedCoeff_graded hD H z hn]
  simp only [convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have e : σ (ℓ x - ℓ x') = σ (ℓ x) - σ (ℓ x') := map_sub σ _ _
  refine Eq.trans ?_ (sum_Icc_shift (n := n) (a := σ (ℓ x - ℓ x')) ?_ ?_).symm
  · exact Finset.sum_congr rfl fun j _ => by
      rw [show n + σ (ℓ x) - (j + σ (ℓ x - ℓ x')) = n - j + σ (ℓ x') by rw [e]; ring]
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rcases lt_or_ge k (σ (ℓ x - ℓ x')) with h | h
    · rw [hsD x x' k _ (by omega) h, zero_mul]
    · rw [hH x' z _ _ (by omega) (show n + σ (ℓ x) - k < σ (ℓ x') by omega), mul_zero]
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rcases lt_or_ge k 0 with h | h
    · rw [twistedCoeff_of_neg h, zero_mul]
    · rw [twistedCoeff_of_neg (show n + σ (ℓ x) - k < 0 by omega), mul_zero]

/-- **The homotopy on a class.**  On the part `good` of a class of generators, which holds the
labels `ℓ` and is kept by the differential, an identity of moves makes the counts read at the
labels, moved by `σ` of them, with the map of the moves homotopic below `N₀` to the moved ones. -/
theorem exists_null_of_moves {D : Matrix X X (TwistedRing N m)}
    {E' : Matrix Y' Y' (TwistedRing N m)} {F : Matrix X Y (TwistedRing N m)}
    {F' : Matrix X Y' (TwistedRing N m)} {T : Matrix Y Y' (TwistedRing N m)}
    {H : Matrix X Y' (TwistedRing N m)} {a : ZMod m} (hT : IsUntwisted T) (hE : IsUntwisted E')
    (h : F * T + (AddMonoidAlgebra.single a 1 : TwistedRing N m) • F' = D * H + H * E')
    (hsD : IsShifted σ D) (hsF : IsShifted σ F) (hsH : IsShifted σ H) {N₀ : ℤ}
    {cls good : X → Prop} {ℓ : X → ZMod m} (hN : ∀ x, cls x → good x → N₀ + σ (ℓ x) ≤ N)
    (hD : ∀ x x' l, good x → (D x x').coeff l ≠ 0 → good x' ∧ l = ℓ x - ℓ x')
    {b : X → X → ℤ → ZMod 2}
    (hb : ∀ x x', cls x → good x → ∀ n < N₀,
      b x x' n = twistedCoeff N (n + σ (ℓ x - ℓ x')) (ℓ x - ℓ x') (D x x'))
    (hb' : ∀ x x', ¬ good x → good x' → ∀ n < N₀, b x x' n = 0)
    (hcls : ∀ x x', cls x → ∀ n < N₀, b x x' n ≠ 0 → cls x')
    {fz : X → Y → ℤ → ZMod 2} {fh : X → Y' → ℤ → ZMod 2}
    (hfz : ∀ x y, cls x → good x → ∀ n < N₀,
      fz x y n = twistedCoeff N (n + σ (ℓ x)) (ℓ x) (F x y))
    (hfz' : ∀ x y, cls x → ¬ good x → ∀ n < N₀, fz x y n = 0)
    (hfh : ∀ x z, cls x → good x → ∀ n < N₀,
      fh x z n = twistedCoeff N (n + σ (ℓ x)) (ℓ x - a) (F' x z))
    (hfh' : ∀ x z, cls x → ¬ good x → ∀ n < N₀, fh x z n = 0) :
    ∃ K : {x // cls x} → Y' → ℤ → ZMod 2, (∀ x z n, n < 0 → K x z n = 0) ∧
      ∀ (x : {x // cls x}) z, ∀ n < N₀,
        convolve (fun x : {x // cls x} => fz x) (coefficientsAt T) x z n + fh x z n =
          convolve (fun x x' : {x // cls x} => b x x') K x z n +
            convolve K (coefficientsAt E') x z n := by
  classical
  set K : {x // cls x} → Y' → ℤ → ZMod 2 := fun x z n =>
    if good x ∧ 0 ≤ n then twistedCoeff N (n + σ (ℓ x)) (ℓ x) (H x z) else 0 with hK
  refine ⟨K, fun x z n hn => if_neg fun h => hn.not_ge h.2, fun ⟨x, hx⟩ z n hn => ?_⟩
  have hle : ∀ {k : ℤ}, k ∈ Finset.Icc 0 n → k < N₀ := fun hk =>
    (Finset.mem_Icc.1 hk).2.trans_lt hn
  by_cases hg : good x
  · have hnN : n + σ (ℓ x) < N := by linarith [hN x hx hg]
    have e₁ : convolve (fun x : {x // cls x} => fz x) (coefficientsAt T) ⟨x, hx⟩ z n =
        twistedCoeff N (n + σ (ℓ x)) (ℓ x) ((F * T) x z) := by
      rw [← convolve_shifted_right hsF hT (ℓ x) x z hnN]
      simp only [convolve, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k hk => by
        rw [hfz x y hx hg k (hle hk)]
    have e₂ : convolve K (coefficientsAt E') ⟨x, hx⟩ z n =
        twistedCoeff N (n + σ (ℓ x)) (ℓ x) ((H * E') x z) := by
      rw [← convolve_shifted_right hsH hE (ℓ x) x z hnN]
      simp only [convolve, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k hk => by
        simp only [K]
        rw [if_pos ⟨hg, (Finset.mem_Icc.1 hk).1⟩]
    have e₃ : convolve (fun x x' : {x // cls x} => b x x') K ⟨x, hx⟩ z n =
        twistedCoeff N (n + σ (ℓ x)) (ℓ x) ((D * H) x z) := by
      rw [← convolve_shifted_graded (fun x' l h => (hD x x' l hg h).2) hsD hsH z hnN]
      simp only [convolve, finsum_eq_sum_of_fintype]
      have hz : ∀ x', ¬ good x' → ∀ k, twistedCoeff N k (ℓ x - ℓ x') (D x x') = 0 := by
        intro x' hx' k
        rw [twistedCoeff_apply, show (D x x').coeff (ℓ x - ℓ x') = 0 from
          by_contra fun h => hx' (hD x x' _ hg h).1, map_zero]
      rw [← Finset.sum_subtype (Finset.univ.filter cls) (by simp)
        (fun x' => ∑ k ∈ Finset.Icc 0 n, b x x' k *
          if good x' ∧ 0 ≤ n - k then twistedCoeff N (n - k + σ (ℓ x')) (ℓ x') (H x' z) else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hg' : good x'
      · by_cases hc : cls x'
        · rw [if_pos hc]
          exact Finset.sum_congr rfl fun k hk => by
            rw [if_pos ⟨hg', sub_nonneg.2 (Finset.mem_Icc.1 hk).2⟩, hb x x' hx hg k (hle hk)]
        · rw [if_neg hc]
          refine (Finset.sum_eq_zero fun k hk => ?_).symm
          rw [← hb x x' hx hg k (hle hk), show b x x' k = 0 from
            by_contra fun h => hc (hcls x x' hx k (hle hk) h), zero_mul]
      · refine Eq.trans (b := 0) ?_ (Finset.sum_eq_zero fun k _ => ?_).symm
        · split_ifs with h1
          · simp [hg']
          · rfl
        · rw [hz x' hg', zero_mul]
    rw [e₁, e₂, e₃, hfh x z hx hg n hn, ← map_add, ← Matrix.add_apply, ← h, Matrix.add_apply,
      map_add, Matrix.smul_apply, smul_eq_mul, twistedCoeff_single_mul]
  · rw [hfh' x z hx hg n hn]
    simp only [convolve, finsum_eq_sum_of_fintype, K, hg, false_and, if_false, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k hk => by
      rw [hfz' x y hx hg k (hle hk), zero_mul]]
    refine (Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun k hk => ?_).symm
    split_ifs with hg'
    · rw [hb' x x' hg hg'.1 k (hle hk), zero_mul]
    · rw [mul_zero]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
