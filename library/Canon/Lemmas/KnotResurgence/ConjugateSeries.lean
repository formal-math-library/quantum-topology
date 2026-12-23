/-
Galois conjugates of the series of a datum, with two examples over `ℚ(√-3)`.
-/
import Canon.KnotResurgence.ComplexVolume
import Canon.Lemmas.KnotResurgence.VolumeData
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugates of Neumann–Zagier series

* `coeff_perturbativeSeries_conjugate`, `oneLoop_conjugate`: the series and the torsion of a
  conjugate datum are the conjugates of those of the datum.
* `regularPair` has the two conjugates `e^(± π i / 3)`, with torsion of square `-3 / 4` and complex
  volumes `∓ i Vol`.
* `im_coeff_one_regularPair`: the first coefficient of the regular pair is not real.
-/

noncomputable section

open Complex Finset

open scoped Real Nat

namespace NeumannZagierDatum.ConjugateSeries

open MvPolynomial in
/-- The Laplacian of the formal Gaussian average. -/
def laplacian {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (q : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  ∑ a, ∑ b, C (P a b) * pderiv a (pderiv b q)

/-- The Laplacian of zero is zero. -/
lemma laplacian_zero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : laplacian P 0 = 0 := by
  simp [laplacian]

/-- Once an iterate of the Laplacian vanishes all later ones do. -/
lemma iterate_laplacian_eq_zero_of_le {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p : MvPolynomial ι ℂ) {m j : ℕ} (h : (laplacian P)^[m] p = 0) (hj : m ≤ j) :
    (laplacian P)^[j] p = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (laplacian_zero P) d

/-- A non-zero partial derivative has smaller degree. -/
lemma totalDegree_pderiv_lt {ι : Type*} {f : MvPolynomial ι ℂ} {i : ι}
    (h : MvPolynomial.pderiv i f ≠ 0) :
    (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
  classical
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup (MvPolynomial.pderiv i f).support
    (MvPolynomial.support_nonempty.mpr h) fun s => s.sum fun _ e => e
  have hm' : m + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    have h1 := MvPolynomial.coeff_pderiv f m (i := i)
    rw [h0, zero_mul] at h1
    exact MvPolynomial.mem_support_iff.mp hm h1
  have h2 := MvPolynomial.le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  have h3 : (MvPolynomial.pderiv i f).totalDegree = m.sum fun _ e => e := hdeg
  omega

/-- A non-zero Laplacian has smaller degree. -/
lemma laplacian_lt {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (q : MvPolynomial ι ℂ)
    (h : laplacian P q ≠ 0) : (laplacian P q).totalDegree < q.totalDegree := by
  have hterm : ∀ a b, MvPolynomial.pderiv a (MvPolynomial.pderiv b q) ≠ 0 →
      (MvPolynomial.C (P a b) * MvPolynomial.pderiv a (MvPolynomial.pderiv b q)).totalDegree <
        q.totalDegree := by
    intro a b hab
    have hb : MvPolynomial.pderiv b q ≠ 0 := fun e => hab (by rw [e, map_zero])
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_pderiv_lt hab).trans (totalDegree_pderiv_lt hb)
  have hpos : 0 < q.totalDegree := by
    by_contra h0
    apply h
    have hz : ∀ b, MvPolynomial.pderiv b q = 0 := fun b => by
      by_contra hb
      exact h0 (lt_of_le_of_lt (Nat.zero_le _) (totalDegree_pderiv_lt hb))
    simp [laplacian, hz]
  unfold laplacian
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simpa using hpos.ne'))).mpr fun a _ => ?_
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simpa using hpos.ne'))).mpr fun b _ => ?_
  by_cases hab : MvPolynomial.pderiv a (MvPolynomial.pderiv b q) = 0
  · simpa [hab] using hpos
  · exact hterm a b hab

/-- Iterates of the Laplacian beyond the degree vanish. -/
lemma iterate_laplacian_eq_zero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p : MvPolynomial ι ℂ) : (laplacian P)^[p.totalDegree + 1] p = 0 := by
  induction hd : p.totalDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases h : laplacian P p = 0
    · rw [Function.iterate_succ_apply, h]
      exact Function.iterate_fixed (laplacian_zero P) d
    · have hlt := laplacian_lt P p h
      rw [hd] at hlt
      rw [Function.iterate_succ_apply]
      exact iterate_laplacian_eq_zero_of_le P _ (ih _ hlt _ rfl) (by omega)

/-- The average can be summed up to any order at which the iterated Laplacian vanishes. -/
lemma gaussianAverage_eq {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ)
    (m : ℕ) (h : (laplacian P)^[m] p = 0) :
    MvPolynomial.gaussianAverage P p = ∑ j ∈ range m,
      MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ)) := by
  have key : ∀ n, (laplacian P)^[n] p = 0 → ∀ n' ≥ n,
      (∑ j ∈ range n',
        MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ))) =
      ∑ j ∈ range n,
        MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ)) := by
    intro n hn n' hn'
    refine (Finset.sum_subset (range_subset_range.2 hn') fun j _ hj => ?_).symm
    rw [iterate_laplacian_eq_zero_of_le P p hn (by simpa using hj)]
    simp
  have h1 := key _ (iterate_laplacian_eq_zero P p) (max (p.totalDegree + 1) m) (le_max_left _ _)
  have h2 := key _ h (max (p.totalDegree + 1) m) (le_max_right _ _)
  exact h1.symm.trans h2

/-- The Laplacian is additive. -/
lemma laplacian_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (p q : MvPolynomial ι ℂ) :
    laplacian P (p + q) = laplacian P p + laplacian P q := by
  simp [laplacian, mul_add, sum_add_distrib]

/-- The Laplacian commutes with constants. -/
lemma laplacian_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (c : ℂ) (p : MvPolynomial ι ℂ) :
    laplacian P (MvPolynomial.C c * p) = MvPolynomial.C c * laplacian P p := by
  simp only [laplacian, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- Iterates of the Laplacian are additive. -/
lemma iterate_laplacian_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (j : ℕ)
    (p q : MvPolynomial ι ℂ) :
    (laplacian P)^[j] (p + q) = (laplacian P)^[j] p + (laplacian P)^[j] q := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, laplacian_add]

/-- Iterates of the Laplacian commute with constants. -/
lemma iterate_laplacian_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (j : ℕ) (c : ℂ)
    (p : MvPolynomial ι ℂ) :
    (laplacian P)^[j] (MvPolynomial.C c * p) = MvPolynomial.C c * (laplacian P)^[j] p := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, laplacian_C_mul]

/-- The formal Gaussian average is additive. -/
theorem gaussianAverage_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p q : MvPolynomial ι ℂ) :
    MvPolynomial.gaussianAverage P (p + q) =
      MvPolynomial.gaussianAverage P p + MvPolynomial.gaussianAverage P q := by
  have hp : (laplacian P)^[max (p.totalDegree + 1) (q.totalDegree + 1)] p = 0 :=
    iterate_laplacian_eq_zero_of_le P p (iterate_laplacian_eq_zero P p) (le_max_left _ _)
  have hq : (laplacian P)^[max (p.totalDegree + 1) (q.totalDegree + 1)] q = 0 :=
    iterate_laplacian_eq_zero_of_le P q (iterate_laplacian_eq_zero P q) (le_max_right _ _)
  rw [gaussianAverage_eq P (p + q) _ (by rw [iterate_laplacian_add, hp, hq, add_zero]),
    gaussianAverage_eq P p _ hp, gaussianAverage_eq P q _ hq, ← sum_add_distrib]
  simp only [iterate_laplacian_add, map_add, add_div]

/-- The formal Gaussian average is homogeneous. -/
theorem gaussianAverage_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (c : ℂ)
    (p : MvPolynomial ι ℂ) :
    MvPolynomial.gaussianAverage P (MvPolynomial.C c * p) =
      c * MvPolynomial.gaussianAverage P p := by
  have h := iterate_laplacian_eq_zero P p
  rw [gaussianAverage_eq P _ _ (by rw [iterate_laplacian_C_mul, h, mul_zero]),
    gaussianAverage_eq P p _ h, Finset.mul_sum]
  simp only [iterate_laplacian_C_mul, map_mul, MvPolynomial.constantCoeff_C, mul_div_assoc]


/-- The monomial `x ^ a y ^ b` in two variables. -/
def mono (a b : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1

/-- A monomial is a product of powers of the variables. -/
lemma mono_eq (a b : ℕ) : mono a b = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  simp [mono, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]

/-- The derivative of a monomial in the first variable. -/
lemma pderiv_mono_zero (a b : ℕ) :
    MvPolynomial.pderiv 0 (mono a b) = MvPolynomial.C (a : ℂ) * mono (a - 1) b := by
  rw [mono, MvPolynomial.pderiv_monomial, mono, MvPolynomial.C_mul_monomial]
  have hs : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b - Finsupp.single 0 1 =
      Finsupp.single 0 (a - 1) + Finsupp.single 1 b := by
    ext i; fin_cases i <;> simp
  rw [hs]
  simp

/-- The derivative of a monomial in the second variable. -/
lemma pderiv_mono_one (a b : ℕ) :
    MvPolynomial.pderiv 1 (mono a b) = MvPolynomial.C (b : ℂ) * mono a (b - 1) := by
  rw [mono, MvPolynomial.pderiv_monomial, mono, MvPolynomial.C_mul_monomial]
  have hs : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b - Finsupp.single 1 1 =
      Finsupp.single 0 a + Finsupp.single 1 (b - 1) := by
    ext i; fin_cases i <;> simp
  rw [hs]
  simp

/-- The constant term of a monomial. -/
lemma constantCoeff_mono (a b : ℕ) :
    MvPolynomial.constantCoeff (mono a b) = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [mono_eq]
  rcases a with _ | a <;> rcases b with _ | b <;> simp

/-- The Laplacian of a monomial. -/
lemma laplacian_mono (P : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℕ) :
    laplacian P (mono a b) =
      MvPolynomial.C (P 0 0 * a * (a - 1 : ℕ)) * mono (a - 2) b +
        MvPolynomial.C ((P 0 1 + P 1 0) * a * b) * mono (a - 1) (b - 1) +
        MvPolynomial.C (P 1 1 * b * (b - 1 : ℕ)) * mono a (b - 2) := by
  simp only [laplacian, Fin.sum_univ_two, pderiv_mono_zero, pderiv_mono_one,
    MvPolynomial.pderiv_C_mul, Nat.sub_sub, map_mul, map_add]
  ring

/-- The moment of `x ^ a y ^ b` is the finite sum of its iterated Laplacians. -/
lemma average_mono (P : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℕ) (h : a + b ≤ 6) :
    MvPolynomial.gaussianAverage P (mono a b) = ∑ j ∈ range 7,
      MvPolynomial.constantCoeff ((laplacian P)^[j] (mono a b)) / ((2 : ℂ) ^ j * (j ! : ℂ)) := by
  refine gaussianAverage_eq P _ _ (iterate_laplacian_eq_zero_of_le P _
    (iterate_laplacian_eq_zero P _) ?_)
  have h1 := MvPolynomial.totalDegree_monomial_le
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℂ)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl] at h1
  simp only [mono]
  exact Nat.succ_le_succ (h1.trans h)

/-- The constant term of the iterated Laplacian of a monomial, by recursion. -/
lemma constantCoeff_iterate_succ (P : Matrix (Fin 2) (Fin 2) ℂ) (j a b : ℕ) :
    MvPolynomial.constantCoeff ((laplacian P)^[j + 1] (mono a b)) =
      P 0 0 * a * (a - 1 : ℕ) * MvPolynomial.constantCoeff ((laplacian P)^[j] (mono (a - 2) b)) +
        (P 0 1 + P 1 0) * a * b *
          MvPolynomial.constantCoeff ((laplacian P)^[j] (mono (a - 1) (b - 1))) +
        P 1 1 * b * (b - 1 : ℕ) *
          MvPolynomial.constantCoeff ((laplacian P)^[j] (mono a (b - 2))) := by
  rw [Function.iterate_succ_apply, laplacian_mono, iterate_laplacian_add, iterate_laplacian_add,
    iterate_laplacian_C_mul, iterate_laplacian_C_mul, iterate_laplacian_C_mul]
  simp only [map_add, map_mul, MvPolynomial.constantCoeff_C]

/-- The moment of `x ^ 6 y ^ 0`. -/
lemma moment_6_0 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 6 0) = 15 * P 0 0 ^ 3 := by
  rw [average_mono P 6 0 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 0 y ^ 6`. -/
lemma moment_0_6 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 0 6) = 15 * P 1 1 ^ 3 := by
  rw [average_mono P 0 6 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 4 y ^ 0`. -/
lemma moment_4_0 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 4 0) = 3 * P 0 0 ^ 2 := by
  rw [average_mono P 4 0 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 0 y ^ 4`. -/
lemma moment_0_4 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 0 4) = 3 * P 1 1 ^ 2 := by
  rw [average_mono P 0 4 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 2 y ^ 0`. -/
lemma moment_2_0 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 2 0) = P 0 0 := by
  rw [average_mono P 2 0 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]

/-- The moment of `x ^ 0 y ^ 2`. -/
lemma moment_0_2 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 0 2) = P 1 1 := by
  rw [average_mono P 0 2 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]

/-- The moment of `x ^ 1 y ^ 1`. -/
lemma moment_1_1 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 1 1) = (P 0 1 + P 1 0) / 2 := by
  rw [average_mono P 1 1 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]

/-- The moment of `x ^ 0 y ^ 0`. -/
lemma moment_0_0 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 0 0) = 1 := by
  rw [average_mono P 0 0 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]

/-- The moment of `x ^ 3 y ^ 1`. -/
lemma moment_3_1 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 3 1) = 3 * P 0 0 * ((P 0 1 + P 1 0) / 2) := by
  rw [average_mono P 3 1 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 1 y ^ 3`. -/
lemma moment_1_3 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 1 3) = 3 * P 1 1 * ((P 0 1 + P 1 0) / 2) := by
  rw [average_mono P 1 3 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The moment of `x ^ 3 y ^ 3`. -/
lemma moment_3_3 (P : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.gaussianAverage P (mono 3 3) = 9 * P 0 0 * P 1 1 * ((P 0 1 + P 1 0) / 2) + 6 *
        ((P 0 1 + P 1 0) / 2) ^ 3 := by
  rw [average_mono P 3 3 (by omega)]
  simp only [sum_range_succ', sum_range_zero, constantCoeff_iterate_succ,
    Function.iterate_zero_apply, constantCoeff_mono]
  norm_num [Nat.factorial]
  ring

/-- The coefficient of `exp E` at `n` for a series without constant term. -/
lemma coeff_exp_subst {S : Type*} [CommRing S] [Algebra ℚ S] (E : PowerSeries S)
    (hE : PowerSeries.constantCoeff E = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ).subst E) =
      ∑ j ∈ range (n + 1), (1 / (j ! : ℚ)) • PowerSeries.coeff n (E ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hE)]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp
  · intro d hd
    simp only [Function.mem_support] at hd
    by_contra hdn
    apply hd
    have : PowerSeries.coeff n (E ^ d) = 0 := by
      apply PowerSeries.coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hE)
      simp only [coe_range, Set.mem_Iio, not_lt] at hdn
      exact_mod_cast hdn
    simp [this]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent series has no constant term. -/
lemma constantCoeff_exponentSeries (D : NeumannZagierDatum ι) :
    PowerSeries.constantCoeff D.exponentSeries = 0 := by
  simp [exponentSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι) (ψ : ℂ →+* ℂ)

/-- Polylogarithms of negative index commute with field automorphisms. -/
theorem negPolylog_map (n : ℕ) (x : ℂ) :
    negPolylog n (ψ x) = ψ (negPolylog n x) := by
  simp [negPolylog, map_sum, map_div₀]

/-- The exponent series of a conjugate datum is the conjugate series. -/
theorem exponentSeries_conjugate :
    (D.conjugate ψ).exponentSeries =
      PowerSeries.map (MvPolynomial.map ψ) D.exponentSeries := by
  have hB : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = ((D.B.map (Int.cast : ℤ → ℂ))⁻¹).map ψ := by
    conv_lhs => rw [show D.B.map (Int.cast : ℤ → ℂ) = ψ.mapMatrix (D.B.map (Int.cast : ℤ → ℂ)) by
      ext; simp]
    rw [Matrix.inv_def, Matrix.inv_def, ← ψ.map_det, ← ψ.map_adjugate]
    ext; simp [Ring.inverse_eq_inv']
  refine PowerSeries.ext fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [exponentSeries]
  simp only [exponentSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk, if_neg hm, map_add]
  refine congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_
  · simp [conjugate, map_sum, ← negPolylog_map, map_ratCast, map_div₀]
  · split_ifs with h
    · simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_div₀, map_neg,
        map_ofNat]
      refine sum_congr rfl fun i _ => ?_
      rw [show (D.conjugate ψ).B = D.B from rfl, show (D.conjugate ψ).ν = D.ν from rfl]
      conv_lhs => rw [hB]
      simp [Matrix.mulVec, dotProduct, map_sum]
    · simp
  · split_ifs with h
    · simp only [MvPolynomial.map_C, map_div₀, map_sum, map_mul, map_ofNat, map_intCast,
        quadraticMatrix]
      rw [show (D.conjugate ψ).B = D.B from rfl]
      conv_lhs => rw [hB]
      simp [Matrix.mul_apply, map_sum, conjugate]
    · simp

/-- The propagator of a conjugate datum is the conjugate propagator. -/
theorem propagator_conjugate :
    (D.conjugate ψ).propagator = D.propagator.map ψ := by
  have hmap : ∀ M : Matrix ι ι ℂ, (M.map ψ)⁻¹ = M⁻¹.map ψ := fun M => by
    rw [Matrix.inv_def, Matrix.inv_def, show M.map ψ = ψ.mapMatrix M from rfl, ← ψ.map_det,
      ← ψ.map_adjugate]
    ext; simp [Ring.inverse_eq_inv']
  rw [propagator, propagator, ← hmap]
  congr 1
  ext i j
  have hq : (D.conjugate ψ).quadraticMatrix = D.quadraticMatrix.map ψ := by
    rw [quadraticMatrix, quadraticMatrix, Matrix.map_mul, ← hmap]
    simp [conjugate, Matrix.map_map, Function.comp_def]
  have hz : ∀ t, (D.conjugate ψ).z t = ψ (D.z t) := fun _ => rfl
  by_cases h : i = j
  · simp [hq, h, hz]
  · simp [hq, h]

/-- The Gaussian average commutes with field automorphisms. -/
theorem gaussianAverage_map {κ : Type*} [Fintype κ] (P : Matrix κ κ ℂ) (p : MvPolynomial κ ℂ) :
    MvPolynomial.gaussianAverage (P.map ψ) (MvPolynomial.map ψ p) =
      ψ (MvPolynomial.gaussianAverage P p) := by
  have hL : ∀ q : MvPolynomial κ ℂ,
      laplacian (P.map ψ) (MvPolynomial.map ψ q) = MvPolynomial.map ψ (laplacian P q) := fun q => by
    simp [laplacian, map_sum, MvPolynomial.pderiv_map]
  have hj : ∀ j q, (laplacian (P.map ψ))^[j] (MvPolynomial.map ψ q) =
      MvPolynomial.map ψ ((laplacian P)^[j] q) := fun j q =>
    (Function.Semiconj.iterate_right (f := MvPolynomial.map ψ) (fun q => (hL q).symm) j q).symm
  rw [gaussianAverage_eq P p _ (iterate_laplacian_eq_zero P p),
    gaussianAverage_eq (P.map ψ) _ (p.totalDegree + 1)
      (by rw [hj, iterate_laplacian_eq_zero, map_zero]), map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [hj, MvPolynomial.constantCoeff_map, map_div₀, map_ofNat]

/-- The coefficients of the conjugate series are the conjugates of the coefficients. -/
theorem coeff_perturbativeSeries_conjugate (k : ℕ) :
    PowerSeries.coeff k (D.conjugate ψ).perturbativeSeries =
      ψ (PowerSeries.coeff k D.perturbativeSeries) := by
  simp only [perturbativeSeries, PowerSeries.coeff_mk]
  rw [coeff_exp_subst _ (constantCoeff_exponentSeries _),
    coeff_exp_subst _ (constantCoeff_exponentSeries _), propagator_conjugate,
    exponentSeries_conjugate, ← gaussianAverage_map]
  congr 2
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_rat_smul (MvPolynomial.map ψ), ← map_pow, PowerSeries.coeff_map]

/-- The torsion of a conjugate datum is the conjugate torsion. -/
theorem oneLoop_conjugate : (D.conjugate ψ).oneLoop = ψ D.oneLoop := by
  simp only [oneLoop, map_div₀, map_ofNat, map_mul, map_prod, map_zpow₀, ψ.map_det]
  congr 2
  · congr 1
    ext i j
    simp [conjugate, Matrix.mul_diagonal]
  · simp [conjugate]

end

/-- The Laplacian lowers a power in one variable by two. -/
lemma laplacian_monomial (P : Matrix (Fin 1) (Fin 1) ℂ) (c : ℂ) (k : ℕ) :
    laplacian P (MvPolynomial.C c * MvPolynomial.X 0 ^ (k + 2)) =
      MvPolynomial.C (c * P 0 0 * (k + 2) * (k + 1)) * MvPolynomial.X 0 ^ k := by
  simp only [laplacian, Fin.sum_univ_one, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.pderiv_monomial_single, MvPolynomial.C_mul_monomial, Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 from rfl]
  congr 1
  push_cast
  ring

/-- The Laplacian of a constant is zero. -/
lemma laplacian_const (P : Matrix (Fin 1) (Fin 1) ℂ) (c : ℂ) :
    laplacian P (MvPolynomial.C c) = 0 := by
  simp [laplacian]

/-- The average of an even sextic is read off from the moments `σ`, `3 σ²`, `15 σ³`. -/
theorem gaussianAverage_sextic (P : Matrix (Fin 1) (Fin 1) ℂ) (a b c d : ℂ) :
    MvPolynomial.gaussianAverage P (MvPolynomial.C a * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C b * MvPolynomial.X 0 ^ 4 + MvPolynomial.C c * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C d) =
      15 * a * P 0 0 ^ 3 + 3 * b * P 0 0 ^ 2 + c * P 0 0 + d := by
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)
  set C := (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 1) ℂ)
  have h1 : laplacian P (C a * X ^ 6 + C b * X ^ 4 + C c * X ^ 2 + C d) =
      C (30 * a * P 0 0) * X ^ 4 + C (12 * b * P 0 0) * X ^ 2 + C (2 * c * P 0 0) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P a 4, laplacian_monomial P b 2, laplacian_monomial P c 0,
      laplacian_const]
    norm_num [map_ofNat]
    ring
  have h2 : laplacian P (C (30 * a * P 0 0) * X ^ 4 + C (12 * b * P 0 0) * X ^ 2 +
      C (2 * c * P 0 0)) = C (360 * a * P 0 0 ^ 2) * X ^ 2 + C (24 * b * P 0 0 ^ 2) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P _ 2, laplacian_monomial P _ 0, laplacian_const]
    norm_num [map_ofNat]
    ring
  have h3 : laplacian P (C (360 * a * P 0 0 ^ 2) * X ^ 2 + C (24 * b * P 0 0 ^ 2)) =
      C (720 * a * P 0 0 ^ 3) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P _ 0, laplacian_const]
    norm_num [map_ofNat]
    ring
  have h4 : laplacian P (C (720 * a * P 0 0 ^ 3)) = 0 := laplacian_const P _
  rw [gaussianAverage_eq P _ 4 (by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4])]
  simp only [sum_range_succ, sum_range_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply, h1, h2, h3]
  simp [C, X, Nat.factorial]
  ring

/-! ### The regular pair -/

/-- The two embeddings of `ℚ(√-3)`. -/
def embeddings : Fin 2 → (ℂ →+* ℂ) := ![RingHom.id ℂ, starRingEnd ℂ]

/-- The square of the regular shape. -/
theorem regularShape_sq : regularShape ^ 2 = regularShape - 1 := by
  have h := one_sub_one_div_regularShape
  have hne : regularShape ≠ 0 := exp_ne_zero _
  field_simp at h
  linear_combination -h

/-- The regular shape is not real. -/
theorem im_regularShape : regularShape.im = Real.sqrt 3 / 2 := by
  rw [regularShape_eq, exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- Every conjugate of the regular shape is itself or its complex conjugate, once each. -/
theorem existsUnique_embedding (ρ : ℂ →+* ℂ) :
    ∃! j, ∀ t, embeddings j (regularPair.z t) = ρ (regularPair.z t) := by
  have hne : starRingEnd ℂ regularShape ≠ regularShape := fun h => by
    have := congrArg Complex.im h
    rw [conj_im, im_regularShape] at this
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have hroot : ρ regularShape = regularShape ∨ ρ regularShape = starRingEnd ℂ regularShape := by
    have h : ρ regularShape ^ 2 = ρ regularShape - 1 := by
      rw [← map_pow, regularShape_sq]; simp
    have hc : starRingEnd ℂ regularShape ^ 2 = starRingEnd ℂ regularShape - 1 := by
      rw [← map_pow, regularShape_sq]; simp
    have hsum : regularShape + starRingEnd ℂ regularShape = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne) (by linear_combination hc - regularShape_sq)
    rcases mul_eq_zero.mp (show (ρ regularShape - regularShape) *
        (ρ regularShape - starRingEnd ℂ regularShape) = 0 by
      linear_combination h - regularShape_sq + (regularShape - ρ regularShape) * hsum) with h | h
    · exact .inl (sub_eq_zero.mp h)
    · exact .inr (sub_eq_zero.mp h)
  rcases hroot with h | h
  · refine ⟨0, fun _ => by simp [regularPair, embeddings, h], fun j hj => ?_⟩
    fin_cases j
    · rfl
    · exact absurd (by simpa [regularPair, embeddings, h] using hj 0) hne
  · refine ⟨1, fun _ => by simp [regularPair, embeddings, h], fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by simpa [regularPair, embeddings, h] using (hj 0).symm) hne
    · rfl

/-- The torsion of the regular pair has square `-3 / 4`. -/
theorem oneLoop_regularPair_sq : regularPair.oneLoop ^ 2 = -3 / 4 := by
  have h : regularPair.oneLoop = (2 * regularShape - 1) / 2 := by
    simp only [oneLoop, regularPair, Fin.prod_univ_two, one_sub_one_div_regularShape]
    rw [show regularShape⁻¹ = 1 - regularShape by
      rw [← one_div]; linear_combination -one_sub_one_div_regularShape]
    simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
    linear_combination (-regularShape ^ 2 - regularShape + 1) * regularShape_sq
  rw [h]
  linear_combination regularShape_sq

/-- Square roots of the inverses of twice the torsions exist. -/
theorem exists_sqrt :
    ∃ c : Fin 2 → ℂ, ∀ j, c j ^ 2 * (2 * (regularPair.conjugate (embeddings j)).oneLoop) = 1 := by
  have hδ : ∀ j, 2 * (regularPair.conjugate (embeddings j)).oneLoop ≠ 0 := fun j h => by
    rw [mul_eq_zero, oneLoop_conjugate, map_eq_zero] at h
    have := oneLoop_regularPair_sq
    rw [h.resolve_left two_ne_zero] at this
    norm_num at this
  choose c hc using fun j : Fin 2 =>
    IsAlgClosed.exists_pow_nat_eq (2 * (regularPair.conjugate (embeddings j)).oneLoop)⁻¹ two_pos
  exact ⟨c, fun j => by rw [hc, inv_mul_cancel₀ (hδ j)]⟩

/-- The complex volumes `∓ i Vol` at the two conjugates. -/
def volumes : Fin 2 → ℂ :=
  ![-(I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ)), I *
      ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ)]

/-- `∓ i Vol` are, with the one shift `-π² / 2`, leading exponents at the two conjugates. -/
theorem isLeadingValue_volumes (j : Fin 2) :
    (regularPair.conjugate (embeddings j)).IsLeadingValue (-3) (volumes j) := by
  fin_cases j
  · show regularPair.IsLeadingValue (-3) (-(I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ)))
    have hz : ∀ i, regularPair.z i = regularShape := fun _ => rfl
    refine ⟨fun _ => π * I / 3, fun _ => π * I / 3, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hz, one_sub_one_div_regularShape, regularShape]
      exact ⟨rfl, rfl⟩
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> simp [regularPair] <;> ring
    · simp only [hz, one_sub_one_div_regularShape, log_regularShape, dilog_one_div_regularShape,
        Fin.sum_univ_two]
      simp [regularPair]
      linear_combination (4 * (π : ℂ) ^ 2 / 9) * I_sq
  · show (regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue (-3)
      (I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ))
    have hz : ∀ i, (regularPair.conjugate (starRingEnd ℂ)).z i = starRingEnd ℂ regularShape :=
      fun _ => rfl
    refine ⟨fun _ => -π * I / 3, fun _ => 5 * π * I / 3, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hz, one_sub_one_div_conj_regularShape, conj_regularShape]
      refine ⟨rfl, ?_⟩
      rw [show 5 * (π : ℂ) * I / 3 = -π * I / 3 + 2 * π * I by ring, exp_periodic]
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> simp [regularPair, conjugate] <;> ring
    · simp only [hz, Fin.sum_univ_two]
      rw [one_sub_one_div_conj_regularShape, one_div_conj_regularShape, log_conj_regularShape,
        dilog_regularShape]
      simp [regularPair, conjugate]
      linear_combination (4 * (π : ℂ) ^ 2 / 9) * I_sq

/-- `∓ i Vol` are complex volumes at the two conjugates. -/
theorem isComplexVolume_volumes (j : Fin 2) :
    (regularPair.conjugate (embeddings j)).IsComplexVolume (volumes j) :=
  ⟨-3, isLeadingValue_volumes j⟩

/-! ### The first coefficient of the regular pair -/

/-- The inverse of the regular shape. -/
theorem one_div_regularShape' : 1 / regularShape = 1 - regularShape := by
  linear_combination -one_sub_one_div_regularShape

/-- The quadratic form of the regular pair has every entry `1`. -/
lemma quadraticMatrix_regularPair : regularPair.quadraticMatrix = !![1, 1; 1, 1] := by
  have hB : (regularPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regularPair, Matrix.mul_apply, Fin.sum_univ_two]
  rw [quadraticMatrix, hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regularPair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]

/-- The propagator of the regular pair. -/
lemma propagator_regularPair : regularPair.propagator =
    !![(1 - 2 * regularShape) / 3, (regularShape - 2) / 3; (regularShape - 2) / 3,
        (1 - 2 * regularShape) / 3] := by
  have h1 : 1 / (1 - regularShape) = regularShape := by
    rw [div_eq_iff]
    · linear_combination regularShape_sq
    · intro h
      exact regularShape_ne_one (sub_eq_zero.1 h).symm
  refine Matrix.inv_eq_right_inv ?_
  rw [quadraticMatrix_regularPair]
  have hz : ∀ i, regularPair.z i = regularShape := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hz, h1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.vecHead,
      Matrix.vecTail, -one_div] <;>
    grind [regularShape_sq]

/-- The first coefficient of the series of the regular pair, plus `1/8`. -/
theorem coeff_one_regularPair :
    PowerSeries.coeff 1 regularPair.perturbativeSeries + 1 / 8 =
      -(11 / (72 * (Complex.I * Real.sqrt 3))) := by
  have hI : Complex.I * (Real.sqrt 3 : ℂ) = 2 * regularShape - 1 := by
    apply Complex.ext
    · have : regularShape.re = 1 / 2 := by
        rw [regularShape_eq, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      simp [this]
    · simp [im_regularShape]; ring
  have hB : (regularPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regularPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : (1 / regularShape) / (1 - 1 / regularShape) = -regularShape := by
    rw [one_sub_one_div_regularShape, one_div_regularShape',
      div_eq_iff (show regularShape ≠ 0 from exp_ne_zero _)]
    linear_combination regularShape_sq
  have hz : ∀ i, regularPair.z i = regularShape := fun _ => rfl
  have hL : Complex.negPolylog 0 (1 / regularShape) = -regularShape ∧
      Complex.negPolylog 1 (1 / regularShape) = -1 ∧
      Complex.negPolylog 2 (1 / regularShape) = 2 * regularShape - 1 := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
    refine ⟨?_, ?_⟩ <;> grind [regularShape_sq]
  have hν : ∀ i, regularPair.ν i = ![2, -1] i := fun _ => rfl
  have hf : ∀ i, regularPair.f i = 0 := fun i => by fin_cases i <;> rfl
  rw [perturbativeSeries, PowerSeries.coeff_mk,
    coeff_exp_subst _ (constantCoeff_exponentSeries regularPair)]
  have h1 : PowerSeries.coeff 1 regularPair.exponentSeries =
      MvPolynomial.C (1/6 : ℂ) * mono 3 0 + MvPolynomial.C ((regularShape - 1)/2) * mono 1 0 +
      MvPolynomial.C (1/6 : ℂ) * mono 0 3 + MvPolynomial.C ((regularShape - 1)/2) * mono 0 1 := by
    apply MvPolynomial.funext
    intro x
    simp [sum_range_succ, exponentSeries, hz, hL, hB, hν, Matrix.mulVec, dotProduct,
      Nat.factorial, Fin.sum_univ_two, mono_eq, -one_div]
    ring
  have h2 : PowerSeries.coeff 2 regularPair.exponentSeries =
      MvPolynomial.C ((2 * regularShape - 1)/24) * mono 4 0 + MvPolynomial.C (-1/4 : ℂ) * mono 2 0 +
      MvPolynomial.C ((2 * regularShape - 1)/24) * mono 0 4 + MvPolynomial.C (-1/4 : ℂ) * mono 0 2 +
      MvPolynomial.C (-regularShape/6) * mono 0 0 := by
    apply MvPolynomial.funext
    intro x
    simp [sum_range_succ, exponentSeries, hz, hL, hf, Nat.factorial, Fin.sum_univ_two, mono_eq,
      -one_div]
    ring
  have h0 := constantCoeff_exponentSeries regularPair
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  have hp : (∑ j ∈ range (2 * 1 + 1),
      (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (regularPair.exponentSeries ^ j)) =
      MvPolynomial.C (1/72 : ℂ) * mono 6 0 + MvPolynomial.C (1/36 : ℂ) * mono 3 3 +
      MvPolynomial.C (1/72 : ℂ) * mono 0 6 +
      MvPolynomial.C ((2 * regularShape - 1)/24 + (regularShape - 1)/12) * mono 4 0 +
      MvPolynomial.C ((regularShape - 1)/12) * mono 3 1 + MvPolynomial.C ((regularShape - 1)/12) *
          mono 1 3 +
      MvPolynomial.C ((2 * regularShape - 1)/24 + (regularShape - 1)/12) * mono 0 4 +
      MvPolynomial.C (-1/4 + (regularShape - 1)^2/8) * mono 2 0 + MvPolynomial.C ((regularShape -
          1)^2/4) * mono 1 1 +
      MvPolynomial.C (-1/4 + (regularShape - 1)^2/8) * mono 0 2 + MvPolynomial.C (-regularShape/6) *
          mono 0 0 := by
    have hsum : (∑ j ∈ range (2 * 1 + 1),
        (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (regularPair.exponentSeries ^ j)) =
        PowerSeries.coeff 2 regularPair.exponentSeries + MvPolynomial.C (1/2 : ℂ) *
          (PowerSeries.coeff 1 regularPair.exponentSeries *
            PowerSeries.coeff 1 regularPair.exponentSeries) := by
      simp [sum_range_succ, pow_two regularPair.exponentSeries, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_succ, h0, Algebra.smul_def]
    rw [hsum, h1, h2]
    apply MvPolynomial.funext
    intro x
    simp only [map_add, map_mul, MvPolynomial.eval_C, mono_eq, map_pow, MvPolynomial.eval_X]
    ring
  rw [hp, hI]
  simp only [gaussianAverage_add, gaussianAverage_C_mul, moment_6_0, moment_3_3, moment_0_6,
    moment_4_0, moment_3_1, moment_1_3, moment_0_4, moment_2_0, moment_1_1, moment_0_2,
    moment_0_0, propagator_regularPair]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h3 : (2 * regularShape - 1) ^ 2 = -3 := by linear_combination 4 * regularShape_sq
  have hne : (2 * regularShape - 1 : ℂ) ≠ 0 := fun h => by rw [h] at h3; norm_num at h3
  field_simp
  grind [regularShape_sq]

/-- The first coefficient of the series of the regular pair is not real. -/
theorem im_coeff_one_regularPair :
    (PowerSeries.coeff 1 regularPair.perturbativeSeries).im ≠ 0 := by
  have h := congrArg Complex.im coeff_one_regularPair
  rw [show (11 : ℂ) / (72 * (I * Real.sqrt 3)) = ((11 / (72 * Real.sqrt 3) : ℝ) : ℂ) * -I by
    push_cast
    field_simp
    linear_combination I_sq] at h
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, Complex.neg_re] at h
  have h8 : (1 / 8 : ℂ).im = 0 := by norm_num
  have := div_pos (show (0 : ℝ) < 11 by norm_num)
    (mul_pos (show (0 : ℝ) < 72 by norm_num) (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)))
  intro h0
  rw [h0, h8] at h
  linarith

end NeumannZagierDatum.ConjugateSeries

end
