/-
Products of positive matrices contract towards rank one.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.SingularValueCompound
import Mathlib.Algebra.Order.Chebyshev

/-!
# Products of positive matrices

The normalised rows of a product of matrices whose entries lie in a fixed interval `[a, b]` of
positive numbers approach each other exponentially in the number of factors.  So such a product
shrinks, exponentially relative to its own size, the vectors orthogonal to one of its rows.

## Main statements

* `GarsideBaxter.Anosov.exists_mulVec_prod_le`: that bound.
-/

open Matrix Finset

namespace GarsideBaxter.Anosov

variable {ι : Type*} [Fintype ι]

/-- `M` is a positive matrix whose row sums differ by a factor at most `L` and whose normalised
rows are at `ℓ¹` distance at most `D` from each other. -/
def IsNearRankOne (M : Matrix ι ι ℝ) (L D : ℝ) : Prop :=
  (∀ i j, 0 < M i j) ∧ (∀ i i', ∑ j, M i j ≤ L * ∑ j, M i' j) ∧
    ∀ i i', ∑ j, |M i j / ∑ k, M i k - M i' j / ∑ k, M i' k| ≤ D

/-- A matrix with entries in `[a, b]`, `0 < a`, has row sums within a factor `b / a` and normalised
rows at distance at most `2`. -/
theorem isNearRankOne_of_le [Nonempty ι] {A : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 < a)
    (hA : ∀ i j, a ≤ A i j ∧ A i j ≤ b) : IsNearRankOne A (b / a) 2 := by
  have hpos : ∀ i j, 0 < A i j := fun i j => ha.trans_le (hA i j).1
  have hrow : ∀ i, 0 < ∑ j, A i j := fun i =>
    Finset.sum_pos (fun j _ => hpos i j) Finset.univ_nonempty
  refine ⟨hpos, fun i i' => ?_, fun i i' => ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [(hA i j).2, (hA i' j).1, hpos i j, hpos i' j]
  · refine (Finset.sum_le_sum fun j _ => abs_sub _ _).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp_rw [abs_of_pos (div_pos (hpos _ _) (hrow _)), ← Finset.sum_div,
      div_self (hrow _).ne']
    norm_num

/-- Two vectors that are combinations of points at mutual distance at most `D`, with weights of the
same total `c`, are at distance at most `c D`. -/
theorem sum_abs_sub_le {κ : Type*} [Fintype κ] {u v : ι → ℝ} {r : ι → κ → ℝ} {c D : ℝ}
    (hu : ∀ l, 0 ≤ u l) (hv : ∀ l, 0 ≤ v l) (huc : ∑ l, u l = c) (hvc : ∑ l, v l = c)
    (hc : 0 < c) (hr : ∀ l l', ∑ j, |r l j - r l' j| ≤ D) :
    ∑ j, |∑ l, u l * r l j - ∑ l, v l * r l j| ≤ c * D := by
  have key : ∀ j, c * (∑ l, u l * r l j - ∑ l, v l * r l j) =
      ∑ l, ∑ l', u l * v l' * (r l j - r l' j) := by
    intro j
    calc c * (∑ l, u l * r l j - ∑ l, v l * r l j)
        = (∑ l, u l * r l j) * (∑ l', v l') - (∑ l, u l) * ∑ l', v l' * r l' j := by
          rw [huc, hvc]; ring
      _ = _ := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l' _ => by ring
  refine le_of_mul_le_mul_left ?_ hc
  calc c * ∑ j, |∑ l, u l * r l j - ∑ l, v l * r l j|
      = ∑ j, |∑ l, ∑ l', u l * v l' * (r l j - r l' j)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← key, abs_mul, abs_of_pos hc]
    _ ≤ ∑ j, ∑ l, ∑ l', u l * v l' * |r l j - r l' j| :=
        Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun l' _ => by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hu l) (hv l'))]
    _ = ∑ l, ∑ l', u l * v l' * ∑ j, |r l j - r l' j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l' _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ l, ∑ l', u l * v l' * D :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ =>
          mul_le_mul_of_nonneg_left (hr l l') (mul_nonneg (hu l) (hv l'))
    _ = c * (c * D) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hvc]
        rw [← Finset.sum_mul, huc]
        ring

/-- The contraction factor of matrices with entries in `[a, b]`. -/
noncomputable def contraction (a b : ℝ) : ℝ :=
  1 - a ^ 2 / (2 * b ^ 2)

/-- The contraction factor lies strictly between `0` and `1`. -/
theorem contraction_mem_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    contraction a b ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb : 0 < b := ha.trans_le hab
  have h : a ^ 2 / (2 * b ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [mul_le_mul hab hab ha.le hb.le]
  have h' : 0 < a ^ 2 / (2 * b ^ 2) := by positivity
  exact ⟨by rw [contraction]; linarith, by rw [contraction]; linarith⟩

/-- One more factor with entries in `[a, b]` brings the normalised rows closer. -/
theorem IsNearRankOne.mul [Nonempty ι] {A M : Matrix ι ι ℝ} {a b D : ℝ} (ha : 0 < a)
    (hA : ∀ i j, a ≤ A i j ∧ A i j ≤ b) (hM : IsNearRankOne M (b / a) D) :
    IsNearRankOne (A * M) (b / a) (contraction a b * D) := by
  obtain ⟨hMpos, hML, hMD⟩ := hM
  set R := fun i => ∑ j, M i j with hR
  have hRpos : ∀ i, 0 < R i := fun i =>
    Finset.sum_pos (fun j _ => hMpos i j) Finset.univ_nonempty
  have hApos : ∀ i j, 0 < A i j := fun i j => ha.trans_le (hA i j).1
  have hb : 0 < b := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ha.trans_le ((hA i i).1.trans (hA i i).2)
  have hab : a ≤ b := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hA i i).1.trans (hA i i).2
  set T := fun i => ∑ l, A i l * R l with hT
  have hTpos : ∀ i, 0 < T i := fun i =>
    Finset.sum_pos (fun l _ => mul_pos (hApos i l) (hRpos l)) Finset.univ_nonempty
  have hrow : ∀ i, ∑ j, (A * M) i j = T i := by
    intro i
    simp only [mul_apply, hT, hR, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨fun i j => ?_, fun i i' => ?_, fun i i' => ?_⟩
  · rw [mul_apply]
    exact Finset.sum_pos (fun l _ => mul_pos (hApos i l) (hMpos l j)) Finset.univ_nonempty
  · rw [hrow, hrow, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hRpos l).le
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact mul_le_mul (hA i l).2 (hA i' l).1 ha.le hb.le
  · set δ := a ^ 2 / (2 * b ^ 2) / Fintype.card ι with hδ
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hw : ∀ i l, δ ≤ A i l * R l / T i := by
      intro i l
      have h1 : T i ≤ Fintype.card ι * (b * (b / a * R l)) := by
        rw [hT, ← nsmul_eq_mul, ← Finset.card_univ]
        exact Finset.sum_le_card_nsmul _ _ _ fun k _ =>
          mul_le_mul (hA i k).2 (hML k l) (hRpos k).le hb.le
      rw [hδ, le_div_iff₀ (hTpos i)]
      have h2 : a ^ 2 / (2 * b ^ 2) / Fintype.card ι * (Fintype.card ι * (b * (b / a * R l))) =
          a * R l / 2 := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ a ^ 2 / (2 * b ^ 2) / Fintype.card ι by positivity)
      rw [h2] at h3
      nlinarith [(hA i l).1, hRpos l]
    have hentry : ∀ i j, (A * M) i j / ∑ k, (A * M) i k =
        (∑ l, (A i l * R l / T i - δ) * (M l j / R l)) + δ * ∑ l, M l j / R l := by
      intro i j
      rw [hrow, mul_apply, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := (hRpos l).ne'
      field_simp
      ring
    have hsum : ∀ i, ∑ l, (A i l * R l / T i - δ) = contraction a b := by
      intro i
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      change T i / T i - ∑ _l : ι, δ = _
      rw [div_self (hTpos i).ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hδ,
        contraction, mul_div_cancel₀ _ hcard.ne']
    simp_rw [hentry, add_sub_add_right_eq_sub]
    exact sum_abs_sub_le (fun l => sub_nonneg.2 (hw i l)) (fun l => sub_nonneg.2 (hw i' l))
      (hsum i) (hsum i') (contraction_mem_Ioo ha hab).1 hMD

/-- A nonempty product of matrices with entries in `[a, b]` has nearly proportional rows. -/
theorem isNearRankOne_prod [DecidableEq ι] [Nonempty ι] {a b : ℝ} (ha : 0 < a) :
    ∀ (l : List (Matrix ι ι ℝ)) (A : Matrix ι ι ℝ),
      (∀ N ∈ A :: l, ∀ i j, a ≤ N i j ∧ N i j ≤ b) →
      IsNearRankOne (A :: l).prod (b / a) (2 * contraction a b ^ l.length)
  | [], A, h => by simpa using isNearRankOne_of_le ha (h A List.mem_cons_self)
  | B :: l, A, h => by
      have h' := isNearRankOne_prod ha l B fun N hN => h N (List.mem_cons_of_mem _ hN)
      rw [List.prod_cons, List.length_cons, pow_succ', mul_left_comm]
      exact h'.mul ha (h A List.mem_cons_self)

/-- **Contraction.**  A product of `n` positive matrices with entries in a fixed interval shrinks
the vectors orthogonal to some vector to `C θ ^ n` times its Frobenius norm, where `θ < 1`. -/
theorem exists_mulVec_prod_le [DecidableEq ι] [Nonempty ι] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧ ∀ l : List (Matrix ι ι ℝ),
      (∀ N ∈ l, ∀ i j, a ≤ N i j ∧ N i j ≤ b) → ∃ v : ι → ℝ, ∀ x, v ⬝ᵥ x = 0 →
        (l.prod *ᵥ x) ⬝ᵥ (l.prod *ᵥ x) ≤ C * θ ^ l.length * sumSq l.prod * (x ⬝ᵥ x) := by
  obtain ⟨h0, h1⟩ := contraction_mem_Ioo ha hab
  set c := contraction a b
  have hN : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  refine ⟨c ^ 2, Fintype.card ι * (2 / c) ^ 2, by positivity, by nlinarith, by positivity, ?_⟩
  rintro (_ | ⟨A, l⟩) hl
  · refine ⟨0, fun x _ => ?_⟩
    rw [List.prod_nil, one_mulVec, List.length_nil, pow_zero, mul_one]
    have h2 : (1 : ℝ) ≤ (2 / c) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ h0]; linarith)
    have h3 : (1 : ℝ) ≤ sumSq (1 : Matrix ι ι ℝ) := by
      simpa [sumSq, Matrix.one_apply] using hN
    exact le_mul_of_one_le_left (dotProduct_self_star_nonneg x)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN h2) h3)
  obtain ⟨hpos, -, hD⟩ := isNearRankOne_prod ha l A hl
  set M := (A :: l).prod
  set R := fun i => ∑ j, M i j
  set D := 2 * c ^ l.length with hDdef
  have hRpos : ∀ i, 0 < R i := fun i =>
    Finset.sum_pos (fun j _ => hpos i j) Finset.univ_nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun j => M i₀ j / R i₀, fun x hx => ?_⟩
  have hbound : ∀ i, (M *ᵥ x) i * (M *ᵥ x) i ≤
      Fintype.card ι * D ^ 2 * (∑ j, M i j ^ 2) * (x ⬝ᵥ x) := by
    intro i
    have e : (M *ᵥ x) i = R i * ∑ j, (M i j / R i - M i₀ j / R i₀) * x j := by
      have hx' : ∑ j, M i₀ j / R i₀ * x j = 0 := hx
      simp only [sub_mul, Finset.sum_sub_distrib, hx', sub_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, mul_div_cancel₀ _ (hRpos i).ne']
    have h1 : (∑ j, (M i j / R i - M i₀ j / R i₀) * x j) ^ 2 ≤ D ^ 2 * (x ⬝ᵥ x) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      simp only [dotProduct, ← sq]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ j, (M i j / R i - M i₀ j / R i₀) ^ 2
          = ∑ j, |M i j / R i - M i₀ j / R i₀| ^ 2 := by simp only [sq_abs]
        _ ≤ (∑ j, |M i j / R i - M i₀ j / R i₀|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
        _ ≤ D ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hD i i₀) 2
    have h2 : R i ^ 2 ≤ Fintype.card ι * ∑ j, M i j ^ 2 := by
      simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j => M i j)
    rw [e, ← sq, mul_pow]
    calc R i ^ 2 * (∑ j, (M i j / R i - M i₀ j / R i₀) * x j) ^ 2
        ≤ Fintype.card ι * (∑ j, M i j ^ 2) * (D ^ 2 * (x ⬝ᵥ x)) :=
          mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ∑ i, Fintype.card ι * D ^ 2 * (∑ j, M i j ^ 2) * (x ⬝ᵥ x) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, List.length_cons, hDdef, sumSq]
        field_simp
        ring

end GarsideBaxter.Anosov
