/-
The elements of a cocompact torsion-free Fuchsian group are hyperbolic.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Window

/-!
# A cocompact torsion-free Fuchsian group has only hyperbolic elements

Let `ρ₀ : Γ → PSL₂(ℝ)` be discrete, faithful and cocompact and let `Γ` be torsion free.  A lift of
`ρ₀ γ`, `γ ≠ 1`, is not elliptic, since its powers would stay bounded, and not parabolic, since a
conjugate of it by the compact set would come as near to `± 1` as wanted.  So its trace has absolute
value above `2`, and it is diagonal in some frame.

## Main statements

* `GarsideBaxter.HigherTeichmuller.two_lt_abs_trace`: every element is hyperbolic.
* `GarsideBaxter.HigherTeichmuller.IsAttracting`: the attracting point.
* `GarsideBaxter.HigherTeichmuller.exists_axis_frame`: the frame of its axis.
* `GarsideBaxter.HigherTeichmuller.eq_fixed_of_mulVec`: no other line is fixed.
-/

open Matrix FockGoncharov Projectivization Filter Topology Pointwise
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- Two lifts of one element of `PSL₂(ℝ)` differ at most by a sign. -/
theorem eq_or_eq_neg_of_coe_eq {M N : SL(2, ℝ)} (h : (M : PSL(2, ℝ)) = N) : N = M ∨ N = -M := by
  obtain ⟨r, hr, hz⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  have hN : N = M * (M⁻¹ * N) := (mul_inv_cancel_left M N).symm
  rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl
  · left
    rw [hN, show M⁻¹ * N = 1 from Subtype.ext (by simp [← hz]), mul_one]
  · right
    rw [hN, show M⁻¹ * N = -1 from Subtype.ext (by
      simp [← hz, Matrix.scalar_apply, ← Matrix.diagonal_neg]), mul_neg, mul_one]

/-- A lift of the identity is `± 1`. -/
theorem eq_one_of_lift_one {γ : Γ} (h₀ : IsDiscreteFaithful ρ₀) {M : SL(2, ℝ)}
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ) (h : M = 1 ∨ M = -1) : γ = 1 := by
  refine h₀.1 (hM.symm.trans ?_)
  rw [map_one, QuotientGroup.eq_one_iff]
  refine Matrix.SpecialLinearGroup.mem_center_iff.2 ?_
  rcases h with rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp [Matrix.scalar_apply, ← Matrix.diagonal_neg]⟩

/-- The area of a vector and its image is kept by the matrix. -/
theorem crossValue_self_mulVec (M : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    crossValue ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
        ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) =
      crossValue v ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  rw [crossValue_mulVec, M.2, one_mul]

/-- The powers of an elliptic matrix are bounded. -/
theorem exists_bound_pow_of_trace_sq_lt (M : SL(2, ℝ))
    (ht : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 < 4) :
    ∃ K : ℝ, ∀ (n : ℕ) (i j : Fin 2),
      |((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ K := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) with hA
  set Δ := 4 - A.trace ^ 2 with hΔ
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  rw [Matrix.trace_fin_two] at hΔ ht
  have hΔ0 : 0 < Δ := by linarith
  set Q : (Fin 2 → ℝ) → ℝ := fun v => crossValue v (A *ᵥ v)
  have hQ : ∀ (v : Fin 2 → ℝ) (n : ℕ),
      Q (((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = Q v := by
    intro v n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [← ih, pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      exact crossValue_self_mulVec M _
  have key : ∀ w : Fin 2 → ℝ,
      Δ * w 1 ^ 2 ≤ 4 * A 1 0 * Q w ∧ Δ * w 0 ^ 2 ≤ -4 * A 0 1 * Q w := by
    intro w
    have e : Q w = A 1 0 * w 0 ^ 2 + (A 1 1 - A 0 0) * (w 0 * w 1) - A 0 1 * w 1 ^ 2 := by
      simp [Q, crossValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [e, hΔ]
    constructor
    · nlinarith [sq_nonneg (2 * A 1 0 * w 0 + (A 1 1 - A 0 0) * w 1)]
    · nlinarith [sq_nonneg (2 * A 0 1 * w 1 - (A 1 1 - A 0 0) * w 0)]
  refine ⟨∑ j : Fin 2, Real.sqrt
    ((|4 * A 1 0| + |-4 * A 0 1|) * |Q (Pi.single j 1)| / Δ), fun n i j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ j))
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hΔ0, add_mul]
  have h := key (((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single j 1)
  rw [hQ] at h
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
  have h1 : 4 * A 1 0 * Q (Pi.single j 1) ≤ |4 * A 1 0| * |Q (Pi.single j 1)| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  have h2 : -4 * A 0 1 * Q (Pi.single j 1) ≤ |-4 * A 0 1| * |Q (Pi.single j 1)| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  have h3 := mul_nonneg (abs_nonneg (4 * A 1 0)) (abs_nonneg (Q (Pi.single j 1)))
  have h4 := mul_nonneg (abs_nonneg (-4 * A 0 1)) (abs_nonneg (Q (Pi.single j 1)))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [h.1, h.2]

/-- An elliptic lift belongs to an element of finite order. -/
theorem isOfFinOrder_of_trace_sq_lt (h₀ : IsDiscreteFaithful ρ₀) {γ : Γ} {M : SL(2, ℝ)}
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ) (ht : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 < 4) :
    IsOfFinOrder γ := by
  obtain ⟨K, hK⟩ := exists_bound_pow_of_trace_sq_lt M ht
  refine finite_powers.1 ((finite_setOf_exists_lift h₀ (isCompact_setOf_abs_le K)).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨M ^ n, hK n, by rw [map_pow, ← hM]; rfl⟩

/-- A matrix with a trace of absolute value at least `2` is upper triangular in some frame. -/
theorem exists_frame_upperTriangular (M : SL(2, ℝ))
    (ht : 4 ≤ (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) :
    ∃ (P : SL(2, ℝ)) (l b : ℝ), l ≠ 0 ∧
      ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, b; 0, 1 / l] := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) with hA
  have hs : Real.sqrt (A.trace ^ 2 - 4) ^ 2 = A.trace ^ 2 - 4 := Real.sq_sqrt (by linarith)
  set l := (A.trace + Real.sqrt (A.trace ^ 2 - 4)) / 2 with hl
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  have hroot : (A - l • 1).det = 0 := by
    rw [Matrix.trace_fin_two] at hs hl
    simp [Matrix.det_fin_two, hl]
    linear_combination hd + hs / 4
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases not_and_or.1 (fun h : v 0 = 0 ∧ v 1 = 0 => hv (funext (Fin.forall_fin_two.2 h)))
      with h | h
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (v 1)]
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (v 0)]
  let P : SL(2, ℝ) := ⟨!![v 0, -v 1 / (v 0 ^ 2 + v 1 ^ 2); v 1, v 0 / (v 0 ^ 2 + v 1 ^ 2)], by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring⟩
  set D : Matrix (Fin 2) (Fin 2) ℝ := ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    with hD
  have he : D *ᵥ ![1, 0] = l • ![1, 0] := by
    have hP : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = v := by
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hP,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ← hA, hMv, Matrix.mulVec_smul,
      ← hP, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]
    simp
  have h00 : D 0 0 = l := by simpa [Matrix.mulVec, dotProduct] using congrFun he 0
  have h10 : D 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun he 1
  have h11 : l * D 1 1 = 1 := by
    have h : D.det = 1 := (P⁻¹ * M * P).2
    rw [Matrix.det_fin_two, h00, h10] at h
    linarith
  have hl0 : l ≠ 0 := left_ne_zero_of_mul (h11 ▸ one_ne_zero)
  refine ⟨P, l, D 0 1, hl0, ?_⟩
  rw [← hD]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10]
  field_simp
  linarith

/-- A cocompact group has no parabolic element. -/
theorem eq_one_of_trace_sq_eq_four (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {γ : Γ} {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ γ)
    (ht : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4) : γ = 1 := by
  obtain ⟨P, l, b, hl, hD⟩ := exists_frame_upperTriangular M ht.ge
  have htr : l + 1 / l = (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have h := congrArg Matrix.trace hD
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, show P * (P⁻¹ * M) = M from mul_inv_cancel_left P M,
      Matrix.trace_fin_two_of] at h
    exact h.symm
  have hl2 : l ^ 2 = 1 := by
    rw [← htr] at ht
    field_simp at ht
    nlinarith [sq_nonneg (l ^ 2 - 1)]
  have hl' : l = 1 ∨ l = -1 := sq_eq_one_iff.1 hl2
  have h1l : 1 / l = l := by rcases hl' with rfl | rfl <;> norm_num
  rw [h1l] at hD
  -- the frames along the horocycle and their conjugates
  let e : ℕ → SL(2, ℝ) := fun n => P * stretch ^ n
  choose g L hL hLC using fun n => hcov (e n)
  let X : ℕ → SL(2, ℝ) := fun n => (L n)⁻¹ * M * L n
  have hX : ∀ n, (X n : PSL(2, ℝ)) = ρ₀ ((g n)⁻¹ * γ * g n) := fun n => by
    rw [map_mul, map_mul, map_inv, ← hL, ← hM]
    rfl
  let c : ℕ → SL(2, ℝ) := fun n => (L n)⁻¹ * e n
  have hXc : ∀ n, X n = c n * ((e n)⁻¹ * M * e n) * (c n)⁻¹ := fun n => by
    simp [X, c, mul_assoc]
  have hmid : ∀ n, (((e n)⁻¹ * M * e n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![l, b / 16 ^ n; 0, l] := fun n => by
    rw [show (e n)⁻¹ * M * e n = (stretch ^ n)⁻¹ * (P⁻¹ * M * P) * stretch ^ n by
      simp [e, mul_assoc], Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      hD, Matrix.SpecialLinearGroup.coe_inv, coe_stretch_pow, Matrix.adjugate_fin_two_of]
    have h4 : ((4 : ℝ) ^ n) ≠ 0 := by positivity
    have h16 : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
    rw [h16, one_div, inv_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  -- the conjugates lie in a compact set, so one value, near a scalar, is taken infinitely often
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, ∀ i j, |(X n : Matrix (Fin 2) (Fin 2) ℝ) i j -
      (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ K * (1 / 16) ^ n := by
    obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
      (f := fun c : SL(2, ℝ) => fun i j : Fin 2 => (c : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (continuous_pi fun i => continuous_pi fun j =>
        (continuous_subtype_val.matrix_elem i j)).continuousOn
    refine ⟨|b| * (R * R), fun n i j => ?_⟩
    have hcn : ∀ i j, |(c n : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ R := fun i j => by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm ((c n : Matrix (Fin 2) (Fin 2) ℝ) i) j).trans
        (norm_le_pi_norm (c n : Matrix (Fin 2) (Fin 2) ℝ) i)).trans (hR _ (hLC n))
    have hdet : (c n : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (c n : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (c n : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (c n : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (c n).2
    have hval : (X n : Matrix (Fin 2) (Fin 2) ℝ) i j - (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j =
        b / 16 ^ n * ((c n : Matrix (Fin 2) (Fin 2) ℝ) i 0 *
          ![-(c n : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (c n : Matrix (Fin 2) (Fin 2) ℝ) 0 0] j) := by
      rw [hXc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hmid,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination l * hdet
    rw [hval, abs_mul, abs_div, abs_mul, abs_pow, show |(16 : ℝ)| = 16 by norm_num, one_div,
      inv_pow,
      div_eq_mul_inv, mul_right_comm |b|]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hcn i 0) ?_
      (abs_nonneg _) ((abs_nonneg _).trans (hcn 0 0))) (abs_nonneg b)) (by positivity)
    fin_cases j <;> simp [hcn]
  have hbd : ∀ n i j, |(X n : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 + |K| := fun n i j => by
    have h := hK n i j
    have hp : K * (1 / 16) ^ n ≤ |K| := (mul_le_mul_of_nonneg_right (le_abs_self K)
      (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg K)
        (pow_le_one₀ (by norm_num) (by norm_num)))
    have h1 : |(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 1 := by
      rcases hl' with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp
    linarith [abs_sub_abs_le_abs_sub ((X n : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)]
  have hfin := finite_setOf_exists_lift h₀ (isCompact_setOf_abs_le (1 + |K|))
  have hmaps : Set.MapsTo (fun n => (g n)⁻¹ * γ * g n) Set.univ
      {δ : Γ | ∃ N ∈ {g : SL(2, ℝ) | ∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 + |K|},
        (N : PSL(2, ℝ)) = ρ₀ δ} := fun n _ => ⟨X n, hbd n, hX n⟩
  obtain ⟨δ, -, hδ⟩ : ∃ δ ∈ hfin.toFinset, {n | (g n)⁻¹ * γ * g n = δ}.Infinite := by
    by_contra! h
    refine Set.infinite_univ ((hfin.toFinset.finite_toSet.biUnion fun δ hd =>
      h δ hd).subset fun n _ => Set.mem_biUnion (t := fun δ => {n | (g n)⁻¹ * γ * g n = δ})
        (hfin.mem_toFinset.2 (hmaps (Set.mem_univ n))) rfl)
  obtain ⟨n₀, hn₀⟩ := hδ.nonempty
  have hsign : ∀ n ∈ {n | (g n)⁻¹ * γ * g n = δ}, X n = X n₀ ∨ X n = -X n₀ := fun n hn =>
    eq_or_eq_neg_of_coe_eq (by rw [hX, hX, show _ = δ from hn, show _ = δ from hn₀])
  have hzero : ∀ i j, |(X n₀ : Matrix (Fin 2) (Fin 2) ℝ) i j| =
      |(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| := fun i j => by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (abs_pos.2 (sub_ne_zero.2 hne))
      (by positivity : (0 : ℝ) < |K| + 1)) (show (1 : ℝ) / 16 < 1 by norm_num)
    obtain ⟨n, hn, hNn⟩ := hδ.exists_gt N
    have hp : ((1 : ℝ) / 16) ^ n ≤ (1 / 16) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hNn.le
    rw [lt_div_iff₀ (by positivity)] at hN
    have habs : |(X n : Matrix (Fin 2) (Fin 2) ℝ) i j| =
        |(X n₀ : Matrix (Fin 2) (Fin 2) ℝ) i j| := by
      rcases hsign n hn with h | h <;> simp [h]
    have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (hK n i j)
    rw [habs] at h
    nlinarith [le_abs_self K, mul_le_mul_of_nonneg_left hp (add_nonneg (abs_nonneg K) zero_le_one),
      pow_pos (show (0 : ℝ) < 1 / 16 by norm_num) n]
  have hone : X n₀ = 1 ∨ X n₀ = -1 := by
    have h01 : (X n₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simpa using hzero 0 1
    have h10 : (X n₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simpa using hzero 1 0
    have h00 : |(X n₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 1 := by
      rcases hl' with rfl | rfl <;> simpa using hzero 0 0
    have hd := (X n₀).2
    rw [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] at hd
    rcases eq_or_eq_neg_of_abs_eq h00 with h | h <;> rw [h] at hd
    · refine .inl (Subtype.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h01, h10]
      linarith
    · refine .inr (Subtype.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h01, h10]
      linarith
  calc γ = g n₀ * ((g n₀)⁻¹ * γ * g n₀) * (g n₀)⁻¹ := by group
    _ = 1 := by rw [eq_one_of_lift_one h₀ (hX n₀) hone]; group

/-- **Every element of a cocompact torsion-free group is hyperbolic.** -/
theorem two_lt_abs_trace (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) {γ : Γ} (hγ : γ ≠ 1) {M : SL(2, ℝ)}
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ) : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rcases lt_trichotomy ((M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) 4 with h | h | h
  · exact absurd (htf γ (isOfFinOrder_of_trace_sq_lt h₀ hM h)) hγ
  · exact absurd (eq_one_of_trace_sq_eq_four h₀ hC hcov hM h) hγ
  · nlinarith [sq_abs (M : Matrix (Fin 2) (Fin 2) ℝ).trace,
      abs_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ).trace]

/-- A matrix with a trace of absolute value above `2` is diagonal in some frame, the attracting
line first. -/
theorem exists_frame_diagonal (M : SL(2, ℝ))
    (ht : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (P : SL(2, ℝ)) (l : ℝ), 1 < |l| ∧
      ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l] := by
  obtain ⟨P, l, b, hl, hD⟩ := exists_frame_upperTriangular M
    (by nlinarith [sq_abs (M : Matrix (Fin 2) (Fin 2) ℝ).trace])
  have htr : l + 1 / l = (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have h := congrArg Matrix.trace hD
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, show P * (P⁻¹ * M) = M from mul_inv_cancel_left P M,
      Matrix.trace_fin_two_of] at h
    exact h.symm
  have hne : l - 1 / l ≠ 0 := by
    intro h
    rw [← htr, show l + 1 / l = 2 * l by linarith, abs_mul, abs_two] at ht
    have hl2 : l * l = 1 := by field_simp at h; linarith
    rcases mul_self_eq_one_iff.1 hl2 with rfl | rfl <;> norm_num at ht
  let U : SL(2, ℝ) := ⟨!![1, -b / (l - 1 / l); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hU : (((P * U)⁻¹ * M * (P * U) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![l, 0; 0, 1 / l] := by
    rw [show (P * U)⁻¹ * M * (P * U) = U⁻¹ * (P⁻¹ * M * P) * U by simp [mul_assoc],
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hD,
      Matrix.SpecialLinearGroup.coe_inv]
    simp only [U, Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h := div_mul_cancel₀ (-b) hne
    simp only [one_div] at h
    linear_combination h
  rcases lt_or_ge 1 |l| with h | h
  · exact ⟨P * U, l, h, hU⟩
  · let W : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
    refine ⟨P * U * W, 1 / l, ?_, ?_⟩
    · rw [abs_div, abs_one, one_lt_div (abs_pos.2 hl)]
      refine lt_of_le_of_ne h fun h1 => hne ?_
      rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;> norm_num
    · rw [show (P * U * W)⁻¹ * M * (P * U * W) = W⁻¹ * ((P * U)⁻¹ * M * (P * U)) * W by
        simp [mul_assoc], Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hU,
        Matrix.SpecialLinearGroup.coe_inv]
      simp only [W, Matrix.adjugate_fin_two_of]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The point of infinite slope of the projective line. -/
noncomputable def slopeInfty : ℙ ℝ (Fin 2 → ℝ) :=
  mk ℝ ![1, 0] fun h => one_ne_zero (α := ℝ) (congrFun h 0)

/-- The point of slope `t` of the projective line. -/
noncomputable def slopePoint (t : ℝ) : ℙ ℝ (Fin 2 → ℝ) :=
  mk ℝ ![t, 1] fun h => one_ne_zero (α := ℝ) (congrFun h 1)

/-- The point at infinity of a frame. -/
noncomputable def frameInfty (P : SL(2, ℝ)) : ℙ ℝ (Fin 2 → ℝ) :=
  P • slopeInfty

/-- The point zero of a frame. -/
noncomputable def frameZero (P : SL(2, ℝ)) : ℙ ℝ (Fin 2 → ℝ) :=
  P • slopePoint 0

/-- The two points of a frame differ. -/
theorem frameInfty_ne_frameZero (P : SL(2, ℝ)) : frameInfty P ≠ frameZero P := by
  rw [frameInfty, frameZero, slopeInfty, slopePoint, Ne, smul_left_cancel_iff, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  simpa using congrFun ha 0

/-- Only the two lines of its frame are fixed by a diagonal matrix, and only the first with a
factor above `1`. -/
theorem eq_fixed_of_mulVec {P M : SL(2, ℝ)} {l : ℝ} (hl : 1 < |l|)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l])
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {μ : ℝ} (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = μ • v) :
    (mk ℝ v hv = frameInfty P ∧ μ = l) ∨ (mk ℝ v hv = frameZero P ∧ μ = 1 / l) := by
  have hmk : mk ℝ v hv = P • (P⁻¹ • mk ℝ v hv) := (smul_inv_smul P _).symm
  set w := ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v with hw
  have hw0 : w ≠ 0 := mulVec_ne_zero P⁻¹ hv
  have hDw : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = μ • w := by
    rw [hw, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  rw [hD] at hDw
  have e0 : l * w 0 = μ * w 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hDw 0
  have e1 : 1 / l * w 1 = μ * w 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hDw 1
  have hl0 : l ≠ 0 := fun h0 => by norm_num [h0] at hl
  rw [hmk, smul_mk_eq P⁻¹ v hv]
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := fun h1 => hw0 (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    refine .inr ⟨congrArg (P • ·) ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨w 1, ?_⟩),
      (mul_right_cancel₀ h1 e1).symm⟩
    ext i; fin_cases i <;> simp [w, h0] at *
  · refine .inl ⟨congrArg (P • ·) ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨w 0, ?_⟩),
      (mul_right_cancel₀ h0 e0).symm⟩
    have hμ : μ = l := (mul_right_cancel₀ h0 e0).symm
    have h1 : w 1 = 0 := by
      by_contra h1
      have h := mul_right_cancel₀ h1 e1
      rw [hμ, div_eq_iff hl0] at h
      nlinarith [abs_mul_abs_self l]
    ext i
    fin_cases i <;> simp [w] at *
    simp [h1]

/-- The point `x` is attracting for `ρ₀ γ`: the line of a lift for an eigenvalue of absolute value
above `1`. -/
def IsAttracting (ρ₀ : Γ →* PSL(2, ℝ)) (γ : Γ) (x : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  ∃ (M : SL(2, ℝ)) (lam : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0), (M : PSL(2, ℝ)) = ρ₀ γ ∧ 1 < |lam| ∧
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧ mk ℝ v hv = x

/-- The endpoints are the attracting points of the elements other than `1`. -/
theorem mem_geodesicEndpoints_iff {x : ℙ ℝ (Fin 2 → ℝ)} :
    x ∈ geodesicEndpoints ρ₀ ↔ ∃ γ, γ ≠ 1 ∧ IsAttracting ρ₀ γ x :=
  Iff.rfl

/-- The frame carries the eigenvectors of the diagonal form to those of the matrix. -/
theorem mulVec_frame {P M : SL(2, ℝ)} {l : ℝ}
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l])
    (u : Fin 2 → ℝ) : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![l * u 0, 1 / l * u 1] := by
  rw [Matrix.mulVec_mulVec, show (M : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * !![l, 0; 0, 1 / l] by
    rw [← hD, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    simp [mul_assoc], ← Matrix.mulVec_mulVec]
  congr 1
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The point at infinity of the frame of a lift is attracting. -/
theorem isAttracting_frameInfty {γ : Γ} {P M : SL(2, ℝ)} {l : ℝ} (hl : 1 < |l|)
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l]) :
    IsAttracting ρ₀ γ (frameInfty P) := by
  refine ⟨M, l, _, mulVec_ne_zero P fun h => one_ne_zero (congrFun h 0), hM, hl, ?_,
    (smul_mk_eq P _ _).symm⟩
  rw [mulVec_frame hD, ← Matrix.mulVec_smul]
  simp

/-- The point zero of the frame of a lift is attracting for the inverse. -/
theorem isAttracting_frameZero {γ : Γ} {P M : SL(2, ℝ)} {l : ℝ} (hl : 1 < |l|)
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l]) :
    IsAttracting ρ₀ γ⁻¹ (frameZero P) := by
  have hl0 : l ≠ 0 := fun h0 => by norm_num [h0] at hl
  refine ⟨M⁻¹, l, _, mulVec_ne_zero P fun h => one_ne_zero (congrFun h 1),
    by rw [map_inv, ← hM]; rfl, hl, ?_, (smul_mk_eq P _ _).symm⟩
  have h := mulVec_frame hD ![0, l]
  have e : ![l * ![0, l] 0, 1 / l * ![0, l] 1] = ![0, 1] := by simp [hl0]
  rw [e] at h
  conv_lhs => rw [← h, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [← Matrix.mulVec_smul]
  congr 1
  ext i; fin_cases i <;> simp

/-- **The axis of an element**: a frame in which a lift is diagonal, infinity attracting for the
element and zero for its inverse. -/
theorem exists_axis_frame (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (P M : SL(2, ℝ)) (l : ℝ), 1 < |l| ∧ (M : PSL(2, ℝ)) = ρ₀ γ ∧
      ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l] ∧
      IsAttracting ρ₀ γ (frameInfty P) ∧ IsAttracting ρ₀ γ⁻¹ (frameZero P) := by
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  obtain ⟨P, l, hl, hD⟩ := exists_frame_diagonal M (two_lt_abs_trace h₀ hC hcov htf hγ hM)
  exact ⟨P, M, l, hl, hM, hD, isAttracting_frameInfty hl hM hD, isAttracting_frameZero hl hM hD⟩

end GarsideBaxter.HigherTeichmuller
