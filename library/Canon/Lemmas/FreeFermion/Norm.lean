import Canon.Lemmas.FreeFermion.Symm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Compact

/-!
# Euclidean norms of vectors and the estimates behind the spectral localizer

The Euclidean norm of a complex vector, the Schur test, a uniform lower bound for invertible
matrices depending on a parameter in a compact space, Parseval's identity for Laurent polynomials
sampled at roots of unity, and the criterion for a two-by-two block operator built from two
almost commuting Hermitian matrices to be invertible.
-/

namespace FreeFermion

open Matrix Finset

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The Euclidean norm of a vector. -/
noncomputable def nrm (v : n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖

/-- The norm is nonnegative. -/
lemma nrm_nonneg (v : n → ℂ) : 0 ≤ nrm v := norm_nonneg _

/-- The square of the norm. -/
lemma nrm_sq (v : n → ℂ) : nrm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : n => ℂ) (WithLp.toLp 2 v)

/-- Only the zero vector has norm zero. -/
lemma nrm_eq_zero {v : n → ℂ} : nrm v = 0 ↔ v = 0 := by
  rw [nrm, norm_eq_zero, WithLp.toLp_eq_zero]

/-- The zero vector. -/
@[simp] lemma nrm_zero : nrm (0 : n → ℂ) = 0 := nrm_eq_zero.2 rfl

/-- The triangle inequality. -/
lemma nrm_add_le (v w : n → ℂ) : nrm (v + w) ≤ nrm v + nrm w := norm_add_le _ _

/-- The triangle inequality for a difference. -/
lemma nrm_le_add_nrm_sub (v w : n → ℂ) : nrm v ≤ nrm w + nrm (v - w) := by
  simpa [add_comm] using nrm_add_le w (v - w)

/-- Homogeneity. -/
lemma nrm_smul (r : ℂ) (v : n → ℂ) : nrm (r • v) = ‖r‖ * nrm v := norm_smul r _

/-- Negation keeps the norm. -/
lemma nrm_neg (v : n → ℂ) : nrm (-v) = nrm v := norm_neg _

/-- A vector dominated entrywise is dominated in norm. -/
lemma nrm_mono {v w : n → ℂ} (h : ∀ i, ‖v i‖ ≤ ‖w i‖) : nrm v ≤ nrm w := by
  refine (sq_le_sq₀ (nrm_nonneg v) (nrm_nonneg w)).1 ?_
  rw [nrm_sq, nrm_sq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The Cauchy–Schwarz inequality. -/
lemma norm_dotProduct_le (u w : n → ℂ) : ‖star u ⬝ᵥ w‖ ≤ nrm u * nrm w := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at this

/-- The Schur test. -/
lemma nrm_mulVec_le (A : Matrix m n ℂ) {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ i, ∑ k, ‖A i k‖ ≤ r)
    (hcol : ∀ k, ∑ i, ‖A i k‖ ≤ r) (v : n → ℂ) : nrm (A *ᵥ v) ≤ r * nrm v := by
  refine (sq_le_sq₀ (nrm_nonneg _) (mul_nonneg hr (nrm_nonneg v))).1 ?_
  rw [nrm_sq, mul_pow, nrm_sq]
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ∑ i, r * ∑ k, ‖A i k‖ * ‖v k‖ ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i)
          (sum_nonneg fun k _ => by positivity))
        refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_mul_le _ _))) 2) ?_
        exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun k _ => norm_nonneg _)
          (fun k _ => by positivity) fun k _ => le_of_eq (by ring)
    _ = r * ∑ k, (∑ i, ‖A i k‖) * ‖v k‖ ^ 2 := by
        rw [← mul_sum, sum_comm]; simp [sum_mul]
    _ ≤ r * ∑ k, r * ‖v k‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hr
        exact mul_le_mul_of_nonneg_right (hcol k) (by positivity)
    _ = r ^ 2 * ∑ k, ‖v k‖ ^ 2 := by rw [← mul_sum]; ring

/-- A matrix with entries at most `η` changes the norm by at most `η` times the dimension. -/
lemma nrm_mulVec_le_of_entry (A : Matrix n n ℂ) {η : ℝ} (hη : 0 ≤ η) (h : ∀ i k, ‖A i k‖ ≤ η)
    (v : n → ℂ) : nrm (A *ᵥ v) ≤ Fintype.card n * η * nrm v :=
  nrm_mulVec_le A (by positivity)
    (fun i => (sum_le_sum fun k _ => h i k).trans_eq (by simp))
    (fun k => (sum_le_sum fun i _ => h i k).trans_eq (by simp)) v

/-- A continuous family of invertible matrices on a compact space is uniformly bounded below. -/
lemma exists_lower_bound [DecidableEq n] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {F : Z → Matrix n n ℂ} (hF : Continuous F) (hu : ∀ z, IsUnit (F z)) :
    ∃ c > 0, ∀ z v, c * nrm v ≤ nrm (F z *ᵥ v) := by
  have hd : Continuous fun z => (F z).det := hF.matrix_det
  have hinv : Continuous fun z => (F z)⁻¹ := by
    refine (Continuous.smul (hd.inv₀ fun z => ((isUnit_iff_isUnit_det _).1 (hu z)).ne_zero)
      hF.matrix_adjugate).congr fun z => ?_
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  have hs : Continuous fun z => ∑ i, ∑ k, ‖(F z)⁻¹ i k‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (hinv.matrix_elem i k).norm
  obtain ⟨B, hB⟩ := (isCompact_range hs).bddAbove
  set r : ℝ := max B 0 + 1
  have hr : 0 < r := by positivity
  have hle : ∀ z, ∑ i, ∑ k, ‖(F z)⁻¹ i k‖ ≤ r := fun z =>
    (hB ⟨z, rfl⟩).trans (by simp [r]; linarith [le_max_left B 0])
  refine ⟨r⁻¹, inv_pos.2 hr, fun z v => ?_⟩
  rw [inv_mul_le_iff₀ hr]
  have h1 : (F z)⁻¹ *ᵥ (F z *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu z)), one_mulVec]
  calc nrm v = nrm ((F z)⁻¹ *ᵥ (F z *ᵥ v)) := by rw [h1]
    _ ≤ r * nrm (F z *ᵥ v) := nrm_mulVec_le _ hr.le
        (fun i => (single_le_sum (f := fun i => ∑ k, ‖(F z)⁻¹ i k‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)).trans (hle z))
        (fun k => (sum_le_sum fun i _ => single_le_sum (f := fun k => ‖(F z)⁻¹ i k‖)
          (fun _ _ => norm_nonneg _) (mem_univ k)).trans (hle z)) _

/-- The powers of the roots of unity of order `L` add up to zero, except for exponents divisible
by `L`. -/
lemma sum_toCircle_zpow (L : ℕ) [NeZero L] (d : ℤ) :
    ∑ j : ZMod L, ((ZMod.toCircle j : ℂ)) ^ d = if (d : ZMod L) = 0 then (L : ℂ) else 0 := by
  have h : ∀ j : ZMod L, ((ZMod.toCircle j : ℂ)) ^ d = ZMod.stdAddChar (j * (d : ZMod L)) :=
    fun j => by
      rw [mul_comm, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]; rfl
  simp only [h]
  rw [AddChar.sum_mulShift (d : ZMod L) (ZMod.isPrimitive_stdAddChar L)]
  split <;> simp

/-- An integer smaller than `L` in absolute value is divisible by `L` only if it is zero. -/
lemma intCast_zmod_eq_zero_iff {L : ℕ} {d : ℤ} (h : |d| < L) : ((d : ZMod L) = 0) ↔ d = 0 :=
  ⟨fun h0 => Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d L).1 h0) h,
    fun h0 => by simp [h0]⟩

/-- Parseval's identity for a Laurent polynomial with exponents in `[-K, K]`, sampled at the roots
of unity of order `2 K + 1`. -/
lemma parseval (K : ℕ) (g : ℤ → ℂ) :
    ∑ j : ZMod (2 * K + 1), ‖∑ i ∈ Icc (-(K : ℤ)) K, (ZMod.toCircle j : ℂ) ^ i * g i‖ ^ 2 =
      (2 * K + 1 : ℕ) * ∑ i ∈ Icc (-(K : ℤ)) K, ‖g i‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  push_cast
  have hsq : ∀ z : ℂ, (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := fun z => Complex.conj_mul' z
  have hc : ∀ (z : Circle) (i : ℤ) (a : ℂ),
      (starRingEnd ℂ) ((z : ℂ) ^ i * a) = (z : ℂ) ^ (-i) * (starRingEnd ℂ) a := fun z i a => by
    rw [map_mul, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow']
  simp only [← hsq, map_sum, hc]
  rw [mul_sum]
  simp only [Finset.sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have key : ∀ k ∈ Icc (-(K : ℤ)) K,
      ∑ j : ZMod (2 * K + 1), (ZMod.toCircle j : ℂ) ^ (-i) * (starRingEnd ℂ) (g i) *
        ((ZMod.toCircle j : ℂ) ^ k * g k) =
      (if k = i then ((2 * K + 1 : ℕ) : ℂ) else 0) * ((starRingEnd ℂ) (g i) * g k) := fun k hk => by
    have hd : |k - i| < ((2 * K + 1 : ℕ) : ℤ) := by
      rw [mem_Icc] at hi hk; push_cast; rw [abs_lt]; omega
    rw [← if_congr (intCast_zmod_eq_zero_iff hd |>.trans sub_eq_zero) rfl rfl,
      ← sum_toCircle_zpow, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero _)]; ring
  rw [sum_congr rfl key]
  simp [ite_mul, sum_ite_eq', hi]

/-- A two-by-two block operator `[[A, D], [D, -A]]` is invertible if `A` and `D` are Hermitian,
together bound the norm, and almost commute. -/
lemma isUnit_fromBlocks {k : Type*} [Fintype k] [DecidableEq k] {A D : Matrix k k ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {a b ε : ℝ} (hε : 0 ≤ ε)
    (hlow : ∀ v, nrm v ≤ a * nrm (A *ᵥ v) + b * nrm (D *ᵥ v))
    (hcomm : ∀ v, nrm ((D * A - A * D) *ᵥ v) ≤ ε * nrm v)
    (hsmall : 2 * (a ^ 2 + b ^ 2) * ε < 1) : IsUnit (fromBlocks A D D (-A)) := by
  refine isUnit_of_injective fun v hv => ?_
  obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, v = Sum.elim v₁ v₂ :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  rw [fromBlocks_mulVec] at hv
  have e₁ : A *ᵥ v₁ = -(D *ᵥ v₂) := by
    have := congrArg (· ∘ Sum.inl) hv
    simp at this
    exact eq_neg_of_add_eq_zero_left (funext fun i => congrFun this i)
  have e₂ : D *ᵥ v₁ = A *ᵥ v₂ := by
    have := congrArg (· ∘ Sum.inr) hv
    simp at this
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg, ← neg_mulVec]; exact funext fun i => congrFun this i)
  have sq : ∀ w : k → ℂ, star w ⬝ᵥ w = ((nrm w ^ 2 : ℝ) : ℂ) := fun w => by
    rw [nrm_sq]; push_cast
    exact sum_congr rfl fun i _ => by simpa [mul_comm] using Complex.conj_mul' (w i)
  have hherm : ∀ {M : Matrix k k ℂ}, M.IsHermitian → ∀ x y : k → ℂ,
      star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := fun hM x y => by
    rw [star_mulVec, hM.eq, dotProduct_mulVec]
  have s1 : ((nrm (A *ᵥ v₁) ^ 2 + nrm (D *ᵥ v₁) ^ 2 : ℝ) : ℂ) =
      star v₁ ⬝ᵥ ((D * A - A * D) *ᵥ v₂) := by
    push_cast
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← sq, ← sq]
    conv_lhs => arg 1; arg 2; rw [e₁]
    conv_lhs => arg 2; arg 2; rw [e₂]
    rw [dotProduct_neg, hherm hA, hherm hD, mulVec_mulVec, mulVec_mulVec, sub_mulVec,
      dotProduct_sub]
    ring
  have s2 : nrm (A *ᵥ v₂) = nrm (D *ᵥ v₁) ∧ nrm (D *ᵥ v₂) = nrm (A *ᵥ v₁) :=
    ⟨by rw [e₂], by rw [e₁, nrm_neg]⟩
  have bound : nrm (A *ᵥ v₁) ^ 2 + nrm (D *ᵥ v₁) ^ 2 ≤ nrm v₁ * (ε * nrm v₂) := by
    have := congrArg norm s1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    rw [this]
    exact (norm_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left (hcomm _) (nrm_nonneg _))
  have l1 := hlow v₁
  have l2 := hlow v₂
  rw [s2.1, s2.2] at l2
  have n1 := nrm_nonneg v₁
  have n2 := nrm_nonneg v₂
  set p := nrm (A *ᵥ v₁)
  set q := nrm (D *ᵥ v₁)
  have t1 : nrm v₁ ^ 2 ≤ (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) :=
    (pow_le_pow_left₀ n1 l1 2).trans (by nlinarith [sq_nonneg (a * q - b * p)])
  have t2 : nrm v₂ ^ 2 ≤ (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) :=
    (pow_le_pow_left₀ n2 l2 2).trans (by nlinarith [sq_nonneg (a * p - b * q)])
  have hz : nrm v₁ ^ 2 + nrm v₂ ^ 2 ≤ (a ^ 2 + b ^ 2) * ε * (nrm v₁ ^ 2 + nrm v₂ ^ 2) := by
    have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left bound hab, two_mul_le_add_sq (nrm v₁) (nrm v₂),
      mul_nonneg (mul_nonneg hab hε) (sq_nonneg (nrm v₁ - nrm v₂))]
  have h0 : nrm v₁ ^ 2 + nrm v₂ ^ 2 = 0 := by
    nlinarith [sq_nonneg (nrm v₁), sq_nonneg (nrm v₂)]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    nrm_eq_zero, nrm_eq_zero] at h0
  rw [h0.1, h0.2]; funext i; cases i <;> rfl

end FreeFermion
