import Canon.Lemmas.FurtherNotions.FockNet.Quantisation
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The parity of Fock spaces

The reflection `f ↦ -f` of a real Hilbert space acts on its Fock space by the parity, a selfadjoint
involution.  The operators on the Fock space of a line are those on the square-summable sequences,
and the exchange of each even number with its successor gives an involution that anticommutes with
the parity.  So every unit vector gives such an involution.

## Main definitions

* `FurtherNotions.FockNet.parity`: the parity.
* `FurtherNotions.FockNet.odd`: the involution of a unit vector.

## Main results

* `FurtherNotions.FockNet.parity_mul_quant_mul_parity`: second quantisation respects parity.
* `FurtherNotions.FockNet.parity_mul_odd`: **the involution of a unit vector anticommutes with the
  parity.**
-/

open GroupVonNeumann VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

variable (H) in
/-- The parity of a Fock space: the action of the reflection `f ↦ -f`. -/
def parity : Fock H →L[ℂ] Fock H :=
  (fockMap (LinearIsometryEquiv.neg ℝ (E := H)).toLinearIsometry).toContinuousLinearMap

/-- The parity of an exponential vector. -/
@[simp]
theorem parity_exponential (f : H) : parity H (exponential f) = exponential (-f) :=
  fockMap_exponential _ f

/-- The parity is an involution. -/
theorem parity_mul_self : parity H * parity H = 1 :=
  ext_exponential fun k k' => by simp [mul_apply_eq_comp]

/-- The parity is selfadjoint. -/
theorem star_parity : star (parity H) = parity H := ext_exponential fun k k' => by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    parity_exponential, parity_exponential, inner_exponential, inner_exponential, inner_neg_left,
    inner_neg_right]

/-- The parity is real. -/
theorem transpose_parity : transpose (EllTwo.conj _) (parity H) = parity H :=
  ext_exponential fun k k' => by
    rw [inner_transpose_apply EllTwo.conj_conj, conj_exponential, conj_exponential,
      parity_exponential, parity_exponential, inner_exponential, inner_exponential, inner_neg_right,
      inner_neg_right, real_inner_comm]

/-- **Second quantisation respects parity.** -/
theorem parity_mul_quant_mul_parity (V : H →ₗᵢ[ℝ] L) (x : Fock H →L[ℂ] Fock H) :
    parity L * quant V x * parity L = quant V (parity H * x * parity H) :=
  ext_exponential fun k k' => by
    have h : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (y : Fock H →L[ℂ] Fock H) (k k' : H), ⟪exponential k, (parity H * y * parity H)
          (exponential k')⟫_ℂ = ⟪exponential (-k), y (exponential (-k'))⟫_ℂ := fun y k k' => by
      rw [mul_assoc, mul_apply_eq_comp, ← star_parity, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_parity,
        mul_apply_eq_comp, parity_exponential, parity_exponential]
    rw [h, inner_quant, inner_quant, h, map_neg, map_neg, inner_neg_neg, inner_neg_neg]


/-- A power series with bounded coefficients that vanishes on the line has no coefficients. -/
theorem eq_zero_of_hasSum_pow {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C)
    (h : ∀ t : ℝ, HasSum (fun n => t ^ n • a n) 0) (n : ℕ) : a n = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  have hp : 0 < p.radius := one_pos.trans_le (p.le_radius_of_bound C (r := 1) fun n => by
    rw [NNReal.coe_one, one_pow, mul_one, ContinuousMultilinearMap.norm_mkPiRing]
    exact hC n)
  have h0 : p = 0 := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.eq_zero_of_eventually <|
    Eventually.of_forall fun t => by
      refine Eq.trans (tsum_congr fun n => ?_) (h t).tsum_eq
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  have h1 := congrArg norm (congrFun h0 n)
  rw [ContinuousMultilinearMap.norm_mkPiRing] at h1
  exact norm_eq_zero.1 (h1.trans norm_zero)

/-- The normalised powers of a number. -/
def powers (t : ℝ) : GroupL2 ℕ := ⟨fun n => (t ^ n / √n.factorial : ℝ), memℓp_gen <| by
  have h := NormedSpace.expSeries_div_summable (𝔸 := ℝ) (t ^ 2)
  refine h.congr fun n => ?_
  rw [Complex.norm_real, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm]⟩

/-- The entries of the powers. -/
theorem powers_apply (t : ℝ) (n : ℕ) : powers t n = (t ^ n / √n.factorial : ℝ) := rfl

/-- The inner products of the powers are those of the exponential vectors. -/
theorem inner_powers (s t : ℝ) : ⟪powers s, powers t⟫_ℂ = Real.exp ⟪s, t⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (powers s) (powers t)).unique ?_
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ⟪s, t⟫_ℝ
  rw [← Real.exp_eq_exp_ℝ] at h
  refine (Complex.hasSum_ofReal.2 h).congr_fun fun n => ?_
  rw [powers_apply, powers_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  have hn : √(n.factorial : ℝ) * √n.factorial = n.factorial := Real.mul_self_sqrt (by positivity)
  rw [div_mul_div_comm, hn, ← mul_pow]
  rfl

/-- The powers are total. -/
theorem dense_span_powers :
    (Submodule.span ℂ (Set.range powers)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  have key := eq_zero_of_hasSum_pow (a := fun n => ((√n.factorial)⁻¹ : ℝ) • v n) (C := ‖v‖)
    (fun n => ?_) fun t => ?_
  · refine lp.ext (funext fun n => ?_)
    exact (smul_eq_zero.1 (key n)).resolve_left (by positivity)
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (1 : ℝ) ≤ √n.factorial := Real.one_le_sqrt.2 (by exact_mod_cast n.factorial_pos)
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
      (lp.norm_apply_le_norm two_ne_zero v n)
  · have h := lp.hasSum_inner (𝕜 := ℂ) (powers t) v
    rw [(Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨t, rfl⟩)] at h
    refine h.congr_fun fun n => ?_
    rw [powers_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, smul_smul,
      Complex.real_smul, div_eq_mul_inv]

/-- The Fock space of the line consists of the square-summable sequences. -/
theorem exists_sequences :
    ∃ e : Fock ℝ ≃ₗᵢ[ℂ] GroupL2 ℕ, ∀ t, e (exponential t) = powers t := by
  obtain ⟨J, hJ⟩ := KTheory.exists_linearIsometry_of_inner_eq (exponential : ℝ → Fock ℝ) powers
    (Submodule.dense_iff_topologicalClosure_eq_top.1 dense_span_exponential) fun s t => by
      rw [inner_exponential, inner_powers]
  exact ⟨LinearIsometryEquiv.ofSurjective J (KTheory.LinearIsometry.surjective_of_dense J powers
    dense_span_powers fun t => ⟨_, hJ t⟩), hJ⟩

/-- The exchange of each even number with its successor. -/
def exchange : ℕ ≃ ℕ :=
  Function.Involutive.toPerm (fun n => if Even n then n + 1 else n - 1) fun n => by
    by_cases h : Even n
    · simp [h, Nat.even_add_one]
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h
      simp

/-- The exchange changes the parity. -/
theorem neg_one_pow_exchange (n : ℕ) : (-1 : ℝ) ^ exchange n = -(-1) ^ n := by
  show (-1 : ℝ) ^ (if Even n then n + 1 else n - 1) = _
  by_cases h : Even n
  · simp [h, pow_succ]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h
    simp [pow_succ]

/-- The operators on the Fock space of the line contain an involution that anticommutes with the
parity. -/
theorem exists_odd_line :
    ∃ u : Fock ℝ →L[ℂ] Fock ℝ, u * u = 1 ∧ parity ℝ * u = -(u * parity ℝ) := by
  obtain ⟨e, he⟩ := exists_sequences
  let R := lpReindex exchange
  have hR : ∀ v, R (R v) = v := fun v =>
    lp.ext (funext fun n => congrArg v (exchange.apply_symm_apply n))
  let u : Fock ℝ →L[ℂ] Fock ℝ := (e.trans (R.trans e.symm)).toLinearIsometry.toContinuousLinearMap
  have hu : ∀ v, u v = e.symm (R (e v)) := fun v => rfl
  refine ⟨u, ContinuousLinearMap.ext fun v => ?_, ext_exponential fun s t => ?_⟩
  · rw [mul_apply_eq_comp, hu, hu, LinearIsometryEquiv.apply_symm_apply, hR,
      LinearIsometryEquiv.symm_apply_apply, one_apply_eq_self]
  · have h : ∀ s t : ℝ, ⟪exponential s, u (exponential t)⟫_ℂ = ⟪powers s, R (powers t)⟫_ℂ :=
      fun s t => by
        rw [hu, ← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply, he, he]
    rw [mul_apply_eq_comp, ← star_parity, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, parity_exponential, h, neg_apply, inner_neg_right,
      ← ContinuousLinearMap.star_eq_adjoint, star_parity, mul_apply_eq_comp, parity_exponential, h]
    refine (lp.hasSum_inner (𝕜 := ℂ) (powers (-s)) (R (powers t))).unique ?_
    refine (lp.hasSum_inner (𝕜 := ℂ) (powers s) (R (powers (-t)))).neg.congr_fun fun n => ?_
    have hn : ∀ v : GroupL2 ℕ, R v n = v (exchange n) := fun v => rfl
    rw [hn, hn, RCLike.inner_apply, RCLike.inner_apply, powers_apply, powers_apply, powers_apply,
      powers_apply, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    rw [neg_pow s, neg_pow t, neg_one_pow_exchange]
    ring

/-- The odd involution of a unit vector. -/
def odd (k : L) (hk : ‖k‖ = 1) : Fock L →L[ℂ] Fock L :=
  quant (LinearIsometry.toSpanSingleton ℝ L hk) exists_odd_line.choose

/-- It is an involution. -/
theorem odd_mul_self (k : L) (hk : ‖k‖ = 1) : odd k hk * odd k hk = 1 := by
  rw [odd, ← map_mul, exists_odd_line.choose_spec.1, map_one]

/-- **It anticommutes with the parity.** -/
theorem parity_mul_odd (k : L) (hk : ‖k‖ = 1) :
    parity L * odd k hk = -(odd k hk * parity L) := by
  have h := parity_mul_quant_mul_parity (LinearIsometry.toSpanSingleton ℝ L hk)
    exists_odd_line.choose
  rw [exists_odd_line.choose_spec.2, neg_mul, mul_assoc _ (parity ℝ), parity_mul_self, mul_one,
    map_neg] at h
  have h' := congrArg (· * parity L) h
  simp only [mul_assoc, parity_mul_self, mul_one, neg_mul] at h'
  exact h'

/-- Isometries take odd involutions to odd involutions. -/
theorem quant_odd (V : H →ₗᵢ[ℝ] L) (k : H) (hk : ‖k‖ = 1) :
    quant V (odd k hk) = odd (V k) ((V.norm_map k).trans hk) := by
  rw [odd, odd, ← quant_comp]
  congr 1
  exact congrArg _ (LinearIsometry.ext fun t => by simp)

end FurtherNotions.FockNet
