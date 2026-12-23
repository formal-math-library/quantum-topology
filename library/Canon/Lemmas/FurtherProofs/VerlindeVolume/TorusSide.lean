/-
The average of the powers of a peaked class function over the maximal torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.TorusAverage
import Canon.Lemmas.KTheory.FHT.AlcoveCells
import Canon.Lemmas.Lie.Cohomology.Whitehead
import Canon.Lemmas.FurtherProofs.VerlindeVolume.GroupSide
import Canon.Lemmas.FurtherProofs.VerlindeVolume.TracePower

/-!
# Powers of a peaked function on the torus

The averages of the powers of the peaked class function over a simply connected compact group of
unitary matrices are integrals over the maximal torus, and these are asymptotic to Gaussian
integrals against the squares of the roots.

## Main results

* `FurtherProofs.VerlindeVolume.tendsto_sqrt_pow_mul_integral_torus`: the asymptotic.
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup MeasureTheory Finset Filter Topology
open KTheory KTheory.ConjugationTwisting LowDimensionalTopology.Witten Asymptotics
open scoped Matrix Matrix.Norms.L2Operator Real

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherProofs.VerlindeVolume

section Sine

variable {ν κ : Type*} [Fintype ν] (P : Finset κ) (ℓ : κ → (ν → ℝ) →L[ℝ] ℝ)

/-- The product of the squares of the sines is bounded by a power of the norm. -/
theorem exists_prod_sin_sq_le : ∃ C : ℝ, ∀ w : ν → ℝ,
    |∏ p ∈ P, (2 * Real.sin (π * ℓ p w)) ^ 2| ≤ C * ‖w‖ ^ (2 * P.card) := by
  refine ⟨∏ p ∈ P, (2 * (π * ‖ℓ p‖)) ^ 2, fun w => ?_⟩
  rw [abs_prod, pow_mul, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod (fun p _ => abs_nonneg _) fun p _ => ?_
  rw [abs_pow, abs_mul, abs_two, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h1 : |Real.sin (π * ℓ p w)| ≤ |π * ℓ p w| := Real.abs_sin_le_abs
  have h2 : |ℓ p w| ≤ ‖ℓ p‖ * ‖w‖ := (ℓ p).le_opNorm w
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  nlinarith [Real.pi_pos]

omit [Fintype ν] in
/-- On rays the product of the squares of the sines is asymptotic to that of the linear forms. -/
theorem tendsto_prod_sin_sq_div (v : ν → ℝ) :
    Tendsto (fun t : ℝ => (∏ p ∈ P, (2 * Real.sin (π * ℓ p (t • v))) ^ 2) / t ^ (2 * P.card))
      (𝓝[>] 0) (𝓝 (∏ p ∈ P, (2 * π * ℓ p v) ^ 2)) := by
  have h : ∀ x : ℝ, Tendsto (fun t : ℝ => 2 * Real.sin (π * (t * x)) / t) (𝓝[>] 0)
      (𝓝 (2 * π * x)) := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.sin (π * (t * x))) (2 * π * x) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const x).const_mul π).sin).const_mul 2
      exact this.congr_deriv (by simp; ring)
    refine (h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr
      fun t => ?_
    simp [slope_def_field]
  refine (tendsto_finsetProd P fun p _ => (h (ℓ p v)).pow 2).congr fun t => ?_
  simp only [map_smul, smul_eq_mul, div_pow, prod_div_distrib, prod_const]
  rw [← pow_mul]

end Sine

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {e : (Σ j, I j) ≃ ↥b.support}

omit [CompactSpace K] in
/-- The matrices of the Lie algebra have trace zero. -/
theorem trace_eq_zero_of_isSimplyConnectedCompactForm
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ) (x : L) : (φ x).trace = 0 := by
  have hx : x ∈ Submodule.span ℂ {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← coe_derivedSeries_one_eq, derivedSeries_one_eq_top]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, v, rfl⟩ := hy
    rw [hG.map_lie, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Matrix.trace_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, Matrix.trace_smul, hy, smul_zero]

/-- The direction `∑ y p (2 π i) α_p^∨` of the torus. -/
def torusCLM (φ : L →ₗ[ℂ] Matrix n n ℂ) (e : (Σ j, I j) ≃ ↥b.support) :
    ((Σ j, I j) → ℝ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap (∑ p, (LinearMap.proj p).smulRight
    ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)))

omit [CompactSpace K] in
/-- **The integrals over the torus.** -/
theorem tendsto_sqrt_pow_mul_integral_torus
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) {a : ((Σ j, I j) → ℝ) → K}
    (ha : ∀ y, toMatrix K (a y) = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)))) :
    Tendsto (fun s : ℕ => √s ^ (Fintype.card (Σ j, I j) + 2 * ∑ j, (C j).positiveRoots.ncard) *
        ∫ y in Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          peak (toMatrix K (a y)) ^ s * torusWeylDensity h.isFiniteType y) atTop
      (𝓝 (∫ y : (Σ j, I j) → ℝ, Real.exp (-traceNorm (torusCLM φ e y)) *
        ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2)) := by
  classical
  set Q : Set ((Σ j, I j) → ℝ) := Set.univ.pi fun _ => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQ0 : Q ∈ 𝓝 0 := set_pi_mem_nhds Set.finite_univ fun _ _ =>
    Icc_mem_nhds (by norm_num) (by norm_num)
  let X := torusCLM φ e
  have hXa : ∀ y, toMatrix K (a y) = NormedSpace.exp (X y) := fun y => by
    rw [ha]
    simp [X, torusCLM]
  have hac := continuous_of_toMatrix_eq_exp ha
  have hu : ∀ g : K, toMatrix K g ∈ Matrix.unitaryGroup n ℂ := fun g => g.1.2
  -- the linear forms
  let P : Finset (Σ j, (I j → ℤ)) :=
    univ.sigma fun j => (h.isFiniteType j).finite_positiveRoots.toFinset
  let ℓ : (Σ j, (I j → ℤ)) → ((Σ j, I j) → ℝ) →L[ℝ] ℝ := fun p =>
    ∑ i, ((C p.1).toWeight p.2 i : ℝ) • ContinuousLinearMap.proj (⟨p.1, i⟩ : Σ j, I j)
  have hℓ : ∀ p y, ℓ p y = ∑ i, ((C p.1).toWeight p.2 i : ℝ) * y ⟨p.1, i⟩ := fun p y => by
    simp [ℓ]
  have hP : P.card = ∑ j, (C j).positiveRoots.ncard := by
    rw [card_sigma]
    exact sum_congr rfl fun j _ =>
      (Set.ncard_eq_toFinset_card _ (h.isFiniteType j).finite_positiveRoots).symm
  have hdens : ∀ y, torusWeylDensity h.isFiniteType y = ∏ p ∈ P, (2 * Real.sin (π * ℓ p y)) ^ 2 :=
    fun y => by
      rw [prod_sigma, torusWeylDensity]
      simp only [hℓ]
  have hlim : ∀ y : (Σ j, I j) → ℝ, ∏ p ∈ P, (2 * π * ℓ p y) ^ 2 =
      ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2 := fun y => by
    rw [prod_sigma]
    simp only [hℓ, prod_pow]
  -- the points of the torus
  obtain ⟨B, σ, hB, hpt⟩ := h.exists_isFactorFrame hG
  have hone : ∀ y, toMatrix K (a y) = 1 → ∀ p, ∃ k : ℤ, y p = k := fun y hy =>
    (hB.toIsCompactFrame.torusPoint_eq_one_iff y).1 ((hpt y).trans ((ha y).symm.trans hy))
  have hskew : ∀ y, (X y)ᴴ = -X y := fun y =>
    WittenVolume.conjTranspose_eq_neg (ι := (Matrix.unitaryGroup n ℂ).subtype.comp K.subtype) hu
      fun t => ⟨a (t • y), by
        show toMatrix K (a (t • y)) = _
        rw [hXa, map_smul]⟩
  have hXinj : ∀ y, y ≠ 0 → X y ≠ 0 := fun y hy h0 => by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
    obtain ⟨k, hk⟩ := hone ((2 * y p)⁻¹ • y) (by rw [hXa, map_smul, h0, smul_zero,
      NormedSpace.exp_zero]) p
    have hp' : y p ≠ 0 := hp
    have h1 : (2 * k : ℤ) = 1 := by
      have : (2 : ℝ) * k = 1 := by
        rw [← hk, Pi.smul_apply, smul_eq_mul]
        field_simp
      exact_mod_cast this
    omega
  -- Laplace's method
  let f : ((Σ j, I j) → ℝ) → ℝ := fun y => peak (toMatrix K (a y))
  let q : ((Σ j, I j) → ℝ) → ℝ := fun y => traceNorm (X y)
  have hfc : Continuous f :=
    continuous_peak.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hac))
  have hqc : Continuous q := by
    have : Continuous fun w => (X w ^ 2).trace := ((X.continuous.pow 2).matrix_trace)
    exact (Complex.continuous_re.comp this).neg.div_const _
  have hq : ∀ (t : ℝ) w, q (t • w) = t ^ 2 * q w := fun t w => by
    simp only [q, map_smul, traceNorm_smul]
  have htr : ∀ y, (X y).trace = 0 := fun y => by
    simp [X, torusCLM, Matrix.trace_sum, Matrix.trace_smul,
      trace_eq_zero_of_isSimplyConnectedCompactForm hG]
  have ho : (fun w => f w - (1 - q w)) =o[𝓝 0] fun w => ‖w‖ ^ 2 :=
    (peak_exp_isLittleO X hskew htr).congr_left fun w => by simp only [f, q, hXa, traceNorm]
  obtain ⟨ε, hε, hεq⟩ := exists_mul_sq_norm_le hqc hq fun w hw =>
    traceNorm_pos (hskew w) (hXinj w hw)
  obtain ⟨δ, hδ, hdom⟩ := exists_le_exp_neg hQ hfc (fun w hw hw0 => by
    refine lt_of_le_of_ne (peak_le_one (hu _)) fun h1 => hw0 (funext fun p => ?_)
    obtain ⟨k, hk⟩ := hone w (eq_one_of_peak_eq_one (hu _) h1) p
    obtain ⟨h2, h3⟩ := hw p trivial
    rw [hk] at h2 h3 ⊢
    have h4 : (-1 : ℝ) < k := by linarith
    have h5 : (k : ℝ) < 1 := by linarith
    have h6 : k = 0 := by
      have h7 : (-1 : ℤ) < k := by exact_mod_cast h4
      have h8 : k < 1 := by exact_mod_cast h5
      omega
    simp [h6]) ho hε hεq
  obtain ⟨D, hD⟩ := exists_prod_sin_sq_le P ℓ
  have hdc : Continuous fun y => ∏ p ∈ P, (2 * Real.sin (π * ℓ p y)) ^ 2 := by fun_prop
  have hlap := LowDimensionalTopology.Witten.tendsto_sqrt_pow_mul_setIntegral_pow (m := 2 * P.card)
    hQ.measurableSet hQ0 hfc hdc hδ (fun w _ => peak_nonneg _) hdom ho hq (fun w _ => hD w)
    fun v => tendsto_prod_sin_sq_div P ℓ v
  rw [hP] at hlap
  simp only [hlim] at hlap
  simp only [hdens]
  exact hlap

end FurtherProofs.VerlindeVolume

end
