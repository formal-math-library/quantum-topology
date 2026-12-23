/-
Linear differential equations with parameters on the whole line.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne

/-!
# Linear equations with parameters

The solution of a linear differential equation with smooth coefficients depends smoothly on the
time and on the parameters together.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The solution on the whole line of a linear equation in a Banach algebra, smooth in the
parameters and the time together. -/
theorem exists_contDiff_fundamental {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    {β : E × ℝ → 𝔸} (hβ : ContDiff ℝ ∞ β) :
    ∃ G : E × ℝ → 𝔸, ContDiff ℝ ∞ G ∧ (∀ x, G (x, 0) = 1) ∧
      ∀ x r, HasDerivAt (fun r => G (x, r)) (β (x, r) * G (x, r)) r := by
  choose G hG0 hG using fun x : E => LinearEquationLine.exists_solution
    (show Continuous fun r : ℝ => β (x, r) from hβ.continuous.comp (by fun_prop))
  refine ⟨fun p => G p.1 p.2, ?_, hG0, hG⟩
  let β' : (E × ℝ) × ℝ → 𝔸 := fun q => q.1.2 • β (q.1.1, q.1.2 * q.2)
  have hβ' : ContDiff ℝ ∞ β' := by fun_prop
  have h := LinearTransport.contDiff_solution hβ' (τ := 1) ⟨zero_le_one, le_rfl⟩
  have e : (fun p : E × ℝ => G p.1 p.2) = fun p => LinearTransport.solution β' (p, 1) := by
    funext p
    have h1 := LinearTransport.eq_solution hβ' p (u := fun s => G p.1 (p.2 * s)) (by simp [hG0])
      (fun s _ => ?_) 1 ⟨zero_le_one, le_rfl⟩
    · rw [← h1, mul_one]
    · have h2 := (hG p.1 (p.2 * s)).scomp s ((hasDerivAt_id s).const_mul p.2)
      simp only [mul_one] at h2
      exact (h2.congr_deriv (by simp [β'])).hasDerivWithinAt
  rw [e]
  exact h

/-- A linear system of equations with smooth coefficients has, for smooth initial values, a
solution on the whole line that is smooth in the parameters and the time together. -/
theorem exists_contDiff_solution {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {B : ι → ι → E × ℝ → ℂ} (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    {w₀ : ι → E → ℂ} (hw₀ : ∀ i, ContDiff ℝ ∞ (w₀ i)) :
    ∃ w : ι → E × ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i y, w i (y, 0) = w₀ i y) ∧
      ∀ i y r, HasDerivAt (fun r => w i (y, r)) (∑ j, B i j (y, r) * w j (y, r)) r := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  let 𝔸 := (ι → ℂ) →L[ℝ] (ι → ℂ)
  let M : ι → ι → 𝔸 := fun i j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).smulRight
      (Pi.single i (1 : ℂ))).restrictScalars ℝ
  let β : E × ℝ → 𝔸 := fun z => ∑ i, ∑ j, B i j z • M i j
  have hβ : ContDiff ℝ ∞ β := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hB i j).smul contDiff_const
  obtain ⟨G, hG, hG0, hGd⟩ := exists_contDiff_fundamental hβ
  have hM : ∀ i j v l, M i j v l = if l = i then v j else 0 := fun i j v l => by
    show v j • (Pi.single i (1 : ℂ) : ι → ℂ) l = _
    rw [Pi.single_apply, smul_ite, smul_zero, smul_eq_mul, mul_one]
  have hβv : ∀ z v i, β z v i = ∑ j, B i j z * v j := fun z v i => by
    simp [β, hM, Finset.sum_apply]
  refine ⟨fun i z => G z (fun j => w₀ j z.1) i, fun i => ?_, fun i y => by simp [hG0],
    fun i y r => ?_⟩
  · exact contDiff_pi.1 (hG.clm_apply (contDiff_pi.2 fun j => (hw₀ j).comp contDiff_fst)) i
  · have h := (hGd y r).clm_apply (hasDerivAt_const r fun j => w₀ j y)
    have h' := hasDerivAt_pi.1 h i
    simp only [map_zero, add_zero] at h'
    rw [← hβv]
    exact h'

/-- A solution of a linear system on `[0, 1]` that vanishes at time zero vanishes. -/
theorem eq_zero_of_linear_system {ι : Type*} [Fintype ι] {B : ι → ι → ℝ → ℂ}
    (hB : ∀ i j, ContinuousOn (B i j) (Icc 0 1)) {w : ι → ℝ → ℂ}
    (hw : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (w i) (∑ j, B i j r * w j r) r)
    (h0 : ∀ i, w i 0 = 0) (i : ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : w i r = 0 := by
  choose C hC using fun p : ι × ι => isCompact_Icc.exists_bound_of_continuousOn (hB p.1 p.2)
  have hw' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r i => w i r)
      (fun i => ∑ j, B i j r * w j r) r := fun r hr => hasDerivAt_pi.2 fun i => hw i r hr
  refine congrFun (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun r i => w i r) (f' := fun r i => ∑ j, B i j r * w j r)
    (K := ∑ p : ι × ι, |C p|) (a := 0) (b := 1)
    (fun x hx => (hw' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hw' x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (funext h0)
    (fun x hx => ?_) r hr) i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Finset.single_le_sum (f := fun i =>
    ∑ j, |C (i, j)| * ‖fun i => w i x‖) (fun i _ => by positivity) (Finset.mem_univ i))
  rw [norm_mul]
  exact mul_le_mul ((hC (i, j) x (Ico_subset_Icc_self hx)).trans (le_abs_self _))
    (norm_le_pi_norm (fun i => w i x) j) (norm_nonneg _) (abs_nonneg _)

/-- A solution of a linear system on `[0, 1]` that vanishes at time one vanishes. -/
theorem eq_zero_of_linear_system_one {ι : Type*} [Fintype ι] {B : ι → ι → ℝ → ℂ}
    (hB : ∀ i j, ContinuousOn (B i j) (Icc 0 1)) {w : ι → ℝ → ℂ}
    (hw : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (w i) (∑ j, B i j r * w j r) r)
    (h1 : ∀ i, w i 1 = 0) (i : ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : w i r = 0 := by
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, 1 - r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h := eq_zero_of_linear_system (B := fun i j r => -B i j (1 - r))
    (w := fun i r => w i (1 - r)) (fun i j => ((hB i j).comp (by fun_prop) hm).neg)
    (fun i r hr => ?_) (by simpa using h1) i (hm r hr)
  · simpa using h
  · have h2 := (hw i _ (hm r hr)).scomp r ((hasDerivAt_id r).const_sub 1)
    exact h2.congr_deriv (by simp [Finset.sum_neg_distrib])

/-- A curve of non-zero vectors whose derivative is always a multiple of the vector stays on one
line.  Nothing is asked of the multiples as functions of the time. -/
theorem exists_smul_eq_of_deriv_eq_smul {ι : Type*} [Fintype ι] {y : ι → ℝ → ℂ} {a : ℝ → ℂ}
    (hy : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (y i) (a r * y i r) r)
    (hy0 : ∀ r ∈ Icc (0 : ℝ) 1, ∃ i, y i r ≠ 0) : ∃ b : ℂ, ∀ i, y i 1 = b * y i 0 := by
  let N : ℝ → ℂ := fun r => ∑ i, y i r * (starRingEnd ℂ) (y i r)
  have hconj : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => (starRingEnd ℂ) (y i r))
      ((starRingEnd ℂ) (a r) * (starRingEnd ℂ) (y i r)) r := fun i r hr => by
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hy i r hr)
    simpa [Function.comp_def] using h
  have hN : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt N ((a r + (starRingEnd ℂ) (a r)) * N r) r :=
    fun r hr => by
    refine (HasDerivAt.fun_sum fun i _ => (hy i r hr).mul (hconj i r hr)).congr_deriv ?_
    simp only [N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hN0 : ∀ r ∈ Icc (0 : ℝ) 1, N r ≠ 0 := fun r hr => by
    obtain ⟨i, hi⟩ := hy0 r hr
    have e : N r = ((∑ i, ‖y i r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [N, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    rw [e, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩).ne'
  have hP : ∀ i j, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun r => y i r * (starRingEnd ℂ) (y j r) / N r) 0 r := fun i j r hr => by
    refine (((hy i r hr).mul (hconj j r hr)).div (hN r hr) (hN0 r hr)).congr_deriv ?_
    rw [div_eq_zero_iff]
    exact .inl (by simp only [Pi.mul_apply]; ring)
  have hc : ∀ i j, y i 1 * (starRingEnd ℂ) (y j 1) / N 1 =
      y i 0 * (starRingEnd ℂ) (y j 0) / N 0 := fun i j =>
    constant_of_has_deriv_right_zero (fun r hr => (hP i j r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hP i j r (Ico_subset_Icc_self hr)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨∑ j, (starRingEnd ℂ) (y j 0) * y j 1 / N 0, fun i => ?_⟩
  have h1 : y i 1 = ∑ j, y i 1 * (starRingEnd ℂ) (y j 1) / N 1 * y j 1 := by
    have : ∑ j, y i 1 * (starRingEnd ℂ) (y j 1) / N 1 * y j 1 = y i 1 * N 1 / N 1 := by
      simp only [N, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, mul_div_assoc, div_self (hN0 1 ⟨zero_le_one, le_rfl⟩), mul_one]
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring

/-- The solution of the adjoint equation `K' = -K β` with `K 0 = 1` is invertible. -/
theorem exists_adjoint_solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {β : ℝ → 𝔸} (hβ : Continuous β) :
    ∃ K G : ℝ → 𝔸, K 0 = 1 ∧ (∀ r, HasDerivAt K (-(K r * β r)) r) ∧ ∀ r, K r * G r = 1 := by
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hβ
  obtain ⟨H, hH0, hH⟩ := LinearEquationLine.exists_solution
    (MulOpposite.continuous_op.comp hβ.neg : Continuous fun r => MulOpposite.op (-β r))
  have hK : ∀ r, HasDerivAt (fun r => (H r).unop) (-((H r).unop * β r)) r := fun r => by
    let e := (MulOpposite.opContinuousLinearEquiv ℝ (M := 𝔸)).symm.toContinuousLinearMap
    have h := e.hasFDerivAt.comp_hasDerivAt r (hH r)
    refine h.congr_deriv ?_
    show (H r).unop * -β r = _
    rw [mul_neg]
  refine ⟨fun r => (H r).unop, G, by simp [hH0], hK, fun r => ?_⟩
  have hd : ∀ r, HasDerivAt (fun r => (H r).unop * G r) 0 r := fun r =>
    ((hK r).mul (hG r)).congr_deriv (by rw [neg_mul, mul_assoc, neg_add_cancel])
  have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  simpa [hG0, hH0] using this

/-- Two solutions of a linear system on `[0, 1]` from one vector, the first up to multiples of
itself, stay on one line. -/
theorem exists_smul_eq_of_linear_system {ι : Type} [Fintype ι] {B : ι → ι → ℝ → ℂ}
    (hB : ∀ i j, Continuous (B i j)) {v w : ι → ℝ → ℂ} {a : ℝ → ℂ}
    (hv : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (v i) (∑ j, B i j r * v j r + a r * v i r) r)
    (hw : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (w i) (∑ j, B i j r * w j r) r)
    (hv0 : ∀ r ∈ Icc (0 : ℝ) 1, ∃ i, v i r ≠ 0) (h0 : ∀ i, v i 0 = w i 0) :
    ∃ b : ℂ, ∀ i, v i 1 = b * w i 1 := by
  classical
  let 𝔸 := (ι → ℂ) →L[ℂ] (ι → ℂ)
  let M : ι → ι → 𝔸 := fun i j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).smulRight (Pi.single i (1 : ℂ))
  let β : ℝ → 𝔸 := fun r => ∑ i, ∑ j, B i j r • M i j
  have hβ : Continuous β := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hB i j).smul continuous_const
  have hM : ∀ i j v l, M i j v l = if l = i then v j else 0 := fun i j v l => by
    show v j • (Pi.single i (1 : ℂ) : ι → ℂ) l = _
    rw [Pi.single_apply, smul_ite, smul_zero, smul_eq_mul, mul_one]
  have hβv : ∀ r v, β r v = fun i => ∑ j, B i j r * v j := fun r v => by
    funext i
    simp [β, hM, Finset.sum_apply]
  obtain ⟨K, G, hK0, hK, hKG⟩ := exists_adjoint_solution hβ
  have hinj : ∀ r, Function.Injective (K r) := fun r =>
    (LinearMap.injective_iff_surjective (f := (K r).toLinearMap)).2 fun x =>
      ⟨G r x, congrArg (fun L : 𝔸 => L x) (hKG r)⟩
  have happ : ∀ {f f' : ℝ → ι → ℂ} {r}, (∀ i, HasDerivAt (fun r => f r i) (f' r i) r) →
      HasDerivAt (fun r => K r (f r)) (K r (f' r) - K r (β r (f r))) r := fun {f f' r} hf => by
    let e := ContinuousLinearMap.restrictScalarsL ℂ (ι → ℂ) (ι → ℂ) ℝ ℝ
    have h := ((e.hasFDerivAt.comp_hasDerivAt r (hK r)).clm_apply (hasDerivAt_pi.2 hf))
    refine h.congr_deriv ?_
    show -(K r (β r (f r))) + K r (f' r) = _
    rw [neg_add_eq_sub]
  have hy : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => K r (fun i => v i r) i)
      (a r * K r (fun i => v i r) i) r := fun i r hr => by
    have h := happ (f := fun r i => v i r) (f' := fun r i => ∑ j, B i j r * v j r + a r * v i r)
      (r := r) fun i => hv i r hr
    refine (hasDerivAt_pi.1 h i).congr_deriv ?_
    have e : (fun i => ∑ j, B i j r * v j r + a r * v i r) =
        β r (fun i => v i r) + a r • fun i => v i r := by
      funext i
      rw [hβv]
      rfl
    rw [e, map_add, map_smul, add_sub_cancel_left]
    rfl
  have hw' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => K r (fun i => w i r)) 0 r := fun r hr => by
    have h := happ (f := fun r i => w i r) (f' := fun r i => ∑ j, B i j r * w j r) (r := r)
      fun i => hw i r hr
    refine h.congr_deriv ?_
    rw [hβv, sub_self]
  have hconst : K 1 (fun i => w i 1) = K 0 fun i => w i 0 :=
    constant_of_has_deriv_right_zero (fun r hr => (hw' r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hw' r (Ico_subset_Icc_self hr)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨b, hb⟩ := exists_smul_eq_of_deriv_eq_smul hy fun r hr => by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hv0 r hr
    exact hi (congrFun (hinj r ((funext hne : K r _ = 0).trans (map_zero _).symm)) i)
  refine ⟨b, fun i => congrFun (hinj 1 (?_ : K 1 (fun i => v i 1) = K 1 (b • fun i => w i 1))) i⟩
  rw [map_smul, hconst]
  funext i
  rw [hb i, Pi.smul_apply, smul_eq_mul]
  simp only [h0]

end FurtherTheory.Faithful
