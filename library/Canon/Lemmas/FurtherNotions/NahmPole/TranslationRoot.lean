/-
The translations of the model knot solutions of SU(2) have the indicial root -2.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.RealKnotRoot
import Canon.Lemmas.FurtherNotions.NahmPole.Translation
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleWitnesses
import Canon.Lemmas.SU2Rep.QuaternionConj
import Canon.Lemmas.SU2Rep.TraceFrame
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# The translation of a knot of `SU(2)`

The covariant derivative of the model solution of a knot in a direction across the knot solves the
gauge-fixed linearised equations.  It has degree `-2`, does not depend on the coordinate along the
knot and stays bounded at the boundary off the knot, where the Nahm pole does not move.

## Main results

* `FurtherNotions.NahmPole.isKnotIndicialRoot_su2_neg_two`: a knot has the indicial root `-2`.
-/

open Filter KapustinWitten SU2Knot SU2Rep
open scoped Topology ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherNotions.NahmPole

/-! ### The translation -/

/-- The covariant derivative in the direction `x¹` of the coefficient `ζ ^ m / P` of the one-form
across the knot. -/
def transW (m : ℕ) (z : Coord) : ℂ := dW 1 m z 1 + Complex.I * dq 1 m z 2 * knotW 1 m z

/-- The potential does not depend on the coordinate along the knot. -/
theorem ddq_zero_left (m : ℕ) (z : Coord) (μ : Fin 4) : ddq 1 m z 0 μ = 0 := by
  simp [ddq, ddP, dP, ddR, dR, ey]

/-- The second differential of the potential is symmetric. -/
theorem ddq_comm (m : ℕ) (z : Coord) (μ ν : Fin 4) : ddq 1 m z μ ν = ddq 1 m z ν μ := by
  have : ddR z μ ν = ddR z ν μ := by
    unfold ddR
    by_cases h : μ = ν
    · subst h; rfl
    · simp [h, Ne.symm h, mul_comm]
  simp only [ddq, ddP, this]
  ring

/-- The translation of the model solution in the direction `x¹`. -/
theorem translation_su2Knot (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    (fun μ => curvature (su2KnotA 1 m) 1 μ z) =
        ![su2Mat 0 0 0, su2Mat 0 0 0, su2Mat (-(ddq 1 m z 1 1 + ddq 1 m z 2 2) / 2) 0 0,
          su2Mat (-ddq 1 m z 3 2 / 2) 0 0] ∧
      (fun μ => covDeriv (su2KnotA 1 m) 1 (fun v => su2KnotPhi 1 m v μ) z) =
        ![su2Mat (ddq 1 m z 3 1 / 2) 0 0, su2Mat 0 ((transW m z).re / 2) ((transW m z).im / 2),
          su2Mat 0 (-(transW m z).im / 2) ((transW m z).re / 2), su2Mat 0 0 0] := by
  have hA := fun μ ν => congrFun (congrFun (congrArg Prod.snd (jet_su2Knot 1 le_rfl m hz).1) μ) ν
  have hΦ := fun μ ν => congrFun (congrFun (congrArg Prod.snd (jet_su2Knot 1 le_rfl m hz).2) μ) ν
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat 0 0 0 :=
    (su2Mat_eq_zero_iff.2 ⟨rfl, rfl, rfl⟩).symm
  simp only [jet] at hA hΦ
  constructor <;> funext μ
  · rw [curvature, hA, hA, Ring.lie_def]
    fin_cases μ <;> simp [su2KnotA, su2KnotJet, ddq_zero_left, Gauge.su2Mat_commutator, su2Mat_add,
      su2Mat_sub, h0]
    all_goals congr 1; ring
  · rw [covDeriv, hΦ, Ring.lie_def]
    fin_cases μ <;> simp [su2KnotA, su2KnotPhi, su2KnotJet, Gauge.su2Mat_commutator, su2Mat_add,
      h0, transW, ddq_comm m z 1 3]
    all_goals congr 1 <;> ring

/-! ### The behaviour at the boundary -/

/-- The sum of the monomials of degree `m - 1` in `R + y` and `R - y`. -/
def monomialSum (m : ℕ) (z : Coord) : ℝ :=
  ∑ i ∈ Finset.range m, (knotR z + z 3) ^ i * (knotR z - z 3) ^ (m - 1 - i)

/-- The geometric sum. -/
theorem monomialSum_mul (m : ℕ) (z : Coord) :
    monomialSum m z * (2 * z 3) = (knotR z + z 3) ^ m - (knotR z - z 3) ^ m := by
  rw [monomialSum, ← geom_sum₂_mul]
  ring

/-- The tangential derivatives of the potential extend smoothly to the boundary off the knot. -/
theorem dq_eq (m : ℕ) {z : Coord} (hz : 0 < z 3) {μ : Fin 4} (hμ : μ = 1 ∨ μ = 2) :
    dq 1 m z μ = (m + 1) * z μ * monomialSum m z / (knotR z * monomialSum (m + 1) z) := by
  have hP : knotP 1 m z = z 3 * (monomialSum (m + 1) z / (m + 1)) := knotP_eq_mul m z
  have hP0 := (knotP_pos 1 le_rfl m hz).ne'
  have hR := (knotR_pos hz).ne'
  have hS : monomialSum (m + 1) z ≠ 0 := fun h => hP0 (by rw [hP, h]; simp)
  have h := monomialSum_mul m z
  have hd : dP 1 m z μ = z μ / knotR z * (monomialSum m z * z 3) := by
    have e : dP 1 m z μ = z μ / knotR z * ((knotR z + z 3) ^ m - (knotR z - z 3) ^ m) / 2 := by
      rcases hμ with rfl | rfl <;> simp [dP, dR, ey] <;> ring
    rw [e, ← h]
    ring
  rw [dq, hd, hP]
  field_simp

/-- The distance `R` is continuous. -/
theorem continuous_knotR : Continuous knotR := by unfold knotR; fun_prop

/-- The sum of monomials is continuous. -/
theorem continuous_monomialSum (m : ℕ) : Continuous (monomialSum m) := by
  have := continuous_knotR
  unfold monomialSum
  fun_prop

/-- At the boundary the tangential derivatives of the potential are those of `m log r`. -/
theorem exists_eq_y_mul (m : ℕ) : ∃ K : Coord → ℝ, Continuous K ∧ ∀ z,
    m * knotR z * monomialSum (m + 1) z - (m + 1) * (z 1 ^ 2 + z 2 ^ 2) * monomialSum m z =
      z 3 * K z := by
  induction m with
  | zero => exact ⟨0, continuous_const, fun z => by simp [monomialSum]⟩
  | succ m ih =>
    obtain ⟨K, hK, h⟩ := ih
    have hR := continuous_knotR
    have hS := continuous_monomialSum (m + 1)
    refine ⟨fun z => (knotR z - z 3) * K z + (m + 1) * (knotR z + z 3) ^ (m + 1) -
      (knotR z - z 3) * monomialSum (m + 1) z, by fun_prop, fun z => ?_⟩
    have e : ∀ m, monomialSum (m + 1) z = (knotR z + z 3) ^ m + (knotR z - z 3) * monomialSum m z :=
      fun m => by simpa [monomialSum] using geom_sum₂_succ_eq (knotR z + z 3) (knotR z - z 3)
    push_cast
    linear_combination ((m : ℝ) + 1) * knotR z * e (m + 1) + (knotR z - z 3) * h z -
      (m + 1) * (z 1 ^ 2 + z 2 ^ 2) * e m +
      ((m + 1) * (knotR z + z 3) ^ m + monomialSum (m + 1) z) * knotR_sq z

/-- The coefficient across the knot extends continuously to the boundary off the knot. -/
theorem exists_transW_eq (m : ℕ) : ∃ K : Coord → ℂ, Continuous K ∧ ∀ z : Coord, 0 < z 3 →
    transW (m + 1) z = K z / ((knotR z * monomialSum (m + 2) z ^ 2 : ℝ) : ℂ) := by
  obtain ⟨K, hK, h⟩ := exists_eq_y_mul (m + 1)
  refine ⟨fun z => ((z 1 : ℂ) + z 2 * Complex.I) ^ m * ((m + 2) * K z : ℝ), by fun_prop,
    fun z hz => ?_⟩
  have hP : knotP 1 (m + 1) z = z 3 * (monomialSum (m + 2) z / ((m + 1 : ℕ) + 1)) :=
    knotP_eq_mul _ z
  have hP0 := (knotP_pos 1 le_rfl (m + 1) hz).ne'
  have hR := (knotR_pos hz).ne'
  have hS : monomialSum (m + 2) z ≠ 0 := fun h => hP0 (by rw [hP, h]; simp)
  rw [transW, dW, knotW, dq_eq _ hz (.inl rfl), dq_eq _ hz (.inr rfl), hP]
  have hC : ((m : ℂ) + 1) * knotR z * monomialSum (m + 2) z -
      (m + 2) * (z 1 ^ 2 + z 2 ^ 2) * monomialSum (m + 1) z = z 3 * K z := by
    have h := congrArg ((↑) : ℝ → ℂ) (h z)
    push_cast at h
    linear_combination h
  have hz' : (z 3 : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hR' : (knotR z : ℂ) ≠ 0 := by exact_mod_cast hR
  have hS' : (monomialSum (m + 2) z : ℂ) ≠ 0 := by exact_mod_cast hS
  simp only [dζ, Matrix.cons_val, Nat.add_sub_cancel, pow_succ, mul_one]
  push_cast
  field_simp
  linear_combination ((z 1 : ℂ) + z 2 * Complex.I) ^ m * (m + 2) * hC +
    ((z 1 : ℂ) + z 2 * Complex.I) ^ m * (m + 2) ^ 2 * monomialSum (m + 1) z * z 2 ^ 2 *
      Complex.I_sq

/-- Off the knot the denominators stay positive up to the boundary. -/
theorem monomialSum_pos (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    0 < knotR z ∧ 0 < monomialSum (m + 1) z := by
  have hR : 0 < knotR z := Real.sqrt_pos.2 (by rw [hz]; positivity)
  refine ⟨hR, Finset.sum_pos (fun i _ => ?_) ⟨0, by simp⟩⟩
  rw [hz]
  simp only [add_zero, sub_zero]
  positivity

/-- The tangential derivatives of the potential are `C²` at the boundary off the knot. -/
theorem contDiffAt_quotient (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0)
    (μ : Fin 4) : ContDiffAt ℝ 2 (fun z : Coord =>
      (m + 1) * z μ * monomialSum m z / (knotR z * monomialSum (m + 1) z)) z := by
  have hR : ContDiffAt ℝ 2 knotR z := by
    unfold knotR
    exact ContDiffAt.sqrt (by fun_prop) (by rw [hz]; simpa using hr)
  have hS : ∀ m, ContDiffAt ℝ 2 (monomialSum m) z := fun m => by
    unfold monomialSum
    fun_prop
  have h := monomialSum_pos m hz hr
  exact (ContDiffAt.mul (by fun_prop) (hS m)).div (hR.mul (hS _)) (mul_pos h.1 h.2).ne'

/-- The second derivatives of the potential with a tangential index stay bounded. -/
theorem isBigO_ddq (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) (μ : Fin 4)
    {ν : Fin 4} (hν : ν = 1 ∨ ν = 2) :
    (fun w => ddq 1 m w μ ν) =O[𝓝[{w | 0 < w 3}] z] fun _ => (1 : ℝ) := by
  have h := (((contDiffAt_quotient m hz hr ν).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := Pi.single μ 1))).continuousAt
  refine ((h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [← covector_apply (fun μ => ddq 1 m w μ ν) μ, ← (hasFDerivAt_dq 1 le_rfl m hw ν).fderiv]
  refine DFunLike.congr_fun (EventuallyEq.fderiv_eq ?_) _
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hw] with v hv
  exact (dq_eq m hv hν).symm

/-- The coefficient across the knot stays bounded. -/
theorem isBigO_transW (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    transW (m + 1) =O[𝓝[{w | 0 < w 3}] z] fun _ => (1 : ℝ) := by
  obtain ⟨K, hK, h⟩ := exists_transW_eq m
  have h0 := monomialSum_pos (m + 1) hz hr
  have := continuous_knotR
  have := continuous_monomialSum (m + 2)
  have hc := (hK.continuousAt (x := z)).div
    (g := fun w => ((knotR w * monomialSum (m + 2) w ^ 2 : ℝ) : ℂ)) (by fun_prop)
    (by exact_mod_cast (mul_pos h0.1 (pow_pos h0.2 2)).ne')
  refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw using (h w hw).symm

/-! ### Symmetries -/

/-- The model solutions have degree `-1`. -/
theorem su2Knot_smul (m : ℕ) {c : ℝ} (hc : 0 < c) (z : Coord) :
    su2KnotA 1 m (c • z) = c⁻¹ • su2KnotA 1 m z ∧
      su2KnotPhi 1 m (c • z) = c⁻¹ • su2KnotPhi 1 m z := by
  have hR : knotR (c • z) = c * knotR z := by
    simp only [knotR, Pi.smul_apply, smul_eq_mul]
    rw [show (c * z 1) ^ 2 + (c * z 2) ^ 2 + (c * z 3) ^ 2 =
      c ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) by ring, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  have hdR : dR (c • z) = dR z := by
    simp [dR, hR, mul_div_mul_left _ _ hc.ne']
  have hP := knotP_smul 1 m z hc
  have hq : ∀ μ, dq 1 m (c • z) μ = c⁻¹ * dq 1 m z μ := fun μ => by
    simp only [dq, dP, hdR, hR, hP, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub, mul_pow]
    field_simp
    ring
  have hW : knotW 1 m (c • z) = c⁻¹ * knotW 1 m z := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [knotW, hP, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_assoc, ← mul_add, mul_pow, pow_succ]
    field_simp
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [su2KnotA, su2KnotPhi, su2KnotJet, hq, hW, smul_su2Mat]
  all_goals congr 1 <;> ring

/-- The model solutions do not depend on the coordinate along the knot. -/
theorem su2Knot_add_right (m : ℕ) (r : ℝ) (z : Coord) :
    su2KnotA 1 m (z + Pi.single 0 r) = su2KnotA 1 m z ∧
      su2KnotPhi 1 m (z + Pi.single 0 r) = su2KnotPhi 1 m z := by
  have hR : knotR (z + Pi.single 0 r) = knotR z := by simp [knotR]
  have hP : knotP 1 m (z + Pi.single 0 r) = knotP 1 m z := by simp [knotP, hR]
  have hq : dq 1 m (z + Pi.single 0 r) = dq 1 m z := funext fun μ => by simp [dq, dP, dR, hR, hP]
  have hW : knotW 1 m (z + Pi.single 0 r) = knotW 1 m z := by simp [knotW, hP]
  simp only [su2KnotA, su2KnotPhi, su2KnotJet, hq, hW, and_self]

/-! ### The root -/

/-- A matrix with bounded coordinates is bounded. -/
theorem isBigO_su2Mat {l : Filter Coord} {f g h : Coord → ℝ} (hf : f =O[l] fun _ => (1 : ℝ))
    (hg : g =O[l] fun _ => (1 : ℝ)) (hh : h =O[l] fun _ => (1 : ℝ)) :
    (fun w => su2Mat (f w) (g w) (h w)) =O[l] fun _ => (1 : ℝ) := by
  have e : (fun w => su2Mat (f w) (g w) (h w)) = fun w =>
      f w • su2Mat 1 0 0 + g w • su2Mat 0 1 0 + h w • su2Mat 0 0 1 := funext fun w => by
    simp [smul_su2Mat, su2Mat_add]
  have hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (fun _ : Coord => X) =O[l] fun _ => (1 : ℝ) := fun X =>
    Asymptotics.isBigO_const_const X one_ne_zero l
  rw [e]
  simpa using ((hf.smul (hc (su2Mat 1 0 0))).add (hg.smul (hc (su2Mat 0 1 0)))).add
    (hh.smul (hc (su2Mat 0 0 1)))

/-- The translation stays bounded at the boundary off the knot. -/
theorem isBigO_translation (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    (fun w => ((fun μ => curvature (su2KnotA 1 (m + 1)) 1 μ w), fun μ =>
      covDeriv (su2KnotA 1 (m + 1)) 1 (fun v => su2KnotPhi 1 (m + 1) v μ) w))
      =O[𝓝[{w | 0 < w 3}] z] fun _ => (1 : ℝ) := by
  have h1 := fun μ => isBigO_ddq (m + 1) hz hr μ (ν := 1) (.inl rfl)
  have h2 := fun μ => isBigO_ddq (m + 1) hz hr μ (ν := 2) (.inr rfl)
  have hW := isBigO_transW m hz hr
  have hre := (Complex.reCLM.isBigO_comp (transW (m + 1)) (𝓝[{w | 0 < w 3}] z)).trans hW
  have him := (Complex.imCLM.isBigO_comp (transW (m + 1)) (𝓝[{w | 0 < w 3}] z)).trans hW
  have h0 : (fun _ : Coord => (0 : ℝ)) =O[𝓝[{w | 0 < w 3}] z] fun _ => (1 : ℝ) :=
    Asymptotics.isBigO_zero _ _
  have hhalf : ∀ {f : Coord → ℝ}, f =O[𝓝[{w | 0 < w 3}] z] (fun _ => (1 : ℝ)) →
      (fun w => f w / 2) =O[𝓝[{w | 0 < w 3}] z] fun _ => (1 : ℝ) := fun {f} hf => by
    simpa [div_eq_inv_mul] using hf.const_mul_left (2 : ℝ)⁻¹
  refine (Asymptotics.IsBigO.prod_left (Asymptotics.isBigO_pi.2 fun μ => ?_)
    (Asymptotics.isBigO_pi.2 fun μ => ?_)).congr' (eventually_nhdsWithin_of_forall fun w hw =>
      (Prod.ext (translation_su2Knot (m + 1) hw).1 (translation_su2Knot (m + 1) hw).2).symm) .rfl
  · fin_cases μ
    exacts [isBigO_su2Mat h0 h0 h0, isBigO_su2Mat h0 h0 h0,
      isBigO_su2Mat (hhalf ((h1 1).add (h2 2)).neg_left) h0 h0,
      isBigO_su2Mat (hhalf (h2 3).neg_left) h0 h0]
  · fin_cases μ
    exacts [isBigO_su2Mat (hhalf (h1 3)) h0 h0, isBigO_su2Mat h0 (hhalf hre) (hhalf him),
      isBigO_su2Mat h0 (hhalf him.neg_left) (hhalf hre), isBigO_su2Mat h0 h0 h0]

/-- **A knot has the indicial root `-2`**: the translation of the model solution across the knot. -/
theorem isKnotIndicialRoot_su2_neg_two {k : ℕ} (hk : 0 < k) :
    IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      (((2 * k : ℕ) : ℝ) • diagonalTriple 0) (su2KnotA 1 (2 * k)) (su2KnotPhi 1 (2 * k)) (-2) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have hs := KnotPoleWitnesses.isModelKnotSolution_su2Knot (even_two_mul k)
  rw [hm] at hs ⊢
  have hO : IsOpen {z : Coord | 0 < z 3} := isOpen_lt continuous_const (continuous_apply 3)
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
  refine isKnotIndicialRoot_ofReal (a := fun z μ => curvature (su2KnotA 1 (m + 1)) 1 μ z)
    (ϕ := fun z μ => covDeriv (su2KnotA 1 (m + 1)) 1 (fun v => su2KnotPhi 1 (m + 1) v μ) z) hs
    ⟨![0, 0, 0, 1], by simp, fun h => ?_⟩ (fun z hz =>
      ⟨?_, ?_, fun μ => ?_, ?_, fun r => ?_, fun c hc => ?_⟩) fun z hz hr => ?_
  · have h0 := congrFun (congrArg Prod.fst h) 2
    have e := congrFun (translation_su2Knot (m + 1) (z := ![0, 0, 0, 1]) (by simp)).1 2
    have e' := su2Mat_eq_zero_iff.1 (e.symm.trans h0)
    simp [ddq, ddP, dP, dR, ddR, ey, knotP, knotR] at e'
    exact absurd e' (by positivity)
  · exact contDiffAt_pi.2 fun μ => (contDiffOn_curvature hO hs.2.1 1 μ).contDiffAt (hO.mem_nhds hz)
  · exact contDiffAt_pi.2 fun μ => (contDiffOn_covDeriv hO hs.2.1 (contDiffOn_pi.1 hs.2.2.1 μ)
      1).contDiffAt (hO.mem_nhds hz)
  · have h := translation_su2Knot (m + 1) hz
    have hmem : ∀ a b c : ℝ, su2Mat a b c ∈ Submodule.span ℝ
        (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun a b c =>
      Submodule.subset_span (Gauge.su2Mat_mem_lieAlgebra a b c)
    simp only [congrFun h.1 μ, congrFun h.2 μ]
    fin_cases μ <;> exact ⟨hmem _ _ _, hmem _ _ _⟩
  · refine jetLinearization_translation (fun μ => ?_) (fun μ => ?_) ?_ 1
    · exact ((contDiffOn_pi.1 hs.2.1 μ).contDiffAt (hO.mem_nhds hz)).of_le (by norm_cast)
    · exact ((contDiffOn_pi.1 hs.2.2.1 μ).contDiffAt (hO.mem_nhds hz)).of_le (by norm_cast)
    · filter_upwards [hO.mem_nhds hz] with v hv using (hs.2.2.2.1 v hv).2
  · rw [show Function.update z 0 r = z + Pi.single 0 (r - z 0) from funext fun i => by
      by_cases h : i = 0 <;> simp [h]]
    have h := fun v => su2Knot_add_right (m + 1) (r - z 0) v
    exact ⟨funext fun μ => curvature_add_right (fun v => (h v).1) _ _ _,
      funext fun μ => covDeriv_add_right (fun v => (h v).1) (fun v => congrFun (h v).2 μ) _ _⟩
  · rw [Real.rpow_neg hc.le, Real.rpow_two]
    have h := fun v => su2Knot_smul (m + 1) hc v
    exact ⟨funext fun μ => curvature_smul hc.ne' (fun v => (h v).1) _ _ _,
      funext fun μ => covDeriv_smul hc.ne' (fun v => (h v).1) (fun v => congrFun (h v).2 μ) _ _⟩
  · have hr' : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := fun h => hr (by
      simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg (z 1)) (sq_nonneg (z 2))).1 h)
    obtain ⟨C, hC⟩ := (isBigO_translation m hz hr').bound
    refine ⟨C, hC.mono fun w hw => ?_⟩
    simpa using hw

end FurtherNotions.NahmPole

end
