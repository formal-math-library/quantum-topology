/-
Averages of two-sided evolutions and the Sylvester equation.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Averages of two-sided evolutions

For self-adjoint `H`, `K` with finite spectrum, `smearedPair W H K a` is the average against `W` of
`e^{itH} a e^{-itK}`.  It multiplies the block of `a` between the spectral points `x` of `H` and
`y` of `K` by the Fourier integral of `W` at `x - y`.  If that integral is `-i / ω` for `γ ≤ |ω|`,
the average inverts `X ↦ H X - X K` up to `-i` on blocks separated by `γ`.

* `LatticeDynamics.smearedPair_cfc_mul_mul_cfc`: the expansion in spectral blocks.
* `LatticeDynamics.smearedPair_sylvester`: the solution of the Sylvester equation.
* `LatticeDynamics.smearedPair_eq_of_separated`: independence of the weight on separated blocks.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- The average of the two-sided evolution `e^{itH} a e^{-itK}`. -/
noncomputable def smearedPair (W : ℝ → ℝ) (H K a : A) : A :=
  ∫ t, W t • (star (expPropagator H t) * a * expPropagator K t)

/-- On the diagonal the two-sided average is the averaged Heisenberg evolution. -/
theorem smearedPair_self (W : ℝ → ℝ) {H : A} (hH : IsSelfAdjoint H) (a : A) :
    smearedPair W H H a = smearedEvolution W H a := by
  simp only [smearedPair, smearedEvolution, heisenberg_eq_conj hH]

/-- The two-sided evolution does not increase the norm. -/
theorem norm_pair_evolution_le {H K : A} (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (t : ℝ)
    (a : A) : ‖star (expPropagator H t) * a * expPropagator K t‖ ≤ ‖a‖ := by
  calc ‖star (expPropagator H t) * a * expPropagator K t‖
      ≤ ‖star (expPropagator H t)‖ * ‖a‖ * ‖expPropagator K t‖ := norm_mul₃_le
    _ ≤ 1 * ‖a‖ * 1 := by
        gcongr
        · rw [norm_star]; exact norm_le_one_of_mem_unitary (expPropagator_mem_unitary hH t)
        · exact norm_le_one_of_mem_unitary (expPropagator_mem_unitary hK t)
    _ = ‖a‖ := by ring

/-- The propagator depends continuously on the Hamiltonian and the time. -/
theorem continuous_expPropagator {α : Type*} [TopologicalSpace α] {H : α → A} {t : α → ℝ}
    (hH : Continuous H) (ht : Continuous t) :
    Continuous fun x => expPropagator (H x) (t x) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact NormedSpace.exp_continuous.comp
    (((continuous_const.mul (Complex.continuous_ofReal.comp ht)).smul hH).neg)

/-- The weighted two-sided evolution is integrable in time. -/
theorem integrable_pair_evolution {W : ℝ → ℝ} (hW : Integrable W) {H K : A} (hH : IsSelfAdjoint H)
    (hK : IsSelfAdjoint K) (a : A) :
    Integrable fun t => W t • (star (expPropagator H t) * a * expPropagator K t) :=
  hW.smul_bdd ‖a‖ ((((continuous_expPropagator continuous_const continuous_id).star.mul
    continuous_const).mul (continuous_expPropagator continuous_const
      continuous_id)).aestronglyMeasurable) (.of_forall fun t => norm_pair_evolution_le hH hK t a)

/-- The two-sided average is bounded by the integral of the weight. -/
theorem norm_smearedPair_le {W : ℝ → ℝ} (hW : Integrable W) {H K : A} (hH : IsSelfAdjoint H)
    (hK : IsSelfAdjoint K) (a : A) : ‖smearedPair W H K a‖ ≤ (∫ t, |W t|) * ‖a‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hW.norm).mul_const _) (.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pair_evolution_le hH hK t a) (norm_nonneg _)

/-- The two-sided average is continuous along self-adjoint Hamiltonians. -/
theorem tendsto_smearedPair {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {W : ℝ → ℝ}
    (hW : Integrable W) {H K a : α → A} {H₀ K₀ a₀ : A} (hHsa : ∀ᶠ x in l, IsSelfAdjoint (H x))
    (hKsa : ∀ᶠ x in l, IsSelfAdjoint (K x)) (hH : Tendsto H l (𝓝 H₀)) (hK : Tendsto K l (𝓝 K₀))
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun x => smearedPair W (H x) (K x) (a x)) l (𝓝 (smearedPair W H₀ K₀ a₀)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |W t| * (‖a₀‖ + 1)) ?_ ?_
    ((hW.norm).mul_const _) (.of_forall fun t => ?_)
  · filter_upwards [hHsa, hKsa] with x h h'
    exact (integrable_pair_evolution hW h h' (a x)).aestronglyMeasurable
  · filter_upwards [hHsa, hKsa, ha.norm.eventually (eventually_le_nhds (lt_add_one ‖a₀‖))]
      with x h h' hx
    refine .of_forall fun t => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_pair_evolution_le h h' t _).trans hx) (norm_nonneg _)
  · have hc : Continuous fun B : A => expPropagator B t :=
      continuous_expPropagator continuous_id continuous_const
    exact ((((hc.tendsto H₀).comp hH).star.mul ha).mul ((hc.tendsto K₀).comp hK)).const_smul (W t)

/-- The spectral projection of `H` at a point. -/
noncomputable def pointProjection (H : A) (x : ℝ) : A :=
  cfc (fun y : ℝ => if y = x then (1 : ℝ) else 0) H

/-- For finite spectrum the functional calculus is the sum over the spectral projections. -/
theorem cfc_eq_sum_pointProjection {H : A} (hfin : (spectrum ℝ H).Finite) (f : ℝ → ℝ) :
    cfc f H = ∑ x ∈ hfin.toFinset, f x • pointProjection H x := by
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ H) := fun g => hfin.continuousOn g
  calc cfc f H = cfc (∑ x ∈ hfin.toFinset, fun y => f x * if y = x then (1 : ℝ) else 0) H := by
        refine cfc_congr fun y hy => ?_
        simp [hy]
    _ = ∑ x ∈ hfin.toFinset, f x • pointProjection H x := by
        rw [cfc_sum _ H _ fun x _ => hc _]
        exact Finset.sum_congr rfl fun x _ => cfc_const_mul (f x) _ H (hc _)

/-- A spectral projection carries `H` to the value of the point. -/
theorem mul_pointProjection {H : A} (hH : IsSelfAdjoint H) (hfin : (spectrum ℝ H).Finite) (x : ℝ) :
    H * pointProjection H x = (x : ℂ) • pointProjection H x := by
  conv_lhs => arg 1; rw [← cfc_id ℝ H hH]
  rw [pointProjection, ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _),
    Complex.coe_smul, ← cfc_const_mul x _ H (hfin.continuousOn _)]
  refine cfc_congr fun y _ => ?_
  by_cases h : y = x <;> simp [h]

/-- An exponential acts on a spectral projection by the exponential of the value of the point. -/
theorem exp_smul_mul_pointProjection {H : A} (hH : IsSelfAdjoint H)
    (hfin : (spectrum ℝ H).Finite) (z : ℂ) (x : ℝ) :
    NormedSpace.exp (z • H) * pointProjection H x = Complex.exp (z * x) • pointProjection H x := by
  have hpow : ∀ n : ℕ, (z • H) ^ n * pointProjection H x = (z * x) ^ n • pointProjection H x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, smul_mul_assoc, mul_pointProjection hH hfin, smul_smul,
        mul_smul_comm, ih, smul_smul, pow_succ']
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • H)).tsum_mul_right,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z * (x : ℂ))).tsum_smul_const]
  exact tsum_congr fun n => by rw [smul_mul_assoc, hpow, smul_smul, smul_eq_mul]

/-- A spectral projection absorbs an exponential from the right. -/
theorem pointProjection_mul_exp_smul {H : A} (hH : IsSelfAdjoint H)
    (hfin : (spectrum ℝ H).Finite) (z : ℂ) (x : ℝ) :
    pointProjection H x * NormedSpace.exp (z • H) = Complex.exp (z * x) • pointProjection H x := by
  rw [← exp_smul_mul_pointProjection hH hfin z x]
  exact (((Commute.refl H).cfc_real _).smul_right z).exp_right.eq

/-- The two-sided average multiplies each spectral block by the Fourier integral of the weight. -/
theorem smearedPair_cfc_mul_mul_cfc {W : ℝ → ℝ} (hW : Integrable W) {H K : A}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (hHf : (spectrum ℝ H).Finite)
    (hKf : (spectrum ℝ K).Finite) (f g : ℝ → ℝ) (a : A) :
    smearedPair W H K (cfc f H * a * cfc g K) = ∑ x ∈ hHf.toFinset, ∑ y ∈ hKf.toFinset,
      ((f x * g y : ℝ) * ∫ t, (W t : ℂ) * Complex.exp (((x - y) * t : ℝ) * Complex.I)) •
        (pointProjection H x * a * pointProjection K y) := by
  have hblock : ∀ (t x y : ℝ), star (expPropagator H t) *
      (pointProjection H x * a * pointProjection K y) * expPropagator K t =
      Complex.exp (((x - y) * t : ℝ) * Complex.I) •
        (pointProjection H x * a * pointProjection K y) := by
    intro t x y
    rw [star_expPropagator hH, expPropagator, ← neg_smul]
    calc NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
          (pointProjection H x * a * pointProjection K y) *
          NormedSpace.exp ((-(Complex.I * (t : ℂ))) • K)
        = (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * pointProjection H x) * a *
          (pointProjection K y * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • K)) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [exp_smul_mul_pointProjection hH hHf, pointProjection_mul_exp_smul hK hKf,
            smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hint : ∀ x y : ℝ, Integrable fun t =>
      ((f x * g y : ℝ) * ((W t : ℂ) * Complex.exp (((x - y) * t : ℝ) * Complex.I))) •
        (pointProjection H x * a * pointProjection K y) := by
    intro x y
    refine Integrable.smul_const (Integrable.const_mul ?_ _) _
    refine hW.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hsum : ∀ t, W t • (star (expPropagator H t) * (cfc f H * a * cfc g K) * expPropagator K t) =
      ∑ x ∈ hHf.toFinset, ∑ y ∈ hKf.toFinset,
        ((f x * g y : ℝ) * ((W t : ℂ) * Complex.exp (((x - y) * t : ℝ) * Complex.I))) •
          (pointProjection H x * a * pointProjection K y) := by
    intro t
    rw [cfc_eq_sum_pointProjection hHf f, cfc_eq_sum_pointProjection hKf g]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [← Complex.coe_smul, smul_mul_assoc, mul_smul_comm, hblock, smul_smul]
    congr 1
    push_cast
    ring
  simp only [smearedPair, hsum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint x y]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_smul_const, integral_const_mul]

/-- If the Fourier integral of the weight is `-i / ω` for `γ ≤ |ω|`, the two-sided average solves
the Sylvester equation on blocks separated by `γ`. -/
theorem smearedPair_sylvester {W : ℝ → ℝ} (hW : Integrable W) {γ : ℝ} (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    {H K : A} (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (hHf : (spectrum ℝ H).Finite)
    (hKf : (spectrum ℝ K).Finite) (f g : ℝ → ℝ)
    (hsep : ∀ x ∈ spectrum ℝ H, ∀ y ∈ spectrum ℝ K, f x * g y ≠ 0 → γ ≤ |x - y|) (a : A) :
    smearedPair W H K (H * (cfc f H * a * cfc g K) - cfc f H * a * cfc g K * K) =
      -(Complex.I • (cfc f H * a * cfc g K)) := by
  have h1 : H * cfc f H = cfc (fun x => x * f x) H := by
    rw [cfc_mul _ _ H (continuousOn_id' _) (hHf.continuousOn _), cfc_id' ℝ H hH]
  have h2 : cfc g K * K = cfc (fun y => g y * y) K := by
    rw [cfc_mul _ _ K (hKf.continuousOn _) (continuousOn_id' _), cfc_id' ℝ K hK]
  rw [show H * (cfc f H * a * cfc g K) - cfc f H * a * cfc g K * K =
    H * cfc f H * a * cfc g K - cfc f H * a * (cfc g K * K) by simp only [mul_assoc], h1, h2]
  have hsub : ∀ b c : A, smearedPair W H K (b - c) =
      smearedPair W H K b - smearedPair W H K c := fun b c => by
    simp only [smearedPair, mul_sub, sub_mul, smul_sub]
    exact integral_sub (integrable_pair_evolution hW hH hK b) (integrable_pair_evolution hW hH hK c)
  rw [hsub, smearedPair_cfc_mul_mul_cfc hW hH hK hHf hKf,
    smearedPair_cfc_mul_mul_cfc hW hH hK hHf hKf, ← Finset.sum_sub_distrib,
    cfc_eq_sum_pointProjection hHf f, cfc_eq_sum_pointProjection hKf g]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [← Complex.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  by_cases h : f x * g y = 0
  · rcases mul_eq_zero.1 h with h | h <;> simp [h]
  · have hγ' := hsep x ((Finite.mem_toFinset hHf).1 hx) y ((Finite.mem_toFinset hKf).1 hy) h
    have hne : ((x : ℂ) - (y : ℂ)) ≠ 0 := by
      have : x - y ≠ 0 := fun h0 => by rw [h0, abs_zero] at hγ'; linarith
      exact_mod_cast this
    rw [hF _ hγ']
    push_cast
    field_simp
    ring

/-- On blocks separated by `γ` the two-sided average depends only on the Fourier integrals of the
weight at `γ ≤ |ω|`. -/
theorem smearedPair_eq_of_separated {W W' : ℝ → ℝ} (hW : Integrable W) (hW' : Integrable W')
    {γ : ℝ} (hF : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) =
      ∫ t, (W' t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I))
    {H K : A} (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (hHf : (spectrum ℝ H).Finite)
    (hKf : (spectrum ℝ K).Finite) (f g : ℝ → ℝ)
    (hsep : ∀ x ∈ spectrum ℝ H, ∀ y ∈ spectrum ℝ K, f x * g y ≠ 0 → γ ≤ |x - y|) (a : A) :
    smearedPair W H K (cfc f H * a * cfc g K) = smearedPair W' H K (cfc f H * a * cfc g K) := by
  rw [smearedPair_cfc_mul_mul_cfc hW hH hK hHf hKf, smearedPair_cfc_mul_mul_cfc hW' hH hK hHf hKf]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  by_cases h : f x * g y = 0
  · rw [h]; simp
  · rw [hF _ (hsep x ((Finite.mem_toFinset hHf).1 hx) y ((Finite.mem_toFinset hKf).1 hy) h)]

/-- The functional calculi of the two Hamiltonians pass through the two-sided average. -/
theorem smearedPair_cfc_factor {W : ℝ → ℝ} (hW : Integrable W) {H K : A} (hH : IsSelfAdjoint H)
    (hK : IsSelfAdjoint K) (f g : ℝ → ℝ) (a : A) :
    smearedPair W H K (cfc f H * a * cfc g K) = cfc f H * smearedPair W H K a * cfc g K := by
  let L : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A (cfc f H)).comp
    ((ContinuousLinearMap.mul ℝ A).flip (cfc g K))
  have hL : ∀ b, L b = cfc f H * b * cfc g K := fun b => by simp [L, mul_assoc]
  rw [← hL (smearedPair W H K a)]
  rw [smearedPair, smearedPair, ← L.integral_comp_comm (integrable_pair_evolution hW hH hK a)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : Commute (cfc f H) (star (expPropagator H t)) := by
    rw [star_expPropagator hH]
    exact (((Commute.refl H).cfc_real f).smul_right _).exp_right
  have h2 : Commute (cfc g K) (expPropagator K t) :=
    (((Commute.refl K).cfc_real g).smul_right _).neg_right.exp_right
  simp only [hL, mul_smul_comm, smul_mul_assoc]
  refine congrArg (fun b : A => W t • b) ?_
  calc star (expPropagator H t) * (cfc f H * a * cfc g K) * expPropagator K t
      = star (expPropagator H t) * cfc f H * a * (cfc g K * expPropagator K t) := by
        simp only [mul_assoc]
    _ = _ := by rw [← h1.eq, h2.eq]; simp only [mul_assoc]

end LatticeDynamics
