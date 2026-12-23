/-
Invariant holomorphic sections at the cusps of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.HolomorphicCount
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Holomorphic sections at the cusps

At a cusp with coordinate `ξ` the solid torus `(t, w)` lies over the base by
`ξ = conj w ^ β e^(-i b t)`, and a section of the line with isotropy `n` that is invariant and
holomorphic is `‖ξ‖ ^ (n / β)` times a holomorphic `F`. Boundedness of the section allows `F` a
pole of order at most `⌊n / β⌋`, and with such a pole the section is smooth across `w = 0`.

* `Gauge.SeifertFlow.isBigO_norm_rpow_mul_iff`: boundedness against the order of the pole.
* `Gauge.SeifertFlow.exists_contDiffAt_conj_zpow_mul`: smoothness across the core.
* `Gauge.SeifertFlow.mem_poleSpace_iff_cusp`: the space of sections through the cusp coordinates
  `4 / z`, `4 z`, `4 (z - 1)`.
-/

open Filter Topology Asymptotics Bornology Module
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Gauge.SeifertFlow

/-- Near a cusp, `‖ξ‖ ^ (n / β) F` is bounded exactly if `F` has a pole of order at most the floor
of `n / β`. -/
theorem isBigO_norm_rpow_mul_iff {F : ℂ → ℂ} {n β : ℤ} (hβ : 0 < β)
    (hd : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F ξ) :
    (fun ξ => ((‖ξ‖ ^ ((n : ℝ) / β) : ℝ) : ℂ) * F ξ) =O[𝓝[≠] 0] (fun _ => (1 : ℂ)) ↔
      F =O[𝓝[≠] 0] fun ξ => ξ ^ (-(n / β)) := by
  have hfl : ⌊(n : ℝ) / β⌋ = n / β := by
    have hβR : (0 : ℝ) < β := Int.cast_pos.mpr hβ
    have h1 : ((β * (n / β) : ℤ) : ℝ) ≤ n := Int.cast_le.mpr (Int.mul_ediv_self_le hβ.ne')
    have h2 : (n : ℝ) < ((β * (n / β) + β : ℤ) : ℝ) :=
      Int.cast_lt.mpr (Int.lt_mul_ediv_self_add hβ)
    push_cast at h1 h2
    rw [Int.floor_eq_iff, le_div_iff₀ hβR, div_lt_iff₀ hβR]
    constructor <;> linarith
  have hne : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ξ ≠ 0 := eventually_nhdsWithin_of_forall fun ξ hξ => hξ
  constructor
  · intro h
    have h' : F =O[𝓝[≠] 0] fun ξ => ‖ξ - 0‖ ^ (-((n : ℝ) / β)) := by
      refine (h.norm_norm.mul (isBigO_refl (fun ξ : ℂ => ‖ξ‖ ^ (-((n : ℝ) / β))) _)).congr' ?_ ?_
        |>.of_norm_left
      · filter_upwards [hne] with ξ hξ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_right_comm,
          ← Real.rpow_add (norm_pos_iff.mpr hξ), add_neg_cancel, Real.rpow_zero, one_mul]
      · exact Eventually.of_forall fun ξ => by simp
    simpa [hfl] using isBigO_zpow_neg_floor hd h'
  · intro h
    refine ((isBigO_refl (fun ξ : ℂ => ((‖ξ‖ ^ ((n : ℝ) / β) : ℝ) : ℂ)) _).mul h).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [hne, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
      with ξ hξ hξ1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_zpow,
      ← Real.rpow_intCast, ← Real.rpow_add (norm_pos_iff.mpr hξ), norm_one, mul_one]
    refine Real.rpow_le_one (norm_nonneg ξ) (by simpa using hξ1) ?_
    push_cast
    linarith [hfl ▸ Int.floor_le ((n : ℝ) / β)]

/-- A pole of order at most the floor of `n / β` gives a section that is smooth across the core of
the solid torus. -/
theorem exists_contDiffAt_conj_zpow_mul {F : ℂ → ℂ} {n β : ℤ} (b t : ℝ) (hβ : 0 < β)
    (hd : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F ξ)
    (hF : F =O[𝓝[≠] 0] fun ξ => ξ ^ (-(n / β))) :
    ∃ S : ℝ × ℂ → ℂ, ContDiffAt ℝ ∞ S (t, 0) ∧ ∀ᶠ p in 𝓝 (t, 0), p.2 ≠ 0 →
      S p = conj p.2 ^ n *
        F (conj p.2 ^ β * Complex.exp (-(b * p.1 : ℝ) * Complex.I)) := by
  obtain ⟨G, hG, hGF⟩ := exists_differentiableAt_eventuallyEq hd (by simpa using hF)
  simp only [sub_zero] at hGF
  have hGa : AnalyticAt ℂ G 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hG.continuousAt
    filter_upwards [hd, eventually_eventually_nhdsWithin.mpr hGF, self_mem_nhdsWithin]
      with ξ hξ hξG hξ0
    rw [IsOpen.nhdsWithin_eq isOpen_compl_singleton hξ0] at hξG
    exact ((differentiableAt_zpow.mpr (Or.inl hξ0)).mul hξ).congr_of_eventuallyEq hξG
  obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hβ.le
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hβ.ne')
  let c : ℝ × ℂ → ℂ := fun p => Complex.exp (-(b * p.1 : ℝ) * Complex.I)
  let ξ : ℝ × ℂ → ℂ := fun p => conj p.2 ^ B * c p
  have hang : ∀ m : ℂ, ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      Complex.exp (m * ((b * p.1 : ℝ) * Complex.I)) :=
    fun m => (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const)).cexp
  have hc : ContDiff ℝ ∞ c := by
    simpa [c, neg_mul] using hang (-1)
  have hconj : ContDiff ℝ ∞ fun p : ℝ × ℂ => conj p.2 :=
    Complex.conjCLE.contDiff.comp contDiff_snd
  have hξ : ContDiff ℝ ∞ ξ := (hconj.pow B).mul hc
  have hB : B ≠ 0 := by simpa using hβ.ne'
  have hξ0 : ξ (t, 0) = 0 := by simp [ξ, hB]
  refine ⟨fun p => Complex.exp ((n / B : ℤ) * ((b * p.1 : ℝ) * Complex.I)) * conj p.2 ^ r *
    G (ξ p), ?_, ?_⟩
  · have hG' : ContDiffAt ℝ ∞ G (ξ (t, 0)) := by
      rw [hξ0]
      exact hGa.contDiffAt.restrict_scalars ℝ
    exact ((hang _).mul (hconj.pow r)).contDiffAt.mul (hG'.comp _ hξ.contDiffAt)
  · rw [eventually_nhdsWithin_iff] at hGF
    filter_upwards [(hξ.continuous.tendsto' (t, 0) 0 hξ0).eventually hGF] with p hp hp0
    have hw : conj p.2 ≠ 0 := by simpa using hp0
    have hξp : ξ p ≠ 0 := mul_ne_zero (pow_ne_zero _ hw) (Complex.exp_ne_zero _)
    simp only [zpow_natCast]
    change _ = conj p.2 ^ n * F (ξ p)
    rw [hp hξp, ← mul_assoc]
    congr 1
    simp only [ξ, c]
    rw [mul_zpow, ← zpow_natCast (conj p.2) r, ← zpow_natCast (conj p.2) B, ← zpow_mul,
      ← Complex.exp_int_mul]
    calc _ = conj p.2 ^ (r : ℤ) * conj p.2 ^ ((B : ℤ) * (n / B)) *
          (Complex.exp ((n / B : ℤ) * ((b * p.1 : ℝ) * Complex.I)) *
            Complex.exp ((n / B : ℤ) * (-(b * p.1 : ℝ) * Complex.I))) := by ring
      _ = conj p.2 ^ n := by
        rw [← Complex.exp_add, ← mul_add, ← add_mul, add_neg_cancel, zero_mul, mul_zero,
          Complex.exp_zero, mul_one, ← zpow_add₀ hw, ← hr, Int.emod_add_mul_ediv]

/-- The functions of `poleSpace` through the coordinates of the three cusps. -/
theorem mem_poleSpace_iff_cusp {k : Fin 3 → ℤ} {F : ℂ → ℂ} :
    F ∈ poleSpace (k 1) (k 2) (k 0) ↔
      DifferentiableOn ℂ F puncturedPlane ∧ F 0 = 0 ∧ F 1 = 0 ∧
        ∀ i, (fun ξ => F (![4 / ξ, ξ / 4, 1 + ξ / 4] i)) =O[𝓝[≠] 0] fun ξ => ξ ^ (-k i) := by
  have h4 : Tendsto (fun ξ : ℂ => 4 / ξ) (𝓝[≠] 0) (cobounded ℂ) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_mul_left_cobounded (by norm_num : (4 : ℂ) ≠ 0)).comp tendsto_inv₀_nhdsNE_zero
  have h4' : Tendsto (fun z : ℂ => 4 / z) (cobounded ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [div_eq_mul_inv] using
      (tendsto_inv₀_cobounded (α := ℂ)).const_mul 4, ?_⟩
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    exact div_ne_zero (by norm_num) fun h => by simp [h] at hz; linarith
  have hlin : ∀ c d : ℂ, d ≠ 0 → Tendsto (fun ξ : ℂ => c + ξ * d) (𝓝[≠] 0) (𝓝[≠] c) := fun c d hd =>
    tendsto_nhdsWithin_iff.mpr ⟨
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto'
        0 c (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ξ hξ => by simpa [hd] using hξ⟩
  have hback : ∀ c : ℂ, Tendsto (fun z : ℂ => 4 * (z - c)) (𝓝[≠] c) (𝓝[≠] 0) := fun c =>
    tendsto_nhdsWithin_iff.mpr ⟨
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto'
        c 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => by simpa [sub_eq_zero] using hz⟩
  have hscale : ∀ {l : Filter ℂ} {G u : ℂ → ℂ} {a : ℂ}, a ≠ 0 → ∀ m : ℤ,
      (G =O[l] fun z => (a * u z) ^ m) ↔ G =O[l] fun z => u z ^ m := fun ha m => by
    simp only [mul_zpow]
    exact isBigO_const_mul_right_iff (zpow_ne_zero m ha)
  have e0 : (fun ξ => F (4 / ξ)) =O[𝓝[≠] 0] (fun ξ => ξ ^ (-k 0)) ↔
      F =O[cobounded ℂ] fun z => z ^ k 0 := by
    rw [← hscale (show ((4 : ℂ)⁻¹) ≠ 0 by norm_num) (-k 0)]
    constructor
    · refine fun h => (h.comp_tendsto h4').congr' ?_ ?_ <;>
        filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz <;>
          have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
      · simp
      · simp [zpow_neg, div_eq_mul_inv, mul_zpow, zpow_ne_zero]
    · refine fun h => (h.comp_tendsto h4).congr (fun _ => rfl) fun ξ => ?_
      simp [div_eq_mul_inv, mul_zpow, zpow_neg, mul_comm]
  have efin : ∀ c : ℂ, ∀ m : ℤ, (fun ξ => F (c + ξ * (1 / 4))) =O[𝓝[≠] 0] (fun ξ => ξ ^ m) ↔
      F =O[𝓝[≠] c] fun z => (z - c) ^ m := fun c m => by
    rw [← hscale (show (4 : ℂ) ≠ 0 by norm_num) m (u := fun z => z - c)]
    constructor
    · refine fun h => (h.comp_tendsto (hback c)).congr (fun z => ?_) fun _ => rfl
      simp only [Function.comp_apply]
      ring_nf
    · refine fun h => (h.comp_tendsto (hlin c (1 / 4) (by norm_num))).congr (fun _ => rfl)
        fun ξ => ?_
      simp only [Function.comp_apply]
      ring_nf
  have e1 := efin 0 (-k 1)
  have e2 := efin 1 (-k 2)
  simp only [zero_add, sub_zero, mul_one_div] at e1 e2
  simp only [poleSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [e0, e1, e2]
  tauto

end Gauge.SeifertFlow
