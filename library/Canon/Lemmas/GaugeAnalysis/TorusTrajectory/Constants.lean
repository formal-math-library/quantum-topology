/-
The constant parts of the solutions along the diagonal.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Energy

/-!
# Constant parts

At a diagonal connection the Hessian keeps the constant fields.  There the function and the skew
part of the form form three planes, the symmetric part off the diagonal and the traceless diagonal
have negative multipliers, and the trace has the multiplier `deriv rate`.  So a decaying solution
of the linearised equation along the diagonal path has the constant part of a multiple of the
velocity, the adjoint equation none, and the ends are non-degenerate.

## Main results

* `GaugeAnalysis.TorusTrajectory.isMeanZero_of_decaying`: the constant parts vanish.
* `GaugeAnalysis.TorusTrajectory.injective_hessianEnd_diag`: the ends.
* `GaugeAnalysis.TorusTrajectory.isNondegenerate_diagForm`: non-degeneracy.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open MeasureTheory Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed
open FarTopology.InstantonClosed
open SingularInstanton (imUnit re_imUnit norm_imUnit)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The unit `i` in the slot `k`. -/
def unitAt (k : Fin 4) (i : Fin 3) : imaginaryValues :=
  ⟨WithLp.toLp 2 (Pi.single k (imUnit i)), fun l => by
    by_cases h : l = k <;> simp [h, re_imUnit]⟩

/-- The skew vector dual to `i`. -/
def skewVec (i : Fin 3) : imaginaryValues :=
  unitAt (i + 1).succ (i + 2) - unitAt (i + 2).succ (i + 1)

/-- The symmetric vector off the diagonal dual to `i`. -/
def symVec (i : Fin 3) : imaginaryValues :=
  unitAt (i + 1).succ (i + 2) + unitAt (i + 2).succ (i + 1)

/-- A traceless diagonal vector. -/
def diffVec (i : Fin 3) : imaginaryValues := unitAt i.succ i - unitAt (i + 1).succ (i + 1)

/-- The trace vector, the direction of the diagonal. -/
def traceVec : imaginaryValues := ∑ i, unitAt i.succ i

/-- A functional that kills the test vectors kills all. -/
theorem linearMap_eq_zero {m : imaginaryValues →ₗ[ℝ] ℝ}
    (h0 : ∀ i, m (unitAt 0 i) = 0) (ha : ∀ i, m (skewVec i) = 0) (hs : ∀ i, m (symVec i) = 0)
    (hd : ∀ i, m (diffVec i) = 0) (ht : m traceVec = 0) : m = 0 := by
  have hu : ∀ k i, m (unitAt k i) = 0 := fun k i => by
    refine Fin.cases (h0 i) (fun a => ?_) k
    have a0 := ha 0
    have a1 := ha 1
    have a2 := ha 2
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    have d0 := hd 0
    have d1 := hd 1
    simp only [skewVec, symVec, diffVec, traceVec, map_sub, map_add, Fin.sum_univ_three,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      at a0 a1 a2 s0 s1 s2 d0 d1 ht
    fin_cases a <;> fin_cases i <;> simp_all <;> linarith
  refine LinearMap.ext fun p => ?_
  have hp : p = ∑ k : Fin 4, ((p.1 k).imI • unitAt k 0 + (p.1 k).imJ • unitAt k 1 +
      (p.1 k).imK • unitAt k 2) := by
    refine Subtype.ext (PiLp.ext fun l => ?_)
    fin_cases l <;> ext <;>
      simp [Fin.sum_univ_four, unitAt, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK,
        p.2 0, p.2 1, p.2 2, p.2 3]
  rw [hp]
  simp [hu]

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- **The Hessian on constant fields.** -/
theorem toPair_hessianEnd_constField (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (p : imaginaryValues) :
    toPair (hessianEnd P π (isConnection_diagForm s) (constField p)) =
      (fun _ => -∑ a, ⁅s • imUnit a, p.1 a.succ⁆,
        fun a _ => ⁅s • imUnit a, p.1 0⁆ +
          (⁅s • imUnit (a + 1), p.1 (a + 2).succ⁆ - ⁅s • imUnit (a + 2), p.1 (a + 1).succ⁆) +
          (((3 / 16 - 6 * s - slope s / s) * ⟪imUnit a, p.1 a.succ⟫) • imUnit a +
            (slope s / s) • p.1 a.succ)) := by
  have hb : IsConnection (fun a (_ : FlatTorus 3) => p.1 a.succ) :=
    fun a => ⟨contMDiff_const, fun _ => p.2 _⟩
  have hg : P.gradientDeriv π (diagForm s) (fun a _ => p.1 a.succ) = fun a _ =>
      ((3 / 16 - 6 * s - slope s / s) * ⟪imUnit a, p.1 a.succ⟫) • imUnit a +
        (slope s / s) • p.1 a.succ := funext fun a => funext fun x => by
    rw [gradientDeriv_eq h (isConnection_diagForm s) hb]
    exact (hasDerivAt_axisHolonomy_field_const (isConnection_diagForm s) hb a (re_imUnit a)
      (norm_imUnit a) hs (fun _ => rfl) (fun _ => rfl) (p.2 _) x).deriv
  rw [toPair_hessianEnd, toPair_constField, hessian, hg]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [extendedHessian, covAdjoint, torusModel_deriv_const, torusModel_frameDivergence,
      diagForm]
  · simp [extendedHessian, covDeriv, starCovCurl, torusModel_deriv_const,
      torusModel_structureFunction, diagForm]

/-- The first multiplier. -/
theorem slope_div_self {s : ℝ} (hs : s ≠ 0) : slope s / s = rate s / s - 2 * s := by
  rw [slope]
  field_simp

/-- The function directions. -/
theorem hessianEnd_unit (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (i : Fin 3) :
    hessianEnd P π (isConnection_diagForm s) (constField (unitAt 0 i)) =
      constField ((-2 * s) • skewVec i) := by
  have hg : slope s / s = rate s / s - 2 * s := slope_div_self (by linarith [hs.1])
  refine toPair_injective ((toPair_hessianEnd_constField h hs _).trans ?_)
  rw [toPair_constField, hg]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  all_goals fin_cases i
  all_goals first | (fin_cases a) | skip
  all_goals
    ext <;>
      simp [unitAt, skewVec, Ring.lie_def,
        imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- The skew directions. -/
theorem hessianEnd_skewVec (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (i : Fin 3) :
    hessianEnd P π (isConnection_diagForm s) (constField (skewVec i)) =
      constField ((-4 * s) • unitAt 0 i + (rate s / s) • skewVec i) := by
  have hg : slope s / s = rate s / s - 2 * s := slope_div_self (by linarith [hs.1])
  refine toPair_injective ((toPair_hessianEnd_constField h hs _).trans ?_)
  rw [toPair_constField, hg]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  all_goals fin_cases i
  all_goals first | (fin_cases a) | skip
  all_goals
    ext <;>
      simp [unitAt, skewVec, Fin.sum_univ_three, Ring.lie_def,
        Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- The symmetric directions. -/
theorem hessianEnd_symVec (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (i : Fin 3) :
    hessianEnd P π (isConnection_diagForm s) (constField (symVec i)) =
      constField ((rate s / s - 4 * s) • symVec i) := by
  have hg : slope s / s = rate s / s - 2 * s := slope_div_self (by linarith [hs.1])
  refine toPair_injective ((toPair_hessianEnd_constField h hs _).trans ?_)
  rw [toPair_constField, hg]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  all_goals fin_cases i
  all_goals first | (fin_cases a) | skip
  all_goals
    ext <;>
      simp [unitAt, symVec, Fin.sum_univ_three, Ring.lie_def,
        Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- The traceless diagonal directions. -/
theorem hessianEnd_diffVec (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (i : Fin 3) :
    hessianEnd P π (isConnection_diagForm s) (constField (diffVec i)) =
      constField ((3 / 16 - 8 * s) • diffVec i) := by
  have hg : slope s / s = rate s / s - 2 * s := slope_div_self (by linarith [hs.1])
  refine toPair_injective ((toPair_hessianEnd_constField h hs _).trans ?_)
  rw [toPair_constField, hg]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  all_goals fin_cases i
  all_goals first | (fin_cases a) | skip
  all_goals
    ext <;>
      simp [unitAt, diffVec, Fin.sum_univ_three, Ring.lie_def,
        norm_imUnit, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- The direction of the diagonal. -/
theorem hessianEnd_traceVec (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    hessianEnd P π (isConnection_diagForm s) (constField traceVec) =
      constField ((3 / 16 - 2 * s) • traceVec) := by
  have hg : slope s / s = rate s / s - 2 * s := slope_div_self (by linarith [hs.1])
  refine toPair_injective ((toPair_hessianEnd_constField h hs _).trans ?_)
  rw [toPair_constField, hg]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  all_goals first | (fin_cases a) | skip
  all_goals
    ext <;>
      simp [unitAt, traceVec, Fin.sum_univ_three, Ring.lie_def,
        norm_imUnit, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- A function without negative derivative which tends to zero at both ends. -/
theorem eq_zero_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hpos : ∀ t, 0 ≤ f' t) (hlim : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → Tendsto f l (𝓝 0))
    (t : ℝ) : f t = 0 ∧ f' t = 0 := by
  have hmono := monotone_of_hasDerivAt_nonneg hd hpos
  have h0 : ∀ t, f t = 0 := fun t => le_antisymm
    (ge_of_tendsto (hlim atTop (.inr rfl)) (eventually_atTop.2 ⟨t, fun r hr => hmono hr⟩))
    (le_of_tendsto (hlim atBot (.inl rfl)) (eventually_atBot.2 ⟨t, fun r hr => hmono hr⟩))
  exact ⟨h0 t, (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall h0))⟩

/-- The speed over the size is small. -/
theorem rate_div_mem {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    rate s / s ∈ Icc 0 (1 / 64 : ℝ) := by
  have hs0 : 0 < s := by linarith [hs.1]
  refine ⟨div_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])) hs0.le,
    (div_le_iff₀ hs0).2 ?_⟩
  simp only [rate]
  nlinarith [sq_nonneg (s - 3 / 32), hs.1]

/-- **The constant part of a decaying solution vanishes**, where for the linearised equation the
trace part does at the time zero. -/
theorem isMeanZero_of_decaying (h : IsAxisPerturbation P π) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {w : ℝ → PairFields torusModel} (hw : IsSmoothPairPath fun t => toPair (w t))
    (hd : ∀ t, timeDeriv (fun t => toPair (w t)) t =
      toPair (σ • hessianEnd P π (isConnection_diagForm (diagProfile t)) (w t)))
    (hlim : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → Tendsto (fun t => ‖w t‖) l (𝓝 0))
    (h0 : σ = 1 → ⟪constField traceVec, w 0⟫ = 0) (t : ℝ) : IsMeanZero (w t) := by
  set m : imaginaryValues → ℝ → ℝ := fun p t => ⟪constField p, w t⟫
  have hadd : ∀ p q t, m (p + q) t = m p t + m q t := fun p q t => by
    simp [m, inner_add_left]
  have hsmul : ∀ (c : ℝ) p t, m (c • p) t = c * m p t := fun c p t => by
    simp [m, real_inner_smul_left]
  have hs : ∀ t, diagProfile t ∈ Icc (1 / 16 : ℝ) (1 / 8) :=
    fun t => ⟨(diagProfile_mem t).1.le, (diagProfile_mem t).2.le⟩
  have hm : ∀ p q t, hessianEnd P π (isConnection_diagForm (diagProfile t)) (constField p) =
      constField q → HasDerivAt (m p) (σ * m q t) t := fun p q t hpq => by
    refine (hasDerivAt_inner_path (v := fun _ => constField p) (v' := fun _ => 0)
      ⟨(isSmoothPair_toPair (constField p)).1.comp contMDiff_snd,
        fun a => ((isSmoothPair_toPair (constField p)).2.2 a).1.comp contMDiff_snd⟩
      (fun _ => ?_) hw hd t).congr_deriv ?_
    · rw [map_zero]
      exact Prod.ext (funext fun _ => deriv_const _ _)
        (funext fun _ => funext fun _ => deriv_const _ _)
    · rw [inner_zero_left, zero_add, real_inner_smul_right,
        ← (solvableOperator_hessianEnd P π (isConnection_diagForm _)).isSymmetric (constField p)
          (w t)]
      exact congrArg (fun z => σ * ⟪z, w t⟫) hpq
  have hml : ∀ p (l : Filter ℝ), l = atBot ∨ l = atTop → Tendsto (m p) l (𝓝 0) :=
    fun p l hl => squeeze_zero_norm (fun t => norm_inner_le_norm _ _)
      (by simpa using (hlim l hl).const_mul ‖constField p‖)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hplane : ∀ i t, m (unitAt 0 i) t = 0 ∧ m (skewVec i) t = 0 := fun i t => by
    obtain ⟨-, hz⟩ := eq_zero_of_deriv_nonneg
      (f := fun t => -σ * (m (unitAt 0 i) t * m (skewVec i) t))
      (f' := fun t => 2 * diagProfile t * m (skewVec i) t ^ 2 +
        4 * diagProfile t * m (unitAt 0 i) t ^ 2 -
        rate (diagProfile t) / diagProfile t * (m (unitAt 0 i) t * m (skewVec i) t))
      (fun t => by
        have hg := hessianEnd_unit h (hs t) i
        have ha := hessianEnd_skewVec h (hs t) i
        refine (((hm _ _ t hg).mul (hm _ _ t ha)).const_mul (-σ)).congr_deriv ?_
        simp only [hadd, hsmul]
        linear_combination (2 * diagProfile t * m (skewVec i) t ^ 2 +
          4 * diagProfile t * m (unitAt 0 i) t ^ 2 -
          rate (diagProfile t) / diagProfile t * (m (unitAt 0 i) t * m (skewVec i) t)) * hσ2)
      (fun t => by
        obtain ⟨h1, h2⟩ := rate_div_mem (hs t)
        nlinarith [sq_nonneg (m (unitAt 0 i) t - m (skewVec i) t),
          sq_nonneg (m (unitAt 0 i) t + m (skewVec i) t), (hs t).1])
      (fun l hl => by simpa using ((hml _ l hl).mul (hml _ l hl)).const_mul (-σ)) t
    obtain ⟨h1, h2⟩ := rate_div_mem (hs t)
    constructor <;> refine pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    all_goals
      nlinarith [sq_nonneg (m (unitAt 0 i) t - m (skewVec i) t),
        sq_nonneg (m (unitAt 0 i) t + m (skewVec i) t), (hs t).1,
        sq_nonneg (m (unitAt 0 i) t), sq_nonneg (m (skewVec i) t)]
  have hneg : ∀ p (c : ℝ → ℝ), (∀ t, c t < 0) → (∀ t,
      hessianEnd P π (isConnection_diagForm (diagProfile t)) (constField p) =
        constField (c t • p)) → ∀ t, m p t = 0 := fun p c hc hp t => by
    obtain ⟨-, hz⟩ := eq_zero_of_deriv_nonneg (f := fun t => -σ * m p t ^ 2)
      (f' := fun t => -2 * c t * m p t ^ 2)
      (fun t => by
        refine (((hm _ _ t (hp t)).pow 2).const_mul (-σ)).congr_deriv ?_
        simp only [hsmul]
        push_cast
        linear_combination (-2 * c t * m p t ^ 2) * hσ2)
      (fun t => mul_nonneg (by linarith [hc t]) (sq_nonneg _))
      (fun l hl => by simpa using ((hml _ l hl).pow 2).const_mul (-σ)) t
    simpa [(hc t).ne] using hz
  have htr : ∀ t, m traceVec t = 0 := by
    have hT := fun t => hm _ _ t (hessianEnd_traceVec h (hs t))
    have hR : ∀ t, HasDerivAt (fun t => rate (diagProfile t))
        ((3 / 16 - 2 * diagProfile t) * rate (diagProfile t)) t := fun t => by
      refine (((hasDerivAt_diagProfile t).sub_const _).mul
        ((hasDerivAt_diagProfile t).const_sub _)).congr_deriv ?_
      ring
    have hRne : ∀ t, rate (diagProfile t) ≠ 0 := fun t =>
      (mul_pos (sub_pos.2 (diagProfile_mem t).1) (sub_pos.2 (diagProfile_mem t).2)).ne'
    rcases hσ with rfl | rfl
    · have hq : ∀ t, HasDerivAt (fun t => m traceVec t / rate (diagProfile t)) 0 t := fun t => by
        refine ((hT t).div (hR t) (hRne t)).congr_deriv ?_
        simp only [hsmul]
        rw [div_eq_zero_iff]
        exact .inl (by ring)
      intro t
      have h1 := is_const_of_deriv_eq_zero (fun r => (hq r).differentiableAt)
        (fun r => (hq r).deriv) t 0
      simp only [show m traceVec 0 = 0 from h0 rfl, zero_div, div_eq_zero_iff] at h1
      exact h1.resolve_right (hRne t)
    · have hq : ∀ t, HasDerivAt (fun t => m traceVec t * rate (diagProfile t)) 0 t := fun t => by
        refine ((hT t).mul (hR t)).congr_deriv ?_
        simp only [hsmul]
        ring
      intro t
      have hl : Tendsto (fun t => m traceVec t * rate (diagProfile t)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun t => ?_)
          (tendsto_zero_iff_norm_tendsto_zero.1 (hml traceVec atTop (.inr rfl)))
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, rate, abs_mul]
        exact mul_le_one₀ (abs_le.2 ⟨by linarith [(hs t).1], by linarith [(hs t).2]⟩)
          (abs_nonneg _) (abs_le.2 ⟨by linarith [(hs t).2], by linarith [(hs t).1]⟩)
      have h1 := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun r =>
        is_const_of_deriv_eq_zero (fun r => (hq r).differentiableAt) (fun r => (hq r).deriv) t r)
      exact (mul_eq_zero.1 h1.symm).resolve_right (hRne t)
  intro p
  refine LinearMap.congr_fun (linearMap_eq_zero (m := (innerₛₗ ℝ (w t)).comp constField)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_) p |> fun h => by
      simpa [real_inner_comm] using h
  all_goals rw [LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm]
  · exact (hplane i t).1
  · exact (hplane i t).2
  · exact hneg _ (fun t => rate (diagProfile t) / diagProfile t - 4 * diagProfile t)
      (fun t => by linarith [(rate_div_mem (hs t)).2, (hs t).1])
      (fun t => hessianEnd_symVec h (hs t) i) t
  · exact hneg _ (fun t => 3 / 16 - 8 * diagProfile t) (fun t => by linarith [(hs t).1])
      (fun t => hessianEnd_diffVec h (hs t) i) t
  · exact htr t

/-- **The Hessian at the ends is injective.** -/
theorem injective_hessianEnd_diag (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s = 1 / 16 ∨ s = 1 / 8) :
    Function.Injective (hessianEnd P π (isConnection_diagForm s)) := by
  have hm : s ∈ Icc (1 / 16 : ℝ) (1 / 8) := by rcases hs with rfl | rfl <;> norm_num
  refine (injective_iff_map_eq_zero _).2 fun w hw => eq_zero_of_isMeanZero_kernel h hm ?_ hw
  set m : imaginaryValues →ₗ[ℝ] ℝ := (innerₛₗ ℝ w).comp constField with hmdef
  have hker : ∀ p q, hessianEnd P π (isConnection_diagForm s) (constField p) = constField q →
      m q = 0 := fun p q hpq => by
    rw [hmdef, LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm, ← hpq,
      (solvableOperator_hessianEnd P π (isConnection_diagForm s)).isSymmetric (constField p) w]
    exact (congrArg (⟪constField p, ·⟫) hw).trans (inner_zero_right _)
  have hne : ∀ c : ℝ, c ≠ 0 → ∀ p, m (c • p) = 0 → m p = 0 := fun c hc p hp => by
    simpa [hc] using hp
  have hr : rate s = 0 := by rcases hs with rfl | rfl <;> simp [rate]
  have hs0 : 0 < s := by linarith [hm.1]
  have key : m = 0 := linearMap_eq_zero
    (fun i => hne (-4 * s) (by simp [hs0.ne']) _
      (by simpa [hr] using hker _ _ (hessianEnd_skewVec h hm i)))
    (fun i => hne (-2 * s) (by simp [hs0.ne']) _ (hker _ _ (hessianEnd_unit h hm i)))
    (fun i => hne (-4 * s) (by simp [hs0.ne']) _
      (by simpa [hr] using hker _ _ (hessianEnd_symVec h hm i)))
    (fun i => hne _ (by linarith [hm.1]) _ (hker _ _ (hessianEnd_diffVec h hm i)))
    (hne _ (by rcases hs with rfl | rfl <;> norm_num) _ (hker _ _ (hessianEnd_traceVec h hm)))
  intro p
  rw [real_inner_comm]
  exact LinearMap.congr_fun key p

/-- **The ends are non-degenerate.** -/
theorem isNondegenerate_diagForm (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s = 1 / 16 ∨ s = 1 / 8) : IsNondegenerate P π (diagForm s) := fun u hu h0 => by
  have hw : hessianEnd P π (isConnection_diagForm s) (ofPair torusModel u hu) = 0 :=
    toPair_injective (by rw [toPair_hessianEnd, toPair_ofPair, h0, map_zero])
  obtain rfl : u = 0 := by
    rw [← toPair_ofPair (e := torusModel) u hu,
      injective_hessianEnd_diag h hs (hw.trans (map_zero _).symm), map_zero]
  refine ⟨rfl, funext fun a => funext fun x => ?_⟩
  simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
    Ring.lie_def]
  exact add_zero _

end GaugeAnalysis.TorusTrajectory

end
