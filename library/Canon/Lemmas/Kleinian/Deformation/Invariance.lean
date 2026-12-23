/-
Normalised solutions and Möbius transformations.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Canon.Lemmas.MeasurableRiemannMapping.ParameterSolution
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing
import Canon.Lemmas.MeasurableRiemannMapping.Subsequence
import Canon.Lemmas.MeasurableRiemannMapping.Uniqueness
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The pullback of a normalised solution

Smoothed coefficients give normalised smooth maps, and these and their pullbacks by a Möbius
transformation `g` converge along a subsequence to the normalised solutions of `μ` and of the
pullback of `μ`.  So the latter is `M ∘ f ∘ g` for a Möbius `M`; if `μ` is invariant under `g`
then `f ∘ g = M ∘ f`.

## Main results

* `Kleinian.Deformation.exists_moebius_of_weakSolutions`: the two solutions.
* `Kleinian.Deformation.exists_moebius_conj_of_invariant`: the invariant case.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann

namespace Kleinian.Deformation

variable {k : ℝ} {μ μ' p q : ℂ → ℂ}

/-- The pole of a transformation is a null set. -/
theorem ae_denom_ne_zero (g : SL(2, ℂ)) : ∀ᵐ z : ℂ, g 1 0 * z + g 1 1 ≠ 0 := by
  rw [ae_iff]
  refine (Set.Subsingleton.measure_zero ?_ _)
  intro a ha b hb
  simp only [ne_eq, not_not, mem_ofPred_eq] at ha hb
  by_cases hc : g 1 0 = 0
  · have hdet := det_entries g
    rw [hc, zero_mul, zero_add] at ha
    simp [hc, ha] at hdet
  · exact mul_left_cancel₀ hc (add_right_cancel (ha.trans hb.symm))

/-- Off the pole the map is inverted by that of the inverse. -/
theorem moebiusMap_inv_apply {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    g⁻¹ 1 0 * moebiusMap g z + g⁻¹ 1 1 ≠ 0 ∧ moebiusMap g⁻¹ (moebiusMap g z) = z := by
  have e := moebiusAtInfinity_inv_apply g (z : OnePoint ℂ)
  rw [moebiusAtInfinity_coe_of_ne h] at e
  have hd := denom_ne_zero_of_ne_infty (e.symm ▸ OnePoint.coe_ne_infty z)
  rw [moebiusAtInfinity_coe_of_ne hd] at e
  exact ⟨hd, OnePoint.coe_injective e⟩

/-- What holds almost everywhere holds at almost every image point. -/
theorem ae_comp_moebiusMap (g : SL(2, ℂ)) {P : ℂ → Prop} (h : ∀ᵐ w : ℂ, P w) :
    ∀ᵐ z : ℂ, P (moebiusMap g z) := by
  set N := {w : ℂ | ¬P w} ∩ {w | g⁻¹ 1 0 * w + g⁻¹ 1 1 ≠ 0}
  have hN : volume (moebiusMap g⁻¹ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (fun w hw => ((differentiableAt_moebiusMap hw.2).restrictScalars ℝ).differentiableWithinAt)
      (measure_mono_null inter_subset_left (ae_iff.1 h))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, ae_denom_ne_zero g] with z hz hd
  by_contra hP
  exact hz ⟨moebiusMap g z, ⟨hP, (moebiusMap_inv_apply hd).1⟩, (moebiusMap_inv_apply hd).2⟩

/-- The smoothed coefficients have smooth normalised solutions. -/
theorem exists_smoothed_solutions (h₁ : k < 1) (hμ : AEStronglyMeasurable μ)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) :
    ∃ e : ℕ → ℂ ≃ₜ ℂ, ∀ n, IsNormalised k (e n) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (e n) ∧
      ∀ z, wirtingerBar (e n) z = mollifyCutoff n μ z * wirtinger (e n) z := by
  have hloc := locallyIntegrable_of_ae_bound hμ hb
  choose F hF hbij hbel hae hfar using fun n : ℕ =>
    exists_smooth_principal_solution (μ := mollifyCutoff n μ) (R := (n : ℝ) + 2)
      (contDiff_mollifyCutoff hloc n) (norm_mollifyCutoff_le hb n) h₁
      fun z hz => mollifyCutoff_eq_zero hz.le
  choose e he heN heB using fun n =>
    exists_isNormalised ((hF n).of_le (by simp)) (hbij n) (fun z => (hbel n z).2)
      (fun z => (hbel n z).1) (norm_mollifyCutoff_le hb n)
  refine ⟨e, fun n => ⟨heN n, ?_, heB n⟩⟩
  rw [show (e n : ℂ → ℂ) = fun z => (F n z - F n 0) / (F n 1 - F n 0) from funext (he n)]
  exact ((hF n).sub contDiff_const).div_const _

/-- **The two solutions.** If `f` solves the equation of `μ` and `f'` that of its pullback by `g`,
both normalised, then `f' = M ∘ f ∘ g` on the sphere for a Möbius `M`. -/
theorem exists_moebius_of_weakSolutions (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : AEStronglyMeasurable μ)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (g : SL(2, ℂ)) (hμ' : μ' =ᵐ[volume] beltramiPullback g μ)
    (hμ'm : AEStronglyMeasurable μ') {f f' : ℂ ≃ₜ ℂ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hf : HasWeakWirtinger f p q) (hq : ∀ᵐ z, q z = μ z * p z) (hf'0 : f' 0 = 0) (hf'1 : f' 1 = 1)
    {p' q' : ℂ → ℂ} (hf' : HasWeakWirtinger f' p' q') (hq' : ∀ᵐ z, q' z = μ' z * p' z) :
    ∃ M : SL(2, ℂ), ∀ x, f'.onePointCongr x =
      moebiusAtInfinity M (f.onePointCongr (moebiusAtInfinity g x)) := by
  obtain ⟨e, he⟩ := exists_smoothed_solutions h₁ hμ hb
  have hloc := locallyIntegrable_of_ae_bound hμ hb
  set ν := fun n => mollifyCutoff n μ
  have hνk : ∀ n z, ‖ν n z‖ ≤ k := norm_mollifyCutoff_le hb
  choose e' M he' he's hext hbel' using fun n =>
    exists_isNormalised_pullback (ν := ν n) (R := (n : ℝ) + 2) h₀ (he n).1 (he n).2.1 (he n).2.2
      (hνk n) (fun z hz => mollifyCutoff_eq_zero hz.le) g
  have hνc : ∀ n, Continuous (beltramiPullback g (ν n)) := fun n => by
    have heq : beltramiPullback g (ν n) = fun z => wirtingerBar (e' n) z / wirtinger (e' n) z := by
      funext z
      rw [hbel' n z, mul_div_cancel_right₀ _ ((he' n).wirtinger_ne_zero z)]
    rw [heq]
    exact (he' n).continuous_wirtinger.2.div (he' n).continuous_wirtinger.1
      (he' n).wirtinger_ne_zero
  have hlim' : ∀ᵐ z, Tendsto (fun n => beltramiPullback g (ν n) z) atTop (𝓝 (μ' z)) := by
    filter_upwards [hμ', ae_comp_moebiusMap g (ae_tendsto_mollifyCutoff hloc)] with z hz hw
    rw [hz]
    exact hw.mul_const _
  have hb' : ∀ᵐ z, ‖μ' z‖ ≤ k := by
    filter_upwards [hμ', ae_comp_moebiusMap g hb] with z hz hw
    rw [hz]
    exact norm_beltramiPullback_le z h₀ hw
  -- common subsequence
  obtain ⟨h, φ, hφ, -, -, hconv⟩ :=
    exists_subseq_tendsto_homeomorph h₀ h₁ fun n => (he n).1
  obtain ⟨h', ψ, hψ, -, -, hconv'⟩ :=
    exists_subseq_tendsto_homeomorph h₀ h₁ fun n => he' (φ n)
  set σ := fun n => φ (ψ n)
  have hσ : Tendsto σ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hpt : ∀ z, Tendsto (fun n => e (σ n) z) atTop (𝓝 (h z)) := fun z =>
    ((hconv ‖z‖).1.tendsto_at (Metric.mem_closedBall.2 (dist_zero_right z).le)).comp
      hψ.tendsto_atTop
  have hpt' : ∀ z, Tendsto (fun n => e' (σ n) z) atTop (𝓝 (h' z)) := fun z =>
    (hconv' ‖z‖).1.tendsto_at (Metric.mem_closedBall.2 (dist_zero_right z).le)
  have hfh : f = h := eq_of_tendsto_symm h₀ h₁ hμ
    (μn := fun n => ν (σ n)) (fun n => (contDiff_mollifyCutoff hloc (σ n)).continuous)
    (fun n => hνk _) hb ((ae_tendsto_mollifyCutoff hloc).mono fun z hz => hz.comp hσ)
    (e := fun n => e (σ n)) (fun n => (he _).1) (fun n => (he _).2.1) (fun n => (he _).2.2)
    (fun w => ((hconv ‖w‖).2.tendsto_at (Metric.mem_closedBall.2 (dist_zero_right w).le)).comp
      hψ.tendsto_atTop) hf0 hf1 hf hq
  have hfh' : f' = h' := eq_of_tendsto_symm h₀ h₁ hμ'm
    (μn := fun n => beltramiPullback g (ν (σ n))) (fun n => hνc _)
    (fun n z => norm_beltramiPullback_le z h₀ (hνk _ _)) hb'
    (hlim'.mono fun z hz => hz.comp hσ)
    (e := fun n => e' (σ n)) (fun n => he' _) (fun n => he's _) (fun n => hbel' _)
    (fun w => (hconv' ‖w‖).2.tendsto_at (Metric.mem_closedBall.2 (dist_zero_right w).le))
    hf'0 hf'1 hf' hq'
  subst hfh hfh'
  -- the relations of the entries, scaled to unit length
  set P := {z : ℂ | g 1 0 * z + g 1 1 ≠ 0}
  set c : ℕ → Fin 2 → Fin 2 → ℂ := fun n i j => (M (σ n) : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hrel : ∀ n, ∀ z ∈ P, (c n 1 0 * e (σ n) (moebiusMap g z) + c n 1 1) * e' (σ n) z =
      c n 0 0 * e (σ n) (moebiusMap g z) + c n 0 1 := fun n z hz => by
    have hx := hext (σ n) (z : OnePoint ℂ)
    rw [onePointCongr_coe, moebiusAtInfinity_coe_of_ne hz, onePointCongr_coe] at hx
    have hd := denom_ne_zero_of_ne_infty (hx ▸ OnePoint.coe_ne_infty _)
    rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe, moebiusMap] at hx
    rw [hx, mul_div_assoc', mul_div_cancel_left₀ _ hd]
  have hc0 : ∀ n, 0 < ‖c n‖ := fun n => norm_pos_iff.2 fun h0 => by
    have hdet := det_entries (M (σ n))
    simp [c, funext_iff] at h0
    simp [h0] at hdet
  set d : ℕ → Fin 2 → Fin 2 → ℂ := fun n => ‖c n‖⁻¹ • c n
  have hd1 : ∀ n, ‖d n‖ = 1 := fun n => by
    simp only [d]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hc0 n).ne']
  obtain ⟨a, ha, τ, hτ, hlim⟩ := (isCompact_sphere (0 : Fin 2 → Fin 2 → ℂ) 1).tendsto_subseq
    fun n => mem_sphere_zero_iff_norm.2 (hd1 n)
  rw [tendsto_pi_nhds] at hlim
  have hent : ∀ i j, Tendsto (fun n => d (τ n) i j) atTop (𝓝 (a i j)) := fun i j =>
    (tendsto_pi_nhds.1 (hlim i)) j
  have hlimrel : ∀ z ∈ P, (a 1 0 * f (moebiusMap g z) + a 1 1) * f' z =
      a 0 0 * f (moebiusMap g z) + a 0 1 := fun z hz => by
    have hw := (hpt (moebiusMap g z)).comp hτ.tendsto_atTop
    have hv := (hpt' z).comp hτ.tendsto_atTop
    refine tendsto_nhds_unique ((((hent 1 0).mul hw).add (hent 1 1)).mul hv)
      ((((hent 0 0).mul hw).add (hent 0 1)).congr fun n => ?_)
    have hr := hrel (τ n) z hz
    simp only [d, Pi.smul_apply, real_smul, comp_apply]
    linear_combination (-((‖c (τ n)‖⁻¹ : ℝ) : ℂ)) * hr
  have hPinf : P.Infinite := by
    refine fun hfin => ?_
    have h2 : volume P = 0 := hfin.measure_zero _
    have h3 : ∀ᵐ z : ℂ, z ∈ P := ae_denom_ne_zero g
    have h4 : ∀ᵐ _z : ℂ, False := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, h3] with z h h' using h h'
    simp at h4
    exact NeZero.ne (volume : Measure ℂ) h4
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 ≠ 0 := by
    intro h0
    have hinj : InjOn (fun z => f (moebiusMap g z)) P := fun x hx y hy hxy => by
      rw [← (moebiusMap_inv_apply hx).2, f.injective hxy, (moebiusMap_inv_apply hy).2]
    obtain ⟨x, hx⟩ := hPinf.nonempty
    obtain ⟨y, hy, hxy⟩ := hPinf.exists_notMem_finite (finite_singleton x)
    obtain ⟨z, hz, hzxy⟩ := hPinf.exists_notMem_finite (toFinite {x, y})
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxy hzxy
    have hz0 : a 1 0 = 0 ∧ a 1 1 = 0 := by
      by_contra hne
      have key : ∀ u ∈ P, a 1 0 * f (moebiusMap g u) + a 1 1 ≠ 0 → ∀ v ∈ P,
          a 1 0 * f (moebiusMap g v) + a 1 1 ≠ 0 → u = v := by
        intro u hu hu0 v hv hv0
        refine f'.injective (mul_left_cancel₀ (mul_ne_zero hu0 hv0) ?_)
        linear_combination (a 1 0 * f (moebiusMap g v) + a 1 1) * hlimrel u hu -
          (a 1 0 * f (moebiusMap g u) + a 1 1) * hlimrel v hv +
          (f (moebiusMap g u) - f (moebiusMap g v)) * h0
      have two : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → a 1 0 * f (moebiusMap g u) + a 1 1 = 0 →
          a 1 0 * f (moebiusMap g v) + a 1 1 ≠ 0 := by
        intro u hu v hv huv hu0 hv0
        have h10 : a 1 0 = 0 := by
          have : a 1 0 * (f (moebiusMap g u) - f (moebiusMap g v)) = 0 := by
            linear_combination hu0 - hv0
          exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e => huv (hinj hu hv e))
        rw [h10, zero_mul, zero_add] at hu0
        exact hne ⟨h10, hu0⟩
      by_cases hx0 : a 1 0 * f (moebiusMap g x) + a 1 1 = 0
      · exact hzxy.2 (key z hz (two x hx z hz (Ne.symm hzxy.1) hx0) y hy
          (two x hx y hy (Ne.symm hxy) hx0))
      · by_cases hy0 : a 1 0 * f (moebiusMap g y) + a 1 1 = 0
        · exact hzxy.1 (key z hz (two y hy z hz (Ne.symm hzxy.2) hy0) x hx hx0)
        · exact hxy (key y hy hy0 x hx hx0)
    have e1 := hlimrel x hx
    have e2 := hlimrel y hy
    simp only [hz0.1, hz0.2, zero_mul, zero_add] at e1 e2
    have h00 : a 0 0 = 0 := by
      have : a 0 0 * (f (moebiusMap g x) - f (moebiusMap g y)) = 0 := by
        linear_combination e2 - e1
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e => hxy (hinj hy hx e.symm))
    rw [h00, zero_mul, zero_add] at e1
    have : a = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, ← e1, hz0]
    simp [this] at ha
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (a 0 0 * a 1 1 - a 0 1 * a 1 0)
  have hs0 : s ≠ 0 := fun e => hdet (by simp [hs, e])
  let N : SL(2, ℂ) := ⟨!![a 0 0 / s, a 0 1 / s; a 1 0 / s, a 1 1 / s], by
    rw [Matrix.det_fin_two_of]
    field_simp
    linear_combination hs⟩
  refine ⟨N, fun x => ?_⟩
  have hcont : Continuous fun x => moebiusAtInfinity N (f.onePointCongr (moebiusAtInfinity g x)) :=
    (((moebiusHomeomorph g).trans f.onePointCongr).trans (moebiusHomeomorph N)).continuous
  have hdense : Dense ((↑) '' P : Set (OnePoint ℂ)) := by
    refine OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe ?_
    exact Measure.dense_of_ae (μ := (volume : Measure ℂ)) (ae_denom_ne_zero g)
  refine congrFun (Continuous.ext_on hdense f'.onePointCongr.continuous hcont ?_) x
  rintro _ ⟨z, hz, rfl⟩
  have hr := hlimrel z hz
  have hden : a 1 0 * f (moebiusMap g z) + a 1 1 ≠ 0 := fun h0 => hdet <| by
    rw [h0, zero_mul] at hr
    linear_combination a 0 0 * h0 + a 1 0 * hr
  have hNd : N 1 0 * f (moebiusMap g z) + N 1 1 ≠ 0 := by
    have : N 1 0 * f (moebiusMap g z) + N 1 1 = (a 1 0 * f (moebiusMap g z) + a 1 1) / s := by
      simp [N]
      ring
    rw [this]
    exact div_ne_zero hden hs0
  beta_reduce
  rw [onePointCongr_coe, moebiusAtInfinity_coe_of_ne hz, onePointCongr_coe,
    moebiusAtInfinity_coe_of_ne hNd, OnePoint.coe_eq_coe]
  generalize f (moebiusMap g z) = w at hr hden ⊢
  simp [moebiusMap, N]
  field_simp
  rw [eq_comm, mul_comm w (a 1 0), div_eq_iff hden]
  linear_combination -hr

/-- **Invariant coefficients.** If `μ` is invariant under `g`, its normalised solution conjugates
`g` to a Möbius transformation. -/
theorem exists_moebius_conj_of_invariant (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : AEStronglyMeasurable μ)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (g : SL(2, ℂ)) (hinv : μ =ᵐ[volume] beltramiPullback g μ)
    {f : ℂ ≃ₜ ℂ} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : HasWeakWirtinger f p q)
    (hq : ∀ᵐ z, q z = μ z * p z) :
    ∃ M : SL(2, ℂ), ∀ x, f.onePointCongr (moebiusAtInfinity g x) =
      moebiusAtInfinity M (f.onePointCongr x) := by
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμ hb g hinv hμ hf0 hf1 hf hq hf0 hf1
    hf hq
  exact ⟨M⁻¹, fun x => by rw [hM x, moebiusAtInfinity_inv_apply]⟩

end Kleinian.Deformation
