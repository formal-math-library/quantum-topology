import Canon.Lemmas.FurtherTheory.Faithful.Hormander.ChartChange
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Identity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The formal adjoint of `∂̄`

A smooth field `W` of type `(1, 0)` with values in a power of a positive line bundle pairs with
`∂̄g` for a smooth section `g`. In the mean for a smooth measure this is the product of `g` with the
section `∂̄* W`, which in a chart is minus the divergence of `W`.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.adjSection`: the section `∂̄* W`.

## Main results

* `FurtherTheory.Faithful.PositiveLine.IsField.adjSection_mem`: the section is smooth.
* `FurtherTheory.Faithful.PositiveLine.IsField.integral_inner_adjSection`: it is the adjoint.
-/

open MeasureTheory Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P) (k : ℕ)

/-- A smooth section with compact support in a chart has a coefficient that is smooth everywhere. -/
theorem exists_eq_ofCoeff {g : P → ℂ} (hg : g ∈ L.smoothSections k) {x : M} {K : Set M}
    (hK : IsCompact K) (hKx : K ⊆ (L.chart x).source) (h0 : ∀ p, L.proj p ∉ K → g p = 0) :
    ∃ v : (Fin m → ℂ) → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ L.chart x '' K ∧ g = L.ofCoeff k x v := by
  classical
  set v : (Fin m → ℂ) → ℂ := (L.chart x).target.indicator (L.coeff k g x) with hv
  have hKc : IsCompact (L.chart x '' K) :=
    hK.image_of_continuousOn ((L.chart x).continuousOn.mono hKx)
  have hs : Function.support v ⊆ L.chart x '' K := fun z hz => by
    by_cases hzt : z ∈ (L.chart x).target
    · by_contra h
      refine hz ?_
      rw [hv, Set.indicator_of_mem hzt, coeff, h0, zero_div]
      rw [proj_lift]
      exact fun h' => h ⟨_, h', (L.chart x).right_inv hzt⟩
    · exact absurd (Set.indicator_of_notMem hzt _) hz
  have hts : tsupport v ⊆ L.chart x '' K := closure_minimal hs hKc.isClosed
  have hKt : L.chart x '' K ⊆ (L.chart x).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (L.chart x).map_source (hKx hp)
  refine ⟨v, contDiff_iff_contDiffAt.2 fun z => ?_, hKc.of_isClosed_subset isClosed_closure hts,
    hts, funext fun p => ?_⟩
  · by_cases hz : z ∈ (L.chart x).target
    · have hn := (L.chart x).open_target.mem_nhds hz
      refine ((hg.2 x).contDiffAt hn).congr_of_eventuallyEq ?_
      filter_upwards [hn] with w hw using Set.indicator_of_mem hw _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hKt (hts h)))
  · rw [ofCoeff]
    split_ifs with hp
    · rw [hg.1 x p hp, hv, Set.indicator_of_mem ((L.chart x).map_source hp)]
    · exact h0 p fun h => hp (hKx h)

/-- The section with a given coefficient vanishes where the coefficient does. -/
theorem ofCoeff_eq_zero (x : M) {v : (Fin m → ℂ) → ℂ} {p : P}
    (hp : L.proj p ∉ (L.chart x).symm '' tsupport v) : L.ofCoeff k x v p = 0 := by
  rw [ofCoeff]
  split_ifs with h
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hp ⟨_, h', (L.chart x).left_inv h⟩, zero_mul]
  · rfl

variable {L k} [MeasurableSpace M] [BorelSpace M]

/-- The inverse of a chart is measurable for the density of the measure. -/
theorem Density.aemeasurable_symm (ν : L.Density) (x : M) :
    AEMeasurable (L.chart x).symm ((volume.restrict (L.chart x).target).withDensity
      fun z => ENNReal.ofReal (Real.exp (ν.log x z))) :=
  ((L.chart x).continuousOn_symm.aemeasurable (L.chart x).open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The integral of a function that vanishes outside of a chart. -/
theorem Density.integral_eq (ν : L.Density) (x : M) {h : M → ℂ}
    (hm : AEStronglyMeasurable h (ν.measure.restrict (L.chart x).source))
    (h0 : ∀ p ∉ (L.chart x).source, h p = 0) :
    ∫ p, h p ∂ν.measure =
      ∫ z in (L.chart x).target, Real.exp (ν.log x z) * h ((L.chart x).symm z) := by
  have ht := (L.chart x).open_target.measurableSet
  have hlog : ContinuousOn (ν.log x) (L.chart x).target := (ν.contDiffOn_log x).continuousOn
  have hρ : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (ν.log x z)))
      (volume.restrict (L.chart x).target) :=
    ((Real.continuous_exp.comp_continuousOn hlog).aemeasurable ht).ennreal_ofReal
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  rw [ν.restrict_source x] at hm ⊢
  rw [integral_map (ν.aemeasurable_symm x) hm, integral_withDensity_eq_integral_toReal_smul₀ hρ
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pairing with `∂̄g` vanishes where `g` does. -/
theorem fieldInner_eq_zero (W : M → (Fin m → ℂ) → Fin m → ℂ) {g : P → ℂ} {p : M}
    (h : ∀ᶠ q in 𝓝 p, g (L.lift q) = 0) : L.fieldInner k W g p = 0 := by
  have hz : L.chart p p ∈ (L.chart p).target := (L.chart p).map_source (L.mem_source p)
  have h1 : L.coeff k g p =ᶠ[𝓝 (L.chart p p)] fun _ => 0 := by
    have hc := ((L.chart p).continuousOn_symm.continuousAt ((L.chart p).open_target.mem_nhds hz))
    rw [ContinuousAt, (L.chart p).left_inv (L.mem_source p)] at hc
    filter_upwards [hc.eventually h] with z hz
    rw [coeff, hz, zero_div]
  have h2 : ∀ a, dBar (Pi.single a 1) (L.coeff k g p) (L.chart p p) = 0 := fun a => by
    rw [dBar, wirtinger_congr h1]
    exact dBar_eq_zero (differentiableAt_const 0) _
  simp [fieldInner, h2]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pairing of a smooth field and `∂̄g` is continuous. -/
theorem IsField.continuous_fieldInner {W : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W)
    {g : P → ℂ} (hg : g ∈ L.smoothSections k) : Continuous (L.fieldInner k W g) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx := (L.chart x).open_source.mem_nhds (L.mem_source x)
  have hz := (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
  have h1 : ContinuousAt (fun z => (Real.exp (-(k * L.weight x z)) : ℂ) *
      ∑ a, W x z a * conj (dBar (Pi.single a 1) (L.coeff k g x) z)) (L.chart x x) := by
    refine ContinuousAt.mul ?_ (tendsto_finsetSum _ fun a _ => ?_)
    · exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul ((L.contDiffOn_weight x).contDiffAt hz).continuousAt).neg)
    · exact (contDiffAt_pi.1 ((hW.contDiffOn x).contDiffAt hz) a).continuousAt.mul
        (Complex.continuous_conj.continuousAt.comp
          (contDiffAt_wirtinger ((hg.2 x).contDiffAt hz) _ _).continuousAt)
  refine (h1.comp ((L.chart x).continuousAt (L.mem_source x))).congr ?_
  filter_upwards [hx] with p hp using (hW.fieldInner_eq hg hp).symm

/-- The coefficient in the chart at `x` of the section `∂̄* W`. -/
def adjCoeff (ν : L.Density) (k : ℕ) (W : M → (Fin m → ℂ) → Fin m → ℂ) (x : M)
    (z : Fin m → ℂ) : ℂ :=
  -weightedDiv (fun y => k * L.weight x y - ν.log x y) (W x) z

/-- The formal adjoint of `∂̄` in a chart. -/
theorem IsField.integral_fieldInner_ofCoeff [T2Space M] (ν : L.Density)
    {W : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W) (x : M) {v : (Fin m → ℂ) → ℂ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ (L.chart x).target) :
    ∫ p, L.fieldInner k W (L.ofCoeff k x v) p ∂ν.measure =
      ∫ z in (L.chart x).target, Real.exp (ν.log x z) * (Real.exp (-(k * L.weight x z)) *
        (adjCoeff ν k W x z * conj (v z))) := by
  have hg := L.ofCoeff_mem_smoothSections k x hv hc hs
  set ψ : (Fin m → ℂ) → ℝ := fun y => k * L.weight x y - ν.log x y with hψ
  have hexp : ∀ z, (Real.exp (ν.log x z) : ℂ) * Real.exp (-(k * L.weight x z)) =
      Real.exp (-ψ z) := fun z => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, hψ]
    congr 2
    ring
  have hψd : ∀ z ∈ (L.chart x).target, ContDiffAt ℝ ∞ ψ z := fun z hz =>
    have hn := (L.chart x).open_target.mem_nhds hz
    (contDiffAt_const.mul ((L.contDiffOn_weight x).contDiffAt hn)).sub
      ((ν.contDiffOn_log x).contDiffAt hn)
  have hχ : ContDiff ℝ ∞ fun z => conj (v z) := Complex.conjCLE.contDiff.comp hv
  have hχc : HasCompactSupport fun z => conj (v z) := hc.comp_left (map_zero _)
  have hχs : tsupport (fun z => conj (v z)) ⊆ tsupport v :=
    closure_mono fun z hz h0 => hz (by simp [h0])
  have h0 : ∀ p ∉ (L.chart x).source, L.fieldInner k W (L.ofCoeff k x v) p = 0 := fun p hp => by
    refine fieldInner_eq_zero W ?_
    have hK : IsClosed ((L.chart x).symm '' tsupport v) :=
      (hc.isCompact.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hs)).isClosed
    have hpK : p ∉ (L.chart x).symm '' tsupport v := by
      rintro ⟨z, hz, rfl⟩
      exact hp ((L.chart x).map_target (hs hz))
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with q hq
    exact L.ofCoeff_eq_zero k x (by rwa [proj_lift])
  have hdiv := integral_mul_weightedDiv hχ hχc (fun z hz => hψd z (hs (hχs hz))) fun z hz =>
    (hW.contDiffOn x).contDiffAt ((L.chart x).open_target.mem_nhds (hs (hχs hz)))
  rw [ν.integral_eq x (hW.continuous_fieldInner hg).aestronglyMeasurable h0]
  calc _ = ∫ z in (L.chart x).target, Real.exp (-ψ z) * dHol (W x z) (fun z => conj (v z)) z := by
        refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z hz => ?_
        have hcoeff : L.coeff k (L.ofCoeff k x v) x =ᶠ[𝓝 z] v := by
          filter_upwards [(L.chart x).open_target.mem_nhds hz] with w hw
          exact L.coeff_ofCoeff k x v hw
        show (Real.exp (ν.log x z) : ℂ) * L.fieldInner k W _ _ = _
        rw [hW.fieldInner_eq hg ((L.chart x).map_target hz), (L.chart x).right_inv hz, ← mul_assoc,
          hexp, dHol_eq_sum]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
        rw [dBar, wirtinger_congr hcoeff, dHol, wirtinger_conj, map_neg, Complex.conj_I, neg_neg,
          smul_eq_mul]
    _ = ∫ z, Real.exp (-ψ z) * dHol (W x z) (fun z => conj (v z)) z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h =>
          hz (hs (hχs (tsupport_wirtinger_subset (-Complex.I) (W x z) _ h))))
    _ = ∫ z, -(conj (v z) * (Real.exp (-ψ z) * weightedDiv ψ (W x) z)) := by
        rw [integral_neg, hdiv, neg_neg]
    _ = ∫ z in (L.chart x).target, -(conj (v z) * (Real.exp (-ψ z) * weightedDiv ψ (W x) z)) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), map_zero, zero_mul, neg_zero]
    _ = _ := by
        refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z _ => ?_
        simp only [adjCoeff]
        rw [← hexp]
        ring

omit [BorelSpace M] in
/-- The coefficient of `∂̄* W` is smooth. -/
theorem IsField.contDiffAt_adjCoeff (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}
    (hW : L.IsField k W) {x : M} {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) :
    ContDiffAt ℝ ∞ (adjCoeff ν k W x) z :=
  have hn := (L.chart x).open_target.mem_nhds hz
  (contDiffAt_weightedDiv ((contDiffAt_const.mul ((L.contDiffOn_weight x).contDiffAt hn)).sub
    ((ν.contDiffOn_log x).contDiffAt hn)) ((hW.contDiffOn x).contDiffAt hn)).neg

/-- The coefficients of `∂̄* W` in two charts. -/
theorem IsField.adjCoeff_eq [T2Space M] (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}
    (hW : L.IsField k W) {x y : M} {G : (Fin m → ℂ) → ℂ}
    (hGd : DifferentiableOn ℂ G ((L.chart x).symm.trans (L.chart y)).source)
    (hG : ∀ p, L.proj p ∈ (L.chart x).source → L.proj p ∈ (L.chart y).source →
      L.frame y p = G (L.chart x (L.proj p)) * L.frame x p) {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    adjCoeff ν k W x z = G z ^ k * adjCoeff ν k W y (L.chart y ((L.chart x).symm z)) := by
  set U := ((L.chart x).symm.trans (L.chart y)).source with hUdef
  have hU : IsOpen U := ((L.chart x).symm.trans (L.chart y)).open_source
  set τ : (Fin m → ℂ) → Fin m → ℂ := fun z => L.chart y ((L.chart x).symm z)
  have hUx : U ⊆ (L.chart x).target := fun z hz => hz.1
  set e : (Fin m → ℂ) → ℂ := fun z => Real.exp (ν.log x z) * Real.exp (-(k * L.weight x z))
  set A : (Fin m → ℂ) → ℂ := fun z => e z * adjCoeff ν k W x z
  set B : (Fin m → ℂ) → ℂ := fun z => e z * (G z ^ k * adjCoeff ν k W y (τ z))
  have hτ : ∀ z ∈ U, ContinuousAt τ z := fun z hz => (differentiableAt_change hz).continuousAt
  have he : ∀ z ∈ U, ContinuousAt e z := fun z hz => by
    have hn := (L.chart x).open_target.mem_nhds hz.1
    exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
      ((ν.contDiffOn_log x).contDiffAt hn).continuousAt)).mul
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul ((L.contDiffOn_weight x).contDiffAt hn).continuousAt).neg))
  have hA : ∀ z ∈ U, ContinuousAt A z := fun z hz =>
    (he z hz).mul (hW.contDiffAt_adjCoeff ν hz.1).continuousAt
  have hB : ∀ z ∈ U, ContinuousAt B z := fun z hz => by
    refine (he z hz).mul (((hGd.differentiableAt (hU.mem_nhds hz)).continuousAt.pow k).mul ?_)
    have h : ContinuousAt (adjCoeff ν k W y) (τ z) :=
      (hW.contDiffAt_adjCoeff ν ((L.chart y).map_source hz.2)).continuousAt
    exact h.comp (hτ z hz)
  have key : ∀ r : (Fin m → ℂ) → ℝ, ContDiff ℝ ∞ r → HasCompactSupport r → tsupport r ⊆ U →
      ∫ z, r z • (A z - B z) = 0 := fun r hr hrc hrs => by
    set v : (Fin m → ℂ) → ℂ := fun z => r z with hvdef
    have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hr
    have hvc : HasCompactSupport v := hrc.comp_left Complex.ofReal_zero
    have hvs : tsupport v ⊆ U := (tsupport_comp_subset Complex.ofReal_zero r).trans hrs
    have hg := L.ofCoeff_mem_smoothSections k x hv hvc (hvs.trans hUx)
    set g := L.ofCoeff k x v with hgdef
    have hK : IsCompact ((L.chart x).symm '' tsupport v) :=
      hvc.isCompact.image_of_continuousOn ((L.chart x).continuousOn_symm.mono (hvs.trans hUx))
    obtain ⟨v', hv', hvc', hvs', hg'⟩ := L.exists_eq_ofCoeff k hg (x := y) hK
      (by rintro _ ⟨z, hz, rfl⟩; exact (hvs hz).2) fun p hp => L.ofCoeff_eq_zero k x hp
    have hvy : tsupport v' ⊆ (L.chart y).target := fun z hz => by
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hvs' hz
      exact (L.chart y).map_source (hvs hw).2
    set H : M → ℂ := (L.chart y).source.indicator fun p =>
      Real.exp (-(k * L.weight y (L.chart y p))) *
        (adjCoeff ν k W y (L.chart y p) * conj (v' (L.chart y p))) with hH
    have hHm : ∀ μ : Measure M, AEStronglyMeasurable H μ := fun μ => by
      refine (aestronglyMeasurable_indicator_iff (L.chart y).open_source.measurableSet).2
        (ContinuousOn.aestronglyMeasurable (fun p hp => ContinuousAt.continuousWithinAt ?_)
          (L.chart y).open_source.measurableSet)
      have hp' := (L.chart y).map_source hp
      have hn := (L.chart y).open_target.mem_nhds hp'
      have hcp := (L.chart y).continuousAt hp
      refine ContinuousAt.mul ?_ (ContinuousAt.mul ?_ ?_)
      · exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul
            (((L.contDiffOn_weight y).contDiffAt hn).continuousAt.comp hcp)).neg)
      · exact (hW.contDiffAt_adjCoeff ν hp').continuousAt.comp hcp
      · exact (Complex.continuous_conj.comp hv'.continuous).continuousAt.comp hcp
    have e3 := ν.integral_eq y (hHm _) fun p hp => Set.indicator_of_notMem hp _
    have e4 := ν.integral_eq x (h := H) (hHm _) fun p hp => by
      by_cases hpy : p ∈ (L.chart y).source
      · rw [hH, Set.indicator_of_mem hpy, image_eq_zero_of_notMem_tsupport (f := v') fun h => hp ?_]
        · simp
        · obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := hvs' h
          rw [← (L.chart y).injOn (hvs hw).2 hpy h]
          exact (L.chart x).map_target (hvs hw).1
      · exact Set.indicator_of_notMem hpy _
    have e1 := hW.integral_fieldInner_ofCoeff ν x hv hvc (hvs.trans hUx)
    have e2 := hW.integral_fieldInner_ofCoeff ν y hv' hvc' hvy
    rw [← hgdef] at e1
    rw [← hg'] at e2
    have hvt : ∀ F : (Fin m → ℂ) → ℂ,
        ∫ z in (L.chart x).target, v z * F z = ∫ z, v z * F z := fun F =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hUx (hvs h)), zero_mul]
    have hvA : ∫ z, v z * A z = ∫ p, L.fieldInner k W g p ∂ν.measure := by
      rw [e1, ← hvt]
      refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z _ => ?_
      simp only [A, e, hvdef, Complex.conj_ofReal]
      ring
    have hvB : ∫ z, v z * B z = ∫ p, L.fieldInner k W g p ∂ν.measure := by
      rw [e2, ← hvt]
      refine Eq.trans ?_ (e4.symm.trans (e3.trans ?_))
      · refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z hz => ?_
        by_cases hzy : (L.chart x).symm z ∈ (L.chart y).source
        · have hzU : z ∈ U := ⟨hz, hzy⟩
          have h6 := coeff_eq k hG g hzU
          rw [hgdef, L.coeff_ofCoeff k x v hz, ← hgdef, hg',
            L.coeff_ofCoeff k y v' ((L.chart y).map_source hzy)] at h6
          have h7 : v z = conj (G z ^ k) * conj (v' (τ z)) := by
            rw [← map_mul, ← h6, hvdef, Complex.conj_ofReal]
          simp only [hH, Set.indicator_of_mem hzy, exp_weight_eq k hG hzU, B, e, h7]
          ring
        · simp only [hH, Set.indicator_of_notMem hzy,
            image_eq_zero_of_notMem_tsupport fun h => hzy (hvs h).2]
          ring
      · refine setIntegral_congr_fun (L.chart y).open_target.measurableSet fun z hz => ?_
        simp only [hH, Set.indicator_of_mem ((L.chart y).map_target hz), (L.chart y).right_inv hz]
    have h5 : ∀ z, r z • (A z - B z) = v z * A z - v z * B z := fun z => by
      rw [hvdef, Complex.real_smul, mul_sub]
    simp only [h5]
    rw [integral_sub (integrable_mul_of_continuousAt _ hv.continuous hvc fun z hz => hA z (hvs hz))
      (integrable_mul_of_continuousAt _ hv.continuous hvc fun z hz => hB z (hvs hz)), hvA, hvB,
      sub_self]
  have hAB : ContinuousOn (fun z => A z - B z) U := fun z hz =>
    ((hA z hz).sub (hB z hz)).continuousWithinAt
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hAB.locallyIntegrableOn hU.measurableSet) key
  have h2 : A z - B z = 0 := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hU.measurableSet).2 h1) hU hAB continuousOn_const hz
  have h3 : e z ≠ 0 := by simp [e]
  exact mul_left_cancel₀ h3 (sub_eq_zero.1 h2)

/-- The section `∂̄* W` for the measure `ν`. -/
def adjSection (ν : L.Density) (k : ℕ) (W : M → (Fin m → ℂ) → Fin m → ℂ) (p : P) : ℂ :=
  adjCoeff ν k W (L.proj p) (L.chart (L.proj p) (L.proj p)) * L.frame (L.proj p) p ^ k

/-- The section `∂̄* W` over a chart. -/
theorem IsField.adjSection_eq [T2Space M] (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}
    (hW : L.IsField k W) {x : M} {p : P} (hp : L.proj p ∈ (L.chart x).source) :
    adjSection ν k W p = adjCoeff ν k W x (L.chart x (L.proj p)) * L.frame x p ^ k := by
  obtain ⟨G, hGd, hG⟩ := L.exists_frame_change x (L.proj p)
  have hp' := L.mem_source (L.proj p)
  have h := hW.adjCoeff_eq ν hGd hG (L.mem_source_change hp hp')
  rw [(L.chart x).left_inv hp] at h
  rw [adjSection, h, hG p hp hp']
  ring

/-- The coefficient of the section `∂̄* W`. -/
theorem IsField.coeff_adjSection [T2Space M] (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}
    (hW : L.IsField k W) {x : M} {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) :
    L.coeff k (adjSection ν k W) x z = adjCoeff ν k W x z := by
  have h : L.proj (L.lift ((L.chart x).symm z)) ∈ (L.chart x).source := by
    rw [proj_lift]; exact (L.chart x).map_target hz
  rw [coeff, hW.adjSection_eq ν h, proj_lift, (L.chart x).right_inv hz,
    mul_div_cancel_right₀ _ (pow_ne_zero k (L.frame_ne_zero x _ h))]

/-- The section `∂̄* W` is smooth. -/
theorem IsField.adjSection_mem [T2Space M] (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}
    (hW : L.IsField k W) : adjSection ν k W ∈ L.smoothSections k := by
  refine ⟨fun x p hp => ?_, fun x z hz => ?_⟩
  · rw [hW.coeff_adjSection ν ((L.chart x).map_source hp), hW.adjSection_eq ν hp]
  · refine ((hW.contDiffAt_adjCoeff ν hz).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(L.chart x).open_target.mem_nhds hz] with w hw using hW.coeff_adjSection ν hw

omit [BorelSpace M] [MeasurableSpace M] in
/-- The pointwise product of two smooth sections is smooth. -/
theorem contMDiff_inner {f g : P → ℂ} (hf : f ∈ L.smoothSections k) (hg : g ∈ L.smoothSections k) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (L.inner f g) := fun x => by
  have hx := (L.chart x).open_source.mem_nhds (L.mem_source x)
  have hz := (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
  have h1 : ContDiffAt ℝ ∞ (fun z => (Real.exp (-(k * L.weight x z)) : ℂ) *
      (L.coeff k f x z * conj (L.coeff k g x z))) (L.chart x x) :=
    (contDiffAt_ofReal_comp
      (contDiffAt_const.mul ((L.contDiffOn_weight x).contDiffAt hz)).neg.exp).mul
      (((hf.2 x).contDiffAt hz).mul (contDiffAt_conj ((hg.2 x).contDiffAt hz)))
  refine (h1.contMDiffAt.comp x ((L.contMDiffOn_chart x).contMDiffAt hx)).congr_of_eventuallyEq ?_
  filter_upwards [hx] with p hp using L.inner_eq k hf hg hp

omit [BorelSpace M] [MeasurableSpace M] in
/-- The pointwise product of two smooth sections is continuous. -/
theorem continuous_inner {f g : P → ℂ} (hf : f ∈ L.smoothSections k) (hg : g ∈ L.smoothSections k) :
    Continuous (L.inner f g) :=
  (contMDiff_inner hf hg).continuous

/-- A smooth measure is finite near every point. -/
instance (ν : L.Density) [T2Space M] : IsLocallyFiniteMeasure ν.measure := by
  refine ⟨fun x => ?_⟩
  have hx := L.mem_source x
  obtain ⟨B, hB, hBt, hBc⟩ := LocallyCompactSpace.local_compact_nhds (L.chart x x) _
    ((L.chart x).open_target.mem_nhds ((L.chart x).map_source hx))
  have hSc : IsCompact ((L.chart x).symm '' B) :=
    hBc.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hBt)
  refine ⟨(L.chart x).symm '' B, ?_, ?_⟩
  · filter_upwards [(L.chart x).open_source.mem_nhds hx, (L.chart x).continuousAt hx hB] with p hp
      hpB
    exact ⟨_, hpB, (L.chart x).left_inv hp⟩
  · have hS : (L.chart x).symm '' B ⊆ (L.chart x).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (L.chart x).map_target (hBt hz)
    have hcont : ContinuousOn (fun z => Real.exp (ν.log x z)) (L.chart x).target :=
      Real.continuous_exp.comp_continuousOn (ν.contDiffOn_log x).continuousOn
    have hsub : (L.chart x).symm ⁻¹' ((L.chart x).symm '' B) ∩ (L.chart x).target ⊆ B := by
      rintro z ⟨⟨w, hw, hwz⟩, hz⟩
      rwa [← (L.chart x).symm.injOn (hBt hw) hz hwz]
    rw [← Measure.restrict_eq_self _ hS, ν.restrict_source x, Measure.map_apply_of_aemeasurable
      (ν.aemeasurable_symm x) hSc.isClosed.measurableSet, withDensity_apply',
      Measure.restrict_restrict' (L.chart x).open_target.measurableSet]
    exact (lintegral_mono_set hsub).trans_lt
      ((hcont.mono hBt).integrableOn_compact hBc).lintegral_lt_top


omit [BorelSpace M] [MeasurableSpace M] in
/-- The product of a section with a smooth function is smooth. -/
theorem smul_mem_smoothSections {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) {g : P → ℂ}
    (hg : g ∈ L.smoothSections k) : (fun p => (φ (L.proj p) : ℂ) * g p) ∈ L.smoothSections k := by
  have h : ∀ x z, L.coeff k (fun p => (φ (L.proj p) : ℂ) * g p) x z =
      φ ((L.chart x).symm z) * L.coeff k g x z := fun x z => by
    rw [coeff, coeff, proj_lift, mul_div_assoc]
  refine ⟨fun x p hp => ?_, fun x => ?_⟩
  · rw [h, (L.chart x).left_inv hp, mul_assoc, ← hg.1 x p hp]
  · simp only [funext (h x)]
    have h1 : ContDiffOn ℝ ∞ (fun z => φ ((L.chart x).symm z)) (L.chart x).target :=
      (hφ.comp_contMDiffOn (L.contMDiffOn_symm x)).contDiffOn
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).mul (hg.2 x)

/-- The product of two sections, one of which has support in a chart. -/
theorem integral_inner_ofCoeff [T2Space M] (ν : L.Density) {h : P → ℂ} (hh : h ∈ L.smoothSections k)
    (x : M) {v : (Fin m → ℂ) → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ (L.chart x).target) :
    ∫ p, L.inner h (L.ofCoeff k x v) p ∂ν.measure =
      ∫ z in (L.chart x).target, Real.exp (ν.log x z) * (Real.exp (-(k * L.weight x z)) *
        (L.coeff k h x z * conj (v z))) := by
  have hg := L.ofCoeff_mem_smoothSections k x hv hc hs
  rw [ν.integral_eq x (continuous_inner hh hg).aestronglyMeasurable fun p hp => by
    rw [inner, ofCoeff, proj_lift, if_neg hp, map_zero, mul_zero]]
  refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z hz => ?_
  simp only [L.inner_eq k hh hg ((L.chart x).map_target hz), (L.chart x).right_inv hz,
    L.coeff_ofCoeff k x v hz]

omit [BorelSpace M] [MeasurableSpace M] in
/-- The pairing of a field with `∂̄` of a sum. -/
theorem fieldInner_sum (W : M → (Fin m → ℂ) → Fin m → ℂ) {κ : Type*} (s : Finset κ) {g : κ → P → ℂ}
    (hg : ∀ i, g i ∈ L.smoothSections k) (p : M) :
    L.fieldInner k W (fun q => ∑ i ∈ s, g i q) p = ∑ i ∈ s, L.fieldInner k W (g i) p := by
  have hn := (L.chart p).open_target.mem_nhds ((L.chart p).map_source (L.mem_source p))
  have h1 : L.coeff k (fun q => ∑ i ∈ s, g i q) p = fun z => ∑ i ∈ s, L.coeff k (g i) p z :=
    funext fun z => by simp only [coeff, Finset.sum_div]
  simp only [fieldInner, h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [dBar, wirtinger_sum fun i _ => (((hg i).2 p).contDiffAt hn).differentiableAt (by simp),
    map_sum, Finset.mul_sum]

omit [BorelSpace M] [MeasurableSpace M] in
/-- A finite partition of unity by functions with support in the charts. -/
theorem exists_partitionOfUnity [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M] :
    ∃ (t : Finset M) (f : SmoothPartitionOfUnity t (𝓡 n) M Set.univ),
      f.IsSubordinate fun x => (L.chart x.1).source := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (L.chart x).source)
    (fun x => (L.chart x).open_source) fun x _ => Set.mem_iUnion.2 ⟨x, L.mem_source x⟩
  refine ⟨t, SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun x : t => (L.chart x.1).source) (fun x => (L.chart x.1).open_source) fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩

/-- **The formal adjoint of `∂̄`** on a closed manifold. -/
theorem IsField.integral_inner_adjSection [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W) {g : P → ℂ}
    (hg : g ∈ L.smoothSections k) :
    ∫ p, L.inner (adjSection ν k W) g p ∂ν.measure = ∫ p, L.fieldInner k W g p ∂ν.measure := by
  obtain ⟨t, f, hf⟩ := exists_partitionOfUnity (L := L)
  set u : t → P → ℂ := fun i p => (f i (L.proj p) : ℂ) * g p
  have hu : ∀ i, u i ∈ L.smoothSections k := fun i => smul_mem_smoothSections (f i).contMDiff hg
  have hsum : g = fun p => ∑ i, u i p := funext fun p => by
    have h1 : ∑ i, f i (L.proj p) = 1 :=
      (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (Set.mem_univ _))
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
  have hh := hW.adjSection_mem ν
  have hinner : ∀ p, L.inner (adjSection ν k W) g p = ∑ i, L.inner (adjSection ν k W) (u i) p :=
    fun p => by
      conv_lhs => rw [hsum]
      simp only [inner, map_sum, Finset.mul_sum]
  have hfield : ∀ p, L.fieldInner k W g p = ∑ i, L.fieldInner k W (u i) p := fun p => by
    conv_lhs => rw [hsum]
    exact fieldInner_sum W _ hu p
  have hint : ∀ {φ : M → ℂ}, Continuous φ → Integrable φ ν.measure := fun hφ =>
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [hinner, hfield]
  rw [integral_finsetSum _ fun i _ => hint (continuous_inner hh (hu i)),
    integral_finsetSum _ fun i _ => hint (hW.continuous_fieldInner (hu i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨v, hv, hvc, hvs, hg'⟩ := L.exists_eq_ofCoeff k (hu i) (x := i.1)
    (isClosed_tsupport (f i)).isCompact (hf i) fun p hp => by
      simp only [u, image_eq_zero_of_notMem_tsupport hp, Complex.ofReal_zero, zero_mul]
  have hvt : tsupport v ⊆ (L.chart i.1).target := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := hvs hz
    exact (L.chart i.1).map_source (hf i hp)
  rw [hg', hW.integral_fieldInner_ofCoeff ν i.1 hv hvc hvt,
    integral_inner_ofCoeff ν hh i.1 hv hvc hvt]
  refine setIntegral_congr_fun (L.chart i.1).open_target.measurableSet fun z hz => ?_
  simp only [hW.coeff_adjSection ν hz]

end FurtherTheory.Faithful.PositiveLine
