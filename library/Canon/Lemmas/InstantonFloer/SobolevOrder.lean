/-
Sobolev spaces of singular connections decrease strictly with the order.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Canon.Lemmas.InstantonFloer.ConeEnergy
import Canon.Lemmas.InstantonFloer.GaugeRough
import Canon.Lemmas.InstantonFloer.SobolevProduct

/-!
# The order of the Sobolev spaces on the two spheres

Off the surface the components of an orbifold form of class `Ľ²_m` on the two spheres, and the
coordinates of a gauge transformation of class `Ľ²_m`, have weak derivatives of order at most `m`
that are square integrable on compact sets.  The `k`-th primitive of `|t - 2|^(1/4)` has none of
order `k + 1`, so the exact form and the gauge transformation with this profile are of class `Ľ²_k`
and not of class `Ľ²_{k+1}`.

## Main results

* `InstantonFloer.SobolevOrder.field_notMem`: an exact form of class `Ľ²_k` that is not of class
  `Ľ²_{k+1}`.
* `InstantonFloer.SobolevOrder.exists_turnField_notMem`: a gauge transformation of class `Ľ²_k` that
  is not of class `Ľ²_{k+1}`.
-/

open Matrix Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal Quaternion

noncomputable section

namespace InstantonFloer.SobolevOrder

open ConeBundleSanity SobolevRough GaugeRough

variable {p : ℕ} {b : Fin 3} {l : ℕ} {K : Set Coord}

/-- The chart of the two spheres around the two origins. -/
abbrev firstChart : spheres.Index := ((false, false) : Bool × Bool)

/-! ### Derivatives through covariant derivatives -/

/-- The iterated covariant derivative in a chart of the two spheres, whose connection is zero. -/
abbrev nabla (a : TensorField p) (l : ℕ) : TensorField (p + l) := iterCovDeriv gram (fun _ => 0) a l

theorem contDiff_nabla {a : TensorField p} (ha : ∀ idx, ContDiff ℝ ∞ fun x => a x idx) :
    ∀ (l : ℕ) (idx : Fin (p + l) → Fin 4), ContDiff ℝ ∞ fun x => nabla a l x idx
  | 0, idx => ha idx
  | l + 1, idx => by
    simp only [nabla, iterCovDeriv, covDeriv, Pi.zero_apply, map_zero, LinearMap.zero_apply,
      add_zero]
    exact (((contDiff_nabla ha l _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (ContDiff.sum fun s _ => ContDiff.sum fun ρ _ =>
        (SobolevRough.contDiff_christoffel _ _ _).smul (contDiff_nabla ha l _))

/-- The operators of order at most `l` with smooth coefficients on the tensor fields of degree `p`,
read off the component `b`. -/
inductive IsOp (p : ℕ) (b : Fin 3) (l : ℕ) : (TensorField p → Coord → ℝ) → Prop
  | component {j : ℕ} (hj : j ≤ l) (idx : Fin (p + j) → Fin 4) :
      IsOp p b l fun a x => nabla a j x idx b
  | zero : IsOp p b l 0
  | add {F G : TensorField p → Coord → ℝ} : IsOp p b l F → IsOp p b l G → IsOp p b l (F + G)
  | mul {c : Coord → ℝ} {F : TensorField p → Coord → ℝ} : ContDiff ℝ ∞ c → IsOp p b l F →
      IsOp p b l fun a x => c x * F a x

theorem IsOp.mono {l' : ℕ} (h : l ≤ l') {F : TensorField p → Coord → ℝ} (hF : IsOp p b l F) :
    IsOp p b l' F := by
  induction hF with
  | component hj idx => exact .component (hj.trans h) idx
  | zero => exact .zero
  | add _ _ hF hG => exact .add hF hG
  | mul hc _ hF => exact .mul hc hF

theorem IsOp.sum {ι : Type*} (s : Finset ι) {F : ι → TensorField p → Coord → ℝ}
    (hF : ∀ i, IsOp p b l (F i)) : IsOp p b l (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hF i) ih

theorem IsOp.contDiff {F : TensorField p → Coord → ℝ} (hF : IsOp p b l F) {a : TensorField p}
    (ha : ∀ idx, ContDiff ℝ ∞ fun x => a x idx) : ContDiff ℝ ∞ (F a) := by
  induction hF with
  | component hj idx => exact contDiff_pi.1 (contDiff_nabla ha _ idx) b
  | zero => exact contDiff_const
  | add _ _ hF hG => exact hF.add hG
  | mul hc _ hF => exact hc.mul hF

/-- A partial derivative of an operator is an operator of the next order. -/
theorem IsOp.exists_partialDeriv {F : TensorField p → Coord → ℝ} (hF : IsOp p b l F) (μ : Fin 4) :
    ∃ F', IsOp p b (l + 1) F' ∧ ∀ a : TensorField p, (∀ idx, ContDiff ℝ ∞ fun x => a x idx) →
      partialDeriv μ (F a) = F' a := by
  induction hF with
  | @component j hj idx =>
    refine ⟨(fun a x => nabla a (j + 1) x (Fin.cons μ idx : Fin (p + j + 1) → Fin 4) b) +
      ∑ s, ∑ ρ, fun a x => christoffel gram x μ (idx s) ρ *
        nabla a j x (Function.update idx s ρ) b,
      .add (.component (Nat.succ_le_succ hj) _) (.sum _ fun s => .sum _ fun ρ =>
        .mul (SobolevRough.contDiff_christoffel _ _ _) (.component (hj.trans (Nat.le_succ l)) _)),
      fun a ha => funext fun x => ?_⟩
    have hd : partialDeriv μ (fun x => nabla a j x idx b) x =
        partialDeriv μ (fun y => nabla a j y idx) x b := by
      have h := ((contDiff_nabla ha j idx).differentiable (by simp) x).hasFDerivAt
      have h2 := (hasFDerivAt_pi'.1 h) b
      rw [partialDeriv, h2.fderiv]
      rfl
    rw [hd]
    simp only [Pi.add_apply, Finset.sum_apply]
    change _ = covDeriv gram (fun _ => 0) (nabla a j) x (Fin.cons μ idx) b + _
    simp only [covDeriv, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Pi.zero_apply, map_zero,
      LinearMap.zero_apply, add_zero, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_add_cancel]
  | zero => exact ⟨0, .zero, fun a _ => funext fun x => by simp [partialDeriv]⟩
  | @add F G hF hG ihF ihG =>
    obtain ⟨F', hF', eF⟩ := ihF
    obtain ⟨G', hG', eG⟩ := ihG
    refine ⟨F' + G', .add hF' hG', fun a ha => funext fun x => ?_⟩
    change partialDeriv μ (F a + G a) x = F' a x + G' a x
    rw [← eF a ha, ← eG a ha, partialDeriv,
      fderiv_add ((hF.contDiff ha).differentiable (by simp) x)
        ((hG.contDiff ha).differentiable (by simp) x)]
    rfl
  | @mul c F hc hF ihF =>
    obtain ⟨F', hF', eF⟩ := ihF
    refine ⟨(fun a x => c x * F' a x) + fun a x => partialDeriv μ c x * F a x,
      .add (.mul hc hF') (.mul (contDiff_partialDeriv hc μ) (hF.mono (Nat.le_succ l))),
      fun a ha => funext fun x => ?_⟩
    simp only [Pi.add_apply, ← eF a ha, partialDeriv]
    rw [fderiv_fun_mul (hc.differentiable (by simp) x)
      ((hF.contDiff ha).differentiable (by simp) x)]
    simp [mul_comm]

/-- The iterated partial derivatives of a component. -/
theorem exists_isOp_pd (idx : Fin p → Fin 4) (b : Fin 3) (L : List (Fin 4)) :
    ∃ F, IsOp p b L.length F ∧ ∀ a : TensorField p, (∀ idx, ContDiff ℝ ∞ fun x => a x idx) →
      pd L (fun x => a x idx b) = F a := by
  induction L with
  | nil => exact ⟨_, .component (j := 0) le_rfl idx, fun _ _ => rfl⟩
  | cons μ L ih =>
    obtain ⟨F, hF, e⟩ := ih
    obtain ⟨F', hF', e'⟩ := hF.exists_partialDeriv μ
    exact ⟨F', hF', fun a ha => by rw [pd, e a ha, e' a ha]⟩

/-! ### The Sobolev norm bounds the derivatives -/

theorem exists_inv_gram (x : Coord) : ∃ d : Fin 4 → ℝ, (∀ s, 1 / 4 ≤ d s) ∧
    (gram x)⁻¹ = diagonal d := by
  have h4 : ∀ a, factor a ≤ 4 := fun a => by
    rw [factor, div_le_iff₀ (pow_pos (by linarith [Complex.normSq_nonneg a]) 2)]
    nlinarith [Complex.normSq_nonneg a, sq_nonneg (Complex.normSq a)]
  have h : ∀ a, 1 / 4 ≤ (factor a)⁻¹ := fun a => by
    rw [one_div]; exact inv_anti₀ (factor_pos a) (h4 a)
  exact ⟨_, fun s => by fin_cases s <;> exact h _, inv_gram x⟩

theorem tensorLengthSq_bounds {q : ℕ} (x : Coord) (v : (Fin q → Fin 4) → Fin 3 → ℝ) :
    0 ≤ tensorLengthSq (gram x) v ∧
      ∀ idx b, v idx b ^ 2 ≤ 4 ^ q * tensorLengthSq (gram x) v := by
  obtain ⟨d, hd, e⟩ := exists_inv_gram x
  have h : tensorLengthSq (gram x) v = ∑ idx, (∏ s, d (idx s)) * (v idx ⬝ᵥ v idx) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single idx _ (by simp)]
    · simp [e]
    · intro idx' _ hne
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [e, diagonal_apply_ne' _ hs]), zero_mul]
  have hv : ∀ idx b, v idx b ^ 2 ≤ v idx ⬝ᵥ v idx := fun idx b => by
    rw [sq]
    exact Finset.single_le_sum (f := fun b => v idx b * v idx b) (fun b _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  have hp : ∀ idx : Fin q → Fin 4, (1 / 4 : ℝ) ^ q ≤ ∏ s, d (idx s) := fun idx => by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin q => (1 / 4 : ℝ))
      (g := fun s => d (idx s)) (fun _ _ => by norm_num) fun s _ => hd _
  have h0 : ∀ idx, 0 ≤ (∏ s, d (idx s)) * (v idx ⬝ᵥ v idx) := fun idx =>
    mul_nonneg ((by positivity : (0 : ℝ) ≤ (1 / 4) ^ q).trans (hp idx))
      ((sq_nonneg _).trans (hv idx 0))
  rw [h]
  refine ⟨Finset.sum_nonneg fun idx _ => h0 idx, fun idx b => ?_⟩
  calc v idx b ^ 2 = 4 ^ q * ((1 / 4) ^ q * v idx b ^ 2) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 4 ^ q * ((∏ s, d (idx s)) * (v idx ⬝ᵥ v idx)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hp idx) (hv idx b) (sq_nonneg _) ?_)
          (by positivity)
        exact (by positivity : (0 : ℝ) ≤ (1 / 4) ^ q).trans (hp idx)
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun idx _ => h0 idx) (Finset.mem_univ idx)) (by positivity)

/-- On a compact set the value of an operator is bounded by the covariant derivatives. -/
theorem IsOp.exists_bound (hK : IsCompact K) {F : TensorField p → Coord → ℝ} (hF : IsOp p b l F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ x ∈ K,
      F a x ^ 2 ≤ C * ∑ j ∈ Finset.range (l + 1), tensorLengthSq (gram x) (nabla a j x) := by
  induction hF with
  | @component j hj idx =>
    refine ⟨4 ^ (p + j), by positivity, fun a x _ => ?_⟩
    refine ((tensorLengthSq_bounds x (nabla a j x)).2 idx b).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    exact Finset.single_le_sum (f := fun j => tensorLengthSq (gram x) (nabla a j x))
      (fun j _ => (tensorLengthSq_bounds x _).1) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  | zero => exact ⟨0, le_rfl, fun a x _ => by simp⟩
  | @add F G _ _ ihF ihG =>
    obtain ⟨C, hC, hF⟩ := ihF
    obtain ⟨D, hD, hG⟩ := ihG
    refine ⟨2 * (C + D), by positivity, fun a x hx => ?_⟩
    refine (add_sq_le (a := F a x) (b := G a x)).trans ?_
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hF a x hx) (hG a x hx)) (by norm_num)
  | @mul c F hc _ ihF =>
    obtain ⟨C, hC, hF⟩ := ihF
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨D ^ 2 * C, by positivity, fun a x hx => ?_⟩
    rw [mul_pow, mul_assoc]
    have h1 : c x ^ 2 ≤ D ^ 2 := sq_le_sq' (abs_le.1 (hD x hx)).1 (abs_le.1 (hD x hx)).2
    exact mul_le_mul h1 (hF a x hx) (sq_nonneg _) (sq_nonneg _)

theorem injOn_coverChart : Set.InjOn (spheres.coverChart firstChart) {x | 0 < x 2} := by
  intro x hx y hy h
  obtain ⟨hA, hW⟩ := Prod.ext_iff.1 h
  simp only [ConeBundle.coverChart, spheres, chart, complexA_cover, complexW_cover] at hA hW
  have hA' := (isOpenEmbedding_affine false).injective hA
  have hW' := (isOpenEmbedding_affine false).injective hW
  rw [← point_complex x, ← point_complex y, hA']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hW' with e | e
  · rw [e]
  · have := congrArg Complex.re e
    simp only [complexW, Complex.neg_re, Set.mem_ofPred_eq] at this hx hy
    linarith

/-- The Sobolev norm bounds the integral of the covariant derivatives over a compact set in the
first chart, on one side of the surface. -/
theorem exists_lintegral_le (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < x 2) (p : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : spheres.Index → TensorField p) (k : ℕ),
      ∑ j ∈ Finset.range (k + 1), ∫⁻ r in K,
        ENNReal.ofReal (tensorLengthSq (gram r) (nabla (a firstChart) j r)) ≤
          C * spheres.sobolevNormSq k a := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  let g := spheres.coverChart firstChart
  let ρ : Coord → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (gram x).det / 2)
  let ν : Measure Coord := volume.withDensity ρ
  have hg : Continuous g := continuousOn_univ.1 (spheres.continuousOn_coverChart firstChart)
  have hdet : ∀ x, 0 < Real.sqrt (gram x).det / 2 := fun x =>
    half_pos (Real.sqrt_pos.2 (by
      rw [gram, det_diagonal]
      exact Finset.prod_pos fun s _ => by fin_cases s <;> exact factor_pos _))
  have hcont : Continuous fun x => Real.sqrt (gram x).det / 2 := by
    have : Continuous gram := continuous_matrix fun μ ν => (contDiff_gram μ ν).continuous
    exact (Real.continuous_sqrt.comp this.matrix_det).div_const 2
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ Real.sqrt (gram x).det / 2 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x₀, -, h⟩ := hK.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hdet x₀, fun x hx => h hx⟩
  have hvol : Measure.map g ν ≤ spheres.volume := by
    have h := le_iSup (fun i => chartMeasure (spheres.coverChart i) (spheres.coverDomain i)
      (spheres.metric i)) firstChart
    have e : chartMeasure (spheres.coverChart firstChart) (spheres.coverDomain firstChart)
        (spheres.metric firstChart) = Measure.map g ν := by
      rw [chartMeasure, show spheres.coverDomain firstChart = Set.univ from rfl,
        Measure.restrict_univ]
      rfl
    exact e ▸ h
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hinj : Function.Injective fun x : K => g x := fun x y h =>
    Subtype.ext (injOn_coverChart (hpos x x.2) (hpos y y.2) h)
  have hemb : MeasurableEmbedding fun x : K => g x :=
    ((hg.comp continuous_subtype_val).isClosedEmbedding hinj).measurableEmbedding
  have hp : (p.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp0 : (0 : ℝ) < p.factorial := Nat.cast_pos.2 p.factorial_pos
  refine ⟨(ENNReal.ofReal c)⁻¹ * p.factorial, ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (by simpa using hc)) hp, fun a k => ?_⟩
  rw [ConeBundle.sobolevNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  calc ENNReal.ofReal c * ∫⁻ r in K, ENNReal.ofReal
          (tensorLengthSq (gram r) (nabla (a firstChart) j r))
      ≤ ENNReal.ofReal c * ∫⁻ r in K, p.factorial * spheres.energyDensity j a (g r) := by
        refine mul_le_mul_right (lintegral_mono fun r => ?_) _
        have h : ∀ t : ℝ, ENNReal.ofReal t = p.factorial * ENNReal.ofReal (t / p.factorial) :=
          fun t => by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp0.le, mul_div_cancel₀ _ hp0.ne']
        rw [h]
        refine mul_le_mul_right ?_ _
        exact le_iSup_of_le firstChart (le_iSup_of_le r (le_iSup_of_le trivial
          (le_iSup_of_le rfl le_rfl)))
    _ = p.factorial * (ENNReal.ofReal c * ∫⁻ r in K, spheres.energyDensity j a (g r)) := by
        rw [lintegral_const_mul' _ _ hp, mul_left_comm]
    _ = p.factorial * ∫⁻ r, spheres.energyDensity j a (g r)
          ∂(ENNReal.ofReal c • volume.restrict K) := by rw [lintegral_smul_measure]; rfl
    _ ≤ p.factorial * ∫⁻ r in K, spheres.energyDensity j a (g r) ∂ν := by
        refine mul_le_mul_right (lintegral_mono' ?_ le_rfl) _
        rw [restrict_withDensity hK.measurableSet, ← withDensity_const]
        refine withDensity_mono ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact ENNReal.ofReal_le_ofReal (hcK x hx)
    _ = p.factorial * ∫⁻ r : K, spheres.energyDensity j a (g r) ∂(ν.comap Subtype.val) :=
        congrArg _ (lintegral_subtype_comap hK.measurableSet _).symm
    _ = p.factorial * ∫⁻ x, spheres.energyDensity j a x ∂(Measure.map (fun x : K => g x)
          (ν.comap Subtype.val)) := congrArg _ (hemb.lintegral_map _).symm
    _ ≤ p.factorial * ∫⁻ x in surfaceᶜ, spheres.energyDensity j a x ∂spheres.volume := by
        refine mul_le_mul_right (lintegral_mono' ?_ le_rfl) _
        refine Measure.le_iff.2 fun V hV => ?_
        rw [Measure.restrict_apply hV]
        refine le_trans ?_ (hvol _)
        have hS : MeasurableSet surface := spheres.isClosed_surface.measurableSet
        rw [Measure.map_apply hemb.measurable hV,
          Measure.map_apply hg.measurable (hV.inter hS.compl),
          (MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨hx, fun hs => ?_⟩
        have h := affine_mem (b := false) |>.1 hs
        simp only [complexW_cover] at h
        have := congrArg Complex.re (pow_eq_zero_iff two_ne_zero |>.1 h)
        exact (hpos x x.2).ne' this

/-- The derivatives of order at most `m` are square integrable on `K`, uniformly over the smooth
fields of norm at most `1`. -/
theorem exists_eLpNorm_pd_le (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < x 2) (idx : Fin p → Fin 4)
    (b : Fin 3) {m : ℕ} {L : List (Fin 4)} (hL : L.length ≤ m) :
    ∃ C : ℝ≥0, ∀ a : spheres.Index → TensorField p,
      (∀ idx, ContDiff ℝ ∞ fun x => a firstChart x idx) → spheres.sobolevNormSq m a ≤ 1 →
        eLpNorm (pd L fun x => a firstChart x idx b) 2 (volume.restrict K) ≤ C := by
  obtain ⟨F, hF, e⟩ := exists_isOp_pd idx b L
  obtain ⟨C, hC, hb⟩ := (hF.mono hL).exists_bound hK
  obtain ⟨D, hD, hl⟩ := exists_lintegral_le hK hpos p
  have hfin : (ENNReal.ofReal C * D) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)
  refine ⟨((ENNReal.ofReal C * D) ^ (1 / 2 : ℝ)).toNNReal, fun a hs h1 => ?_⟩
  rw [e _ hs, ENNReal.coe_toNNReal hfin, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hc : ∀ j, Measurable fun x : Coord =>
      ENNReal.ofReal (tensorLengthSq (gram x) (nabla (a firstChart) j x)) := fun j => by
    have hn := contDiff_nabla hs j
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold tensorLengthSq
    exact continuous_finsetSum _ fun idx _ => continuous_finsetSum _ fun idx' _ =>
      (continuous_finsetProd _ fun s _ => (contDiff_gram_inv _ _).continuous).mul
        ((hn idx).continuous.dotProduct (hn idx').continuous)
  calc ∫⁻ x in K, ‖F (a firstChart) x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in K, ENNReal.ofReal C * ∑ j ∈ Finset.range (m + 1),
          ENNReal.ofReal (tensorLengthSq (gram x) (nabla (a firstChart) j x)) := by
        refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (tensorLengthSq_bounds x _).1,
          ← ENNReal.ofReal_mul hC, ENNReal.rpow_two, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        exact ENNReal.ofReal_le_ofReal (hb _ x hx)
    _ = ENNReal.ofReal C * ∑ j ∈ Finset.range (m + 1), ∫⁻ x in K,
          ENNReal.ofReal (tensorLengthSq (gram x) (nabla (a firstChart) j x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => hc j]
    _ ≤ ENNReal.ofReal C * (D * 1) := by
        gcongr
        exact (hl a m).trans (by gcongr)
    _ = _ := by rw [mul_one]

theorem isOpen_right : IsOpen {x : Coord | 0 < x 2} :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- The components of a form of class `Ľ²_m` are of class `m` off the surface. -/
theorem isLocalSobolev_of_mem {m : ℕ} {c : spheres.Index → TensorField p}
    (hc : c ∈ spheres.sobolevForms p m) (idx : Fin p → Fin 4) (b : Fin 3) :
    IsLocalSobolev {x | 0 < x 2} m fun x => c firstChart x idx b := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨-, a, ha, hl⟩ := hc
    have hs : ∀ n idx, ContDiff ℝ ∞ fun x =>
        (a n : spheres.Index → TensorField p) firstChart x idx := fun n idx =>
      contDiff_pi.2 fun b => by
        have h := (a n).2.1 firstChart idx b
        rwa [show spheres.coverDomain firstChart = Set.univ from rfl, contDiffOn_univ] at h
    have hs' := fun n => contDiff_pi.1 (hs n idx) b
    have hu : TendstoLocallyUniformly
        (fun n x => (a n : spheres.Index → TensorField p) firstChart x idx b)
        (fun x => c firstChart x idx b) atTop := by
      have h := hl firstChart idx
      rw [show spheres.coverDomain firstChart = Set.univ from rfl,
        tendstoLocallyUniformlyOn_univ] at h
      exact (Pi.uniformContinuous_proj (fun _ : Fin 3 => ℝ) b).comp_tendstoLocallyUniformly h
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (ha.eventually (ge_mem_nhds one_pos))
    refine isLocalSobolev_of_tendsto hs' hu (max N₁ N₂) fun K hKO hK L hL => ?_
    obtain ⟨C, hC⟩ := exists_eLpNorm_pd_le hK (fun x hx => hKO hx) idx b hL
    exact ⟨C, fun n hn => hC ((a n : spheres.Index → TensorField p) - a (max N₁ N₂))
      (fun idx => (hs n idx).sub (hs _ idx))
      (hN (n, _) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩)⟩
  | zero => exact isLocalSobolev_of_contDiff contDiff_const
  | add c d _ _ hc hd => exact hc.add hd
  | smul r c _ hc => exact (isLocalSobolev_of_contDiff contDiff_const).mul isOpen_right hc

/-! ### Iterated primitives of the fourth root -/

/-- The fourth root of the distance from `2`. -/
def fourthRoot (t : ℝ) : ℝ := √√|t - 2|

theorem continuous_fourthRoot : Continuous fourthRoot :=
  (continuous_id.sub continuous_const).abs.sqrt.sqrt

theorem hasDerivAt_fourthRoot {t : ℝ} (ht : 2 < t) :
    HasDerivAt fourthRoot (1 / (4 * √(t - 2) * √√(t - 2))) t := by
  have h0 : 0 < t - 2 := sub_pos.2 ht
  have h1 := (((hasDerivAt_id t).sub_const 2).sqrt h0.ne').sqrt (Real.sqrt_pos.2 h0).ne'
  have h2 : fourthRoot =ᶠ[𝓝 t] fun s => √√(s - 2) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [fourthRoot, abs_of_pos (sub_pos.2 hs)]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  simp only [id]
  field_simp
  norm_num

theorem integrable_deriv_fourthRoot_mul {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : ∀ t ∈ tsupport χ, 2 < t) :
    Integrable fun t => 1 / (4 * √(t - 2) * √√(t - 2)) * χ t := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun t ht => ?_)
    hc.mul_left
  have h0 : 0 < t - 2 := sub_pos.2 (hs t (tsupport_mul_subset_right ht))
  have h1 : Continuous fun t : ℝ => 4 * √(t - 2) * √√(t - 2) := by fun_prop
  exact (continuousAt_const.div h1.continuousAt (by positivity)).mul hχ.continuousAt

/-- Integration by parts against the iterated primitives of the fourth root. -/
theorem integral_iterate_primitive_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : ∀ t ∈ tsupport χ, 2 < t) (j : ℕ) :
    ∫ t, primitive^[j] fourthRoot t * iteratedDeriv (j + 1) χ t =
      (-1) ^ (j + 1) * ∫ t, 1 / (4 * √(t - 2) * √√(t - 2)) * χ t := by
  have hd : ∀ n, ContDiff ℝ ∞ (iteratedDeriv n χ) ∧ HasCompactSupport (iteratedDeriv n χ) := by
    intro n
    induction n with
    | zero => simpa using ⟨hχ, hc⟩
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ⟨(contDiff_infty_iff_deriv.1 ih.1).2, ih.2.deriv⟩
  have hi : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → HasCompactSupport g →
      Integrable (f * g) := fun hf hg hgc =>
    (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  induction j with
  | zero =>
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fourthRoot) (v := χ)
      (fun t ht => hasDerivAt_fourthRoot (hs t ht))
      (fun t _ => (hχ.differentiable (by simp) t).hasDerivAt)
      (hi continuous_fourthRoot (by simpa using (hd 1).1.continuous) hc.deriv)
      (integrable_deriv_fourthRoot_mul hχ.continuous hc hs)
      (hi continuous_fourthRoot hχ.continuous hc)
    simpa [iteratedDeriv_one] using h
  | succ j ih =>
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := primitive^[j + 1] fourthRoot) (v := iteratedDeriv (j + 1) χ)
      (u' := primitive^[j] fourthRoot) (v' := iteratedDeriv (j + 2) χ)
      (fun t _ => by
        rw [Function.iterate_succ_apply']
        exact hasDerivAt_primitive (continuous_iterate_primitive continuous_fourthRoot j) t)
      (fun t _ => by
        rw [iteratedDeriv_succ (n := j + 1)]
        exact ((hd (j + 1)).1.differentiable (by simp) t).hasDerivAt)
      (hi (continuous_iterate_primitive continuous_fourthRoot _) (hd _).1.continuous (hd _).2)
      (hi (continuous_iterate_primitive continuous_fourthRoot _) (hd _).1.continuous (hd _).2)
      (hi (continuous_iterate_primitive continuous_fourthRoot _) (hd _).1.continuous (hd _).2)
    rw [h, ih, pow_succ _ (j + 1)]
    ring

/-- The weak derivative of order `k + 1` of the `k`-th primitive of the fourth root is not square
integrable to the right of `2`. -/
theorem exists_testFunction (k : ℕ) {r : ℝ} (hr : 0 < r) (C D : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc 2 (2 + r) ∧ ∃ t > 0,
      t * C + t⁻¹ * (D * ∫ s, χ s ^ 2) <
        |∫ s, primitive^[k] fourthRoot s * iteratedDeriv (k + 1) χ s| := by
  let ψ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hA : 0 < ∫ s, ψ s := ψ.integral_pos
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ : ∃ δ : ℝ, (δ * (C + D * ∫ s, ψ s ^ 2) < (∫ s, ψ s) / 16 ∧
      3 * δ ^ 4 < r) ∧ 0 < δ := by
    have e1 : Tendsto (fun δ : ℝ => δ * (C + D * ∫ s, ψ s ^ 2)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have e2 : Tendsto (fun δ : ℝ => 3 * δ ^ 4) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact ((((e1.eventually (gt_mem_nhds (by positivity))).and
      (e2.eventually (gt_mem_nhds hr))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  let χ : ℝ → ℝ := fun s => ψ ((s - 2) / δ ^ 4)
  have hχ : ContDiff ℝ ∞ χ := ψ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hsupp : tsupport χ ⊆ Set.Icc (2 + δ ^ 4) (2 + 3 * δ ^ 4) := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    have h : (s - 2) / δ ^ 4 ∈ ball (2 : ℝ) 1 := ψ.support_eq ▸ hs
    rw [mem_ball, Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at h
    constructor <;> linarith
  have hc : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hsupp
  have hint : ∀ f : ℝ → ℝ, ∫ s, f ((s - 2) / δ ^ 4) = δ ^ 4 * ∫ s, f s := fun f => by
    rw [integral_sub_right_eq_self (fun s => f (s / δ ^ 4)), Measure.integral_comp_div,
      abs_of_pos (by positivity), smul_eq_mul]
  have hs : ∀ t ∈ tsupport χ, 2 < t := fun t ht => by
    have : 0 < δ ^ 4 := by positivity
    linarith [(hsupp ht).1]
  refine ⟨χ, hχ, hsupp.trans (Set.Icc_subset_Icc (by simp; positivity) (by linarith)), δ ^ 2,
    by positivity, ?_⟩
  rw [integral_iterate_primitive_mul hχ hc hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    hint fun s => ψ s ^ 2]
  have hlow : δ * ((∫ s, ψ s) / 16) ≤ ∫ t, 1 / (4 * √(t - 2) * √√(t - 2)) * χ t := by
    have e : δ * ((∫ s, ψ s) / 16) = ∫ t, 1 / (16 * δ ^ 3) * χ t := by
      rw [integral_const_mul, hint fun s => ψ s]
      field_simp
    rw [e]
    refine integral_mono ((hχ.continuous.integrable_of_hasCompactSupport hc).const_mul _)
      (integrable_deriv_fourthRoot_mul hχ.continuous hc hs) fun t => ?_
    by_cases ht : t ∈ tsupport χ
    · have h3 : √(t - 2) ≤ 2 * δ ^ 2 :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [(hsupp ht).2, pow_pos hδ 4]⟩
      have h4 : √√(t - 2) ≤ 2 * δ :=
        Real.sqrt_le_iff.2 ⟨by positivity, h3.trans (by nlinarith [pow_pos hδ 2])⟩
      have h0 : 0 < t - 2 := sub_pos.2 (hs t ht)
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) ψ.nonneg
      have := mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)
      linarith [show 2 * δ ^ 2 * (2 * δ) = 4 * δ ^ 3 by ring]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  refine lt_of_lt_of_le ?_ (hlow.trans (le_abs_self _))
  calc δ ^ 2 * C + (δ ^ 2)⁻¹ * (D * (δ ^ 4 * ∫ s, ψ s ^ 2))
      = δ * (δ * (C + D * ∫ s, ψ s ^ 2)) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left h1 hδ

theorem pd_replicate_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {ζ : Coord → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (h0 : ∀ x (t : ℝ), ζ (x + t • Pi.single 0 1) = ζ x) :
    ∀ m, pd (List.replicate m 0) (fun x => χ (x 0) * ζ x) = fun x => iteratedDeriv m χ (x 0) * ζ x
  | 0 => by simp [pd]
  | m + 1 => funext fun x => by
    have hm : ContDiff ℝ ∞ (iteratedDeriv m χ) := by
      rw [iteratedDeriv_eq_iterate]; exact hχ.iterate_deriv m
    have hd : ContDiff ℝ ∞ fun x : Coord => iteratedDeriv m χ (x 0) * ζ x :=
      (hm.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).mul hζ
    rw [List.replicate_succ, pd, pd_replicate_mul hχ hζ h0 m, partialDeriv,
      ← (differentiableAt_of_contDiff hd x).lineDeriv_eq_fderiv, lineDeriv, iteratedDeriv_succ]
    simp only [h0, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [deriv_mul_const_field, deriv_comp_const_add, add_zero]

theorem integral_mul_comp (f f₁ f₂ f₃ : ℝ → ℝ) :
    ∫ x : Coord, f (x 0) * (f₁ (x 1) * f₂ (x 2) * f₃ (x 3)) =
      (∫ t, f t) * ((∫ t, f₁ t) * (∫ t, f₂ t) * ∫ t, f₃ t) := by
  simpa [Fin.prod_univ_four, mul_assoc] using
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 4 => ℝ) ![f, f₁, f₂, f₃]

/-- The `k`-th primitive of the fourth root, as a function of the first coordinate, is not of class
`k + 1`. -/
theorem not_isLocalSobolev {k : ℕ} {r : ℝ} (hr : 0 < r) {O : Set Coord}
    (hO : closedBall (![2, 0, 1, 0] : Coord) r ⊆ O) {u : Coord → ℝ}
    (hu : ∀ x ∈ closedBall (![2, 0, 1, 0] : Coord) r, u x = primitive^[k] fourthRoot (x 0)) :
    ¬ IsLocalSobolev O (k + 1) u := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_weak_bound hO (isCompact_closedBall _ _)
    (L := List.replicate (k + 1) 0) (by simp)
  let η : ∀ c : ℝ, ContDiffBump c := fun c => ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ζ : Coord → ℝ := fun x => η 0 (x 1) * η 1 (x 2) * η 0 (x 3)
  have hζ : ContDiff ℝ ∞ ζ :=
    (((η 0).contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 4))).mul
      ((η 1).contDiff.comp (contDiff_apply ℝ ℝ (2 : Fin 4)))).mul
        ((η 0).contDiff.comp (contDiff_apply ℝ ℝ (3 : Fin 4)))
  let a : ℝ := (∫ t, η 0 t) * (∫ t, η 1 t) * ∫ t, η 0 t
  let b : ℝ := (∫ t, η 0 t ^ 2) * (∫ t, η 1 t ^ 2) * ∫ t, η 0 t ^ 2
  have ha : 0 < a := mul_pos (mul_pos (η 0).integral_pos (η 1).integral_pos) (η 0).integral_pos
  obtain ⟨χ, hχ, hs, t, ht, hlt⟩ := exists_testFunction k hr (C / a) (b / a)
  have hφ : ContDiff ℝ ∞ fun x : Coord => χ (x 0) * ζ x :=
    (hχ.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).mul hζ
  have hη : ∀ c s : ℝ, η c s ≠ 0 → dist s c ≤ r := fun c s hs =>
    (mem_ball.1 ((η c).support_eq ▸ hs : s ∈ ball c r)).le
  have hsφ : tsupport (fun x : Coord => χ (x 0) * ζ x) ⊆ closedBall ![2, 0, 1, 0] r := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h0 := hs (subset_closure (left_ne_zero_of_mul hx : χ (x 0) ≠ 0))
    have hz : ζ x ≠ 0 := right_ne_zero_of_mul hx
    refine (dist_pi_le_iff hr.le).2 fun s => ?_
    fin_cases s
    · exact abs_le.2 ⟨by simp; linarith [h0.1], by simp; linarith [h0.2]⟩
    · exact hη 0 _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
    · exact hη 1 _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
    · exact hη 0 _ (right_ne_zero_of_mul hz)
  have hb := hC _ hφ hsφ t ht
  have e1 : ∫ x : Coord, u x * pd (List.replicate (k + 1) 0) (fun x => χ (x 0) * ζ x) x =
      (∫ s, primitive^[k] fourthRoot s * iteratedDeriv (k + 1) χ s) * a := by
    rw [← integral_mul_comp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e := congrFun (pd_replicate_mul hχ hζ (fun x t => by simp [ζ]) (k + 1)) x
    refine Eq.trans ?_ (mul_assoc _ _ _).symm
    change u x * _ = _ * (iteratedDeriv (k + 1) χ (x 0) * ζ x)
    rw [← e]
    by_cases hx : x ∈ closedBall (![2, 0, 1, 0] : Coord) r
    · rw [hu x hx]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsφ (tsupport_pd_subset _ _ h)), mul_zero,
        mul_zero]
  have e2 : ∫ x : Coord, (χ (x 0) * ζ x) ^ 2 = (∫ s, χ s ^ 2) * b := by
    simp only [ζ, mul_pow]
    exact integral_mul_comp (fun s => χ s ^ 2) (fun s => η 0 s ^ 2) (fun s => η 1 s ^ 2)
      fun s => η 0 s ^ 2
  rw [e1, e2, abs_mul, abs_of_pos ha] at hb
  have := mul_lt_mul_of_pos_right hlt ha
  refine absurd hb (not_le.2 (lt_of_eq_of_lt ?_ this))
  field_simp

/-- The exact form with the profile `h` is the derivative of the profile near the point
`(2, 0, 1, 0)` of the first chart. -/
theorem exists_field_eq {h h' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (h' t) t) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ closedBall (![2, 0, 1, 0] : Coord) r,
      field h firstChart x ![0] 2 = h' (x 0) := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (potential_eventuallyEq h).eventuallyEq_nhds
  refine ⟨min r (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
  have hd : HasFDerivAt (fun x : Coord => h (x 0))
      (h' (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun x : Coord => x 0) x (hh _)
      (hasFDerivAt_apply (0 : Fin 4) x)
  have he := (hb (closedBall_subset_closedBall (min_le_left _ _) hx)).fderiv_eq (𝕜 := ℝ)
  rw [field, partialDeriv]
  change (fderiv ℝ (potential h firstChart) x _ • axisVec) 2 = _
  rw [show fderiv ℝ (potential h firstChart) x = _ from he, hd.fderiv]
  simp [axisVec]

/-- The exact form whose profile is the `(k + 1)`-st primitive of the fourth root has a component
that is not of class `k + 1`. -/
theorem not_isLocalSobolev_field (k : ℕ) : ¬ IsLocalSobolev {x | 0 < x 2} (k + 1)
    fun x => field (primitive^[k + 1] fourthRoot) firstChart x ![0] 2 := by
  obtain ⟨r, hr, h1, he⟩ := exists_field_eq (h := primitive^[k + 1] fourthRoot)
    (h' := primitive^[k] fourthRoot) fun t => by
      rw [Function.iterate_succ_apply']
      exact hasDerivAt_primitive (continuous_iterate_primitive continuous_fourthRoot k) t
  refine not_isLocalSobolev hr (fun x hx => ?_) he
  have := abs_le.1 ((dist_pi_le_iff hr.le).1 hx 2)
  simp at this
  exact (by linarith [this.1] : 0 < x 2)

/-- That form is not of class `Ľ²_{k + 1}`. -/
theorem field_notMem (k : ℕ) :
    field (primitive^[k + 1] fourthRoot) ∉ spheres.sobolevForms 1 (k + 1) := fun h =>
  not_isLocalSobolev_field k (isLocalSobolev_of_mem h ![0] 2)

/-! ### Gauge transformations -/

/-- The four coordinates of a quaternion. -/
def coordinate : Fin 4 → ℍ[ℝ] →ₗ[ℝ] ℝ :=
  ![QuaternionAlgebra.reₗ _ _ _, QuaternionAlgebra.imIₗ _ _ _, QuaternionAlgebra.imJₗ _ _ _,
    QuaternionAlgebra.imKₗ _ _ _]

/-- The Sobolev norm of the real parts is part of the gauge distance. -/
theorem sobolevNormSq_re_le (m : ℕ) (g h : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1) :
    spheres.sobolevNormSq m (fun i r (_ : Fin 0 → Fin 4) =>
      ![(g i r : ℍ[ℝ]).re - (h i r : ℍ[ℝ]).re, 0, 0]) ≤ spheres.gaugeDistSq m g h := by
  rw [ConeBundle.gaugeDistSq, ConeBundle.sobolevNormSq, ← Nat.range_succ_eq_Iic]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) le_self_add
  have e : spheres.energyDensity l (fun i r (_ : Fin 0 → Fin 4) =>
      ![(g i r : ℍ[ℝ]).re - (h i r : ℍ[ℝ]).re, 0, 0]) =
        spheres.scalarEnergyDensity l fun i r => (g i r : ℍ[ℝ]).re - (h i r : ℍ[ℝ]).re := by
    funext x
    simp only [ConeBundle.energyDensity, ConeBundle.scalarEnergyDensity, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rfl
  rw [e]

theorem contDiff_coordinate {g : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1}
    (hg : g ∈ spheres.smoothGaugeGroup) (s : Fin 4) :
    ContDiff ℝ ∞ fun x => coordinate s (g firstChart x) := by
  have h := hg.1 firstChart
  rw [show spheres.coverDomain firstChart = Set.univ from rfl, contDiffOn_univ] at h
  exact (coordinate s).toContinuousLinearMap.contDiff.comp h

/-- The gauge distance bounds the derivatives of the difference of two gauge transformations. -/
theorem exists_eLpNorm_coordinate_le {K : Set Coord} (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < x 2)
    (s : Fin 4) {m : ℕ} {L : List (Fin 4)} (hL : L.length ≤ m) :
    ∃ C : ℝ≥0, ∀ g ∈ spheres.smoothGaugeGroup, ∀ h ∈ spheres.smoothGaugeGroup,
      spheres.gaugeDistSq m g h ≤ 1 →
        eLpNorm (pd L fun x => coordinate s (g firstChart x) - coordinate s (h firstChart x)) 2
          (volume.restrict K) ≤ C := by
  induction s using Fin.cases with
  | zero =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_pd_le hK hpos ![] 0 hL
    refine ⟨C, fun g hg h hh hd => ?_⟩
    have h1 := hC (fun i r _ => ![(g i r : ℍ[ℝ]).re - (h i r : ℍ[ℝ]).re, 0, 0])
      (fun _ => contDiff_pi.2 fun b => by
        fin_cases b
        exacts [(contDiff_coordinate hg 0).sub (contDiff_coordinate hh 0), contDiff_const,
          contDiff_const]) ((sobolevNormSq_re_le m g h).trans hd)
    exact h1
  | succ b =>
    have hv : ∀ g ∈ spheres.smoothGaugeGroup, ContDiff ℝ ∞ fun x => imVector (g firstChart x) :=
      fun g hg => contDiff_pi.2 fun b => by
        fin_cases b
        exacts [contDiff_coordinate hg 1, contDiff_coordinate hg 2, contDiff_coordinate hg 3]
    obtain ⟨C, hC⟩ := exists_eLpNorm_pd_le hK hpos ![] b hL
    refine ⟨C, fun g hg h hh hd => ?_⟩
    have h1 := hC (fun i r _ => imVector (g i r) - imVector (h i r))
      (fun _ => (hv g hg).sub (hv h hh)) (le_add_self.trans hd)
    fin_cases b <;> exact h1

/-- The coordinates of a gauge transformation of class `Ľ²_m` are of class `m` off the surface. -/
theorem isLocalSobolev_coordinate {m : ℕ} {g : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1}
    (hg : g ∈ sobolevGaugeGroup spheres m) :
    ∀ s, IsLocalSobolev {x | 0 < x 2} m fun x => coordinate s (g firstChart x) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨-, gs, ha, hl⟩ := hg
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (ha.eventually (ge_mem_nhds one_pos))
    intro s
    refine isLocalSobolev_of_tendsto (fun n => contDiff_coordinate (gs n).2 s) ?_ (max N₁ N₂)
      fun K hKO hK L hL => ?_
    · have h := hl firstChart
      rw [show spheres.coverDomain firstChart = Set.univ from rfl,
        tendstoLocallyUniformlyOn_univ] at h
      exact (coordinate s).toContinuousLinearMap.uniformContinuous.comp_tendstoLocallyUniformly h
    · obtain ⟨C, hC⟩ := exists_eLpNorm_coordinate_le hK (fun x hx => hKO hx) s hL
      exact ⟨C, fun n hn => hC _ (gs n).2 _ (gs (max N₁ N₂)).2
        (hN (n, max N₁ N₂) ⟨(le_max_left N₁ N₂).trans hn, le_max_right N₁ N₂⟩)⟩
  | one => exact fun s => isLocalSobolev_of_contDiff (contDiff_const (c := coordinate s 1))
  | mul g h _ _ hg hh =>
    have H : ∀ s t, IsLocalSobolev {x | 0 < x 2} m fun x =>
        coordinate s (g firstChart x) * coordinate t (h firstChart x) := fun s t =>
      (hg s).mul isOpen_right (hh t)
    intro s
    fin_cases s
    · exact (((H 0 0).sub isOpen_right (H 1 1)).sub isOpen_right (H 2 2)).sub isOpen_right (H 3 3)
        |>.congr fun x => Quaternion.re_mul _ _
    · exact (((H 0 1).add (H 1 0)).add (H 2 3)).sub isOpen_right (H 3 2)
        |>.congr fun x => Quaternion.imI_mul _ _
    · exact (((H 0 2).sub isOpen_right (H 1 3)).add (H 2 0)).add (H 3 1)
        |>.congr fun x => Quaternion.imJ_mul _ _
    · exact (((H 0 3).add (H 1 2)).sub isOpen_right (H 2 1)).add (H 3 0)
        |>.congr fun x => Quaternion.imK_mul _ _
  | inv g _ hg =>
    have hinv : ∀ u : sphere (0 : ℍ[ℝ]) 1, ((u⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (u : ℍ[ℝ]) :=
      fun u => by
        have hu : ‖(u : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        rw [Metric.unitSphere.coe_inv, inv_eq_of_mul_eq_one_right]
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
        simp
    have H : ∀ s, IsLocalSobolev {x | 0 < x 2} m fun x => 0 - coordinate s (g firstChart x) :=
      fun s => (isLocalSobolev_of_contDiff contDiff_const).sub isOpen_right (hg s)
    intro s
    fin_cases s
    · exact (hg 0).congr fun x => (congrArg (coordinate 0) (hinv _)).trans (Quaternion.re_star _)
    · exact (H 1).congr fun x => (congrArg (coordinate 1) (hinv _)).trans
        ((Quaternion.imI_star _).trans (zero_sub _).symm)
    · exact (H 2).congr fun x => (congrArg (coordinate 2) (hinv _)).trans
        ((Quaternion.imJ_star _).trans (zero_sub _).symm)
    · exact (H 3).congr fun x => (congrArg (coordinate 3) (hinv _)).trans
        ((Quaternion.imK_star _).trans (zero_sub _).symm)

/-- A smooth function with the sine `t` for small `t`. -/
theorem exists_angle :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ ∀ t ∈ closedBall (0 : ℝ) (1 / 4), Real.sin (α t) = t := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun t => Real.arcsin t * ψ t, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ tsupport ψ
    · rw [ψ.tsupport_eq, mem_closedBall, Real.dist_0_eq_abs, abs_le] at ht
      exact (Real.contDiffAt_arcsin (by simp [ψ] at ht; linarith) (by simp [ψ] at ht; linarith)).mul
        ψ.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 ht).mono fun s hs => by simp [hs])
  · simp only [ψ.one_of_mem_closedBall ht, mul_one]
    rw [mem_closedBall, Real.dist_0_eq_abs, abs_le] at ht
    exact Real.sin_arcsin (by linarith) (by linarith)

theorem iterate_primitive_fourthRoot_two : ∀ k, primitive^[k] fourthRoot 2 = 0
  | 0 => by simp [fourthRoot]
  | k + 1 => by simp [Function.iterate_succ_apply', primitive]

/-- Some gauge transformation of class `Ľ²_k` is not of class `Ľ²_{k + 1}`. -/
theorem exists_turnField_notMem : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ ∀ k,
    turnField α (primitive^[k] fourthRoot) ∉ sobolevGaugeGroup spheres (k + 1) := by
  obtain ⟨α, hα, hs⟩ := exists_angle
  refine ⟨α, hα, fun k hg => ?_⟩
  have hc : Tendsto (fun x : Coord => primitive^[k] fourthRoot (x 0)) (𝓝 ![2, 0, 1, 0]) (𝓝 0) :=
    ((continuous_iterate_primitive continuous_fourthRoot k).comp (continuous_apply 0)).tendsto' _ _
      (iterate_primitive_fourthRoot_two k)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((potential_eventuallyEq (primitive^[k] fourthRoot)).and
      ((hc.eventually (closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))).and
        (isOpen_right.mem_nhds (by simp : (![2, 0, 1, 0] : Coord) ∈ {x : Coord | 0 < x 2}))))
  refine not_isLocalSobolev hr (fun x hx => (hb hx).2.2) (fun x hx => ?_)
    (isLocalSobolev_coordinate hg 3)
  change Real.sin (α (potential _ _ x)) = _
  rw [← hs _ (hb hx).2.1]
  exact congrArg (fun t => Real.sin (α t)) (hb hx).1

end InstantonFloer.SobolevOrder

end
