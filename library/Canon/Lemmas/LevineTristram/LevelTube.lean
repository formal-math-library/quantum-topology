/-
The flow between the levels of a complex function with regular zeros in a slab.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The flow between levels near the zeros in a slab

Let `w` be a smooth complex function on `ℝ³ × ℝ` which is constant `1` far away, does not change
with the height outside the slab `ℝ³ × [0, 1]` and has regular zeros.  A field along which the
derivative of `w` is `1`, horizontal outside the slab, gives a flow which adds real numbers to
small values of `w` and keeps the height outside the slab.

## Main results

* `Knot.exists_levelFlow`: the flow.
-/

open Set Filter
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace Knot

/-- Of finitely many complex numbers which span the plane over `ℝ`, a real combination which
equals a positive multiple of `1`, with coefficients polynomial in them. -/
theorem sum_re_conj_mul_smul {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (hu : ∀ z : ℂ, (∀ i, (conj (u i) * z).re = 0) → z = 0) :
    0 < (∑ i, Complex.normSq (u i)) ^ 2 - Complex.normSq (∑ i, u i ^ 2) ∧
      ∑ i, (conj (u i) * (2 * ((∑ j, Complex.normSq (u j) : ℝ) - ∑ j, u j ^ 2))).re • u i =
        (((∑ i, Complex.normSq (u i)) ^ 2 - Complex.normSq (∑ i, u i ^ 2) : ℝ) : ℂ) := by
  set A : ℝ := ∑ i, Complex.normSq (u i)
  set B : ℂ := ∑ i, u i ^ 2
  have hop : ∀ z : ℂ, ∑ i, (conj (u i) * z).re • u i = (A * z + B * conj z) / 2 := fun z => by
    simp only [A, B, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul, Complex.re_eq_add_conj, Complex.normSq_eq_conj_mul_self, map_mul,
      Complex.conj_conj]
    ring
  have hquad : ∀ z : ℂ, (conj ((A * z + B * conj z) / 2) * z).re =
      ∑ i, (conj (u i) * z).re ^ 2 := fun z => by
    rw [← hop, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, sq]
  refine ⟨lt_of_le_of_ne ?_ fun h0 => ?_, ?_⟩
  · have hB : ‖B‖ ≤ A := (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ => by
      rw [norm_pow, Complex.normSq_eq_norm_sq]
    rw [sub_nonneg, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hB 2
  · have hD : (A : ℂ) ^ 2 - B * conj B = 0 := by
      rw [Complex.mul_conj]; exact_mod_cast h0.symm
    have hker : ∀ a : ℂ, (A : ℂ) * a - B * conj a = 0 := fun a => hu _ <| by
      have := hquad (A * a - B * conj a)
      rw [show ((A : ℂ) * (A * a - B * conj a) + B * conj (A * a - B * conj a)) / 2 =
        ((A : ℂ) ^ 2 - B * conj B) * a / 2 by simp; ring, hD] at this
      simp only [zero_mul, zero_div, map_zero, Complex.zero_re] at this
      exact fun i => pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 this.symm i
          (Finset.mem_univ i)
    have h1 := hker 1
    have h2 := hker Complex.I
    simp only [map_one, mul_one, Complex.conj_I] at h1 h2
    have hA : A = 0 := by
      have : (A : ℂ) * Complex.I = 0 := by linear_combination (h2 + Complex.I * h1) / 2
      simpa [Complex.I_ne_zero] using this
    refine one_ne_zero (hu 1 fun i => ?_)
    have : u i = 0 := Complex.normSq_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 hA i
        (Finset.mem_univ i)
    simp [this]
  · rw [hop, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofNat, Complex.ofReal_sub,
      Complex.ofReal_pow, ← Complex.mul_conj]
    ring

/-- The frame of `ℝ³ × ℝ`. -/
def slabFrame : Option (Fin 3) → (EuclideanSpace ℝ (Fin 3) × ℝ)
  | some i => (EuclideanSpace.single i 1, 0)
  | none => (0, 1)

/-- A vector is the combination of the frame with its coordinates. -/
theorem sum_smul_slabFrame (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ∑ i, v.1 i • slabFrame (some i) + v.2 • slabFrame none = v := by
  refine Prod.ext ?_ ?_
  · ext j
    fin_cases j <;> simp [slabFrame, Fin.sum_univ_three]
  · simp [slabFrame, Fin.sum_univ_three]

/-- A surjective map to the plane sends the frame to numbers which span it. -/
theorem eq_zero_of_forall_re_conj_mul {L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℂ}
    (hL : Function.Surjective L) {z : ℂ}
    (hz : ∀ i, (conj (L (slabFrame i)) * z).re = 0) : z = 0 := by
  obtain ⟨v, hv⟩ := hL z
  have h : (conj (L v) * z).re = 0 := by
    conv_lhs => rw [← sum_smul_slabFrame v]
    simp only [map_add, map_sum, map_smul, add_mul, Finset.sum_mul, Complex.add_re, Complex.re_sum,
      Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, hz,
      mul_zero, Finset.sum_const_zero, add_zero]
  rw [hv, mul_comm, Complex.mul_conj, Complex.ofReal_re] at h
  exact Complex.normSq_eq_zero.1 h

/-- **A field along which `w` moves at unit speed.**  Where the differential is surjective, a
function `a` supported there gives a field `Y` with `dw(Y) = a`; the field is horizontal where
`w` does not change with the height. -/
theorem exists_levelField {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {a : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hsupp : ∀ p, p ∈ tsupport a → Function.Surjective (fderiv ℝ w p)) :
    ∃ Y : EuclideanSpace ℝ (Fin 3) × ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ), ContDiff ℝ ∞ Y ∧ (∀ p,
        p ∉ tsupport a → Y p = 0) ∧
      (∀ p, fderiv ℝ w p (Y p) = (a p : ℂ)) ∧
      ∀ p, fderiv ℝ w p (0, 1) = 0 → (Y p).2 = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin 3) → (EuclideanSpace ℝ (Fin 3) × ℝ) → ℂ, u = fun i p =>
      fderiv ℝ w p (slabFrame i) :=
    ⟨_, rfl⟩
  have hus : ∀ i, ContDiff ℝ ∞ (u i) := fun i => by
    rw [hu]; exact (hw.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, D = fun p =>
      (∑ i, Complex.normSq (u i p)) ^ 2 - Complex.normSq (∑ i, u i p ^ 2) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, z = fun p =>
      2 * ((∑ j, Complex.normSq (u j p) : ℝ) - ∑ j, u j p ^ 2) := ⟨_, rfl⟩
  have hns : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p =>
      Complex.normSq (f p) :=
    fun hf => by
      simp_rw [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hf)).add
        ((Complex.imCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hf))
  have hDs : ContDiff ℝ ∞ D := by
    rw [hD]
    exact ((ContDiff.sum fun i _ => hns (hus i)).pow 2).sub
      (hns (ContDiff.sum fun i _ => (hus i).pow 2))
  have hzs : ContDiff ℝ ∞ z := by
    rw [hz]
    simp only [← Complex.ofRealCLM_apply]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (ContDiff.sum fun i _ => hns (hus i))).sub (ContDiff.sum fun i _ => (hus i).pow 2))
  have halg : ∀ p, p ∈ tsupport a → 0 < D p ∧
      fderiv ℝ w p (∑ i, (conj (u i p) * z p).re • slabFrame i) = (D p : ℂ) := fun p hp => by
    have h := sum_re_conj_mul_smul (fun i => u i p) fun x hx => by
      subst hu; exact eq_zero_of_forall_re_conj_mul (hsupp p hp) hx
    subst hD hz
    refine ⟨h.1, ?_⟩
    rw [map_sum, ← h.2]
    simp only [map_smul, hu]
  have hq : ContDiff ℝ ∞ fun p => a p / D p := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport a
    · exact ha.contDiffAt.div hDs.contDiffAt (halg p hp).1.ne'
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hp] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_div]
  refine ⟨fun p => (a p / D p) • ∑ i, (conj (u i p) * z p).re • slabFrame i,
    hq.smul (ContDiff.sum fun i _ => ((Complex.reCLM.contDiff.comp
      ((Complex.conjCLE.contDiff.comp (hus i)).mul hzs))).smul contDiff_const),
    fun p hp => ?_, fun p => ?_, fun p hp => ?_⟩
  · simp [image_eq_zero_of_notMem_tsupport hp]
  · by_cases hp : p ∈ tsupport a
    · rw [map_smul, (halg p hp).2, Complex.real_smul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (halg p hp).1.ne']
    · simp [image_eq_zero_of_notMem_tsupport hp]
  · have h0 : u none p = 0 := by rw [hu]; exact hp
    simp [Fintype.sum_option, h0, slabFrame, Prod.snd_sum]

/-- The surjective linear maps to the plane form an open set. -/
theorem isOpen_surjective_toComplex : IsOpen {L : (EuclideanSpace ℝ (Fin 3) × ℝ)
    →L[ℝ] ℂ | Function.Surjective L} := by
  refine isOpen_iff_mem_nhds.2 fun L₀ (hL₀ : Function.Surjective L₀) => ?_
  obtain ⟨v, hv⟩ := hL₀ 1
  obtain ⟨v', hv'⟩ := hL₀ Complex.I
  let d : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℂ) → ℝ := fun L =>
      (L v).re * (L v').im - (L v).im * (L v').re
  have hd : Continuous d := by
    have h : ∀ x, Continuous fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℂ => L x := fun x =>
        (continuous_eval_const x)
    exact ((Complex.continuous_re.comp (h v)).mul (Complex.continuous_im.comp (h v'))).sub
      ((Complex.continuous_im.comp (h v)).mul (Complex.continuous_re.comp (h v')))
  filter_upwards [hd.continuousAt.eventually_ne (show d L₀ ≠ 0 by simp [d, hv, hv'])] with L hL z
  refine ⟨((z.re * (L v').im - z.im * (L v').re) / d L) • v +
    (((L v).re * z.im - (L v).im * z.re) / d L) • v', ?_⟩
  rw [map_add, map_smul, map_smul]
  refine Complex.ext ?_ ?_ <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      field_simp
      simp only [d]
      ring

/-- The differential of a function which does not change with the height on a side kills the
vertical vector there. -/
theorem fderiv_vertical_eq_zero {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (h₀ : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (h₁ : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 ≤ 0 ∨ 1 ≤ p.2) : fderiv ℝ w p (0, 1) = 0 := by
  obtain ⟨x, t⟩ := p
  have hd := ((hw.differentiable (by simp) (x, t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  rcases hp with h | h
  · exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic t) (w (x, 0))).congr
        (fun s hs => h₀ x s (le_trans hs h)) (h₀ x t h))
  · exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici t) (w (x, 1))).congr
        (fun s hs => h₁ x s (le_trans h hs)) (h₁ x t h))

/-- **The flow between the small levels.** -/
theorem exists_levelFlow {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (h₀ : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (h₁ : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hreg : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) :
    ∃ (δ : ℝ) (Θ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) → (EuclideanSpace ℝ (Fin 3) × ℝ)), 0 < δ ∧
        Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => Θ q.1 q.2) ∧
      (∀ p, Θ 0 p = p) ∧ (∀ r s p, Θ (r + s) p = Θ r (Θ s p)) ∧
      (∀ s p, (p.2 ≤ 0 ∨ 1 ≤ p.2) → (Θ s p).2 = p.2) ∧
      (∀ s p, p.2 ∈ Icc (0 : ℝ) 1 → (Θ s p).2 ∈ Icc (0 : ℝ) 1) ∧
      ∀ s p, p.2 ∈ Icc (-1 : ℝ) 2 → |(w p).im| ≤ δ → |(w p).re| ≤ δ → |(w p).re + s| ≤ δ →
        w (Θ s p) = w p + s := by
  obtain ⟨R, hR⟩ := hfar
  obtain ⟨β, hβ, hβ1, hβ0⟩ := IsotopyFlow.exists_contDiff_cutoff
  have hdw : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  -- the numbers near `0` are regular values in the strip
  obtain ⟨η, hη, hη1, hηreg⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      p.2 ∈ Icc (-2 : ℝ) 3 →
      ‖w p‖ ≤ η → Function.Surjective (fderiv ℝ w p) := by
    let Z : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (-2 : ℝ) 3) ∩
      fderiv ℝ w ⁻¹' {L | Function.Surjective L}ᶜ
    have hZ : IsCompact Z := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (isOpen_surjective_toComplex.isClosed_compl.preimage hdw)
    obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ p ∈ Z, η < ‖w p‖ := by
      rcases Z.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
      · obtain ⟨q, hq, hmin⟩ := hZ.exists_isMinOn hne hw.continuous.norm.continuousOn
        have h0 : 0 < ‖w q‖ := norm_pos_iff.2 fun h => hq.2 (hreg q h)
        exact ⟨‖w q‖ / 2, half_pos h0, fun p hp => (half_lt_self h0).trans_le (hmin hp)⟩
    refine ⟨min η (1 / 2), lt_min hη (by norm_num), min_le_right _ _, fun p hp hwp => ?_⟩
    by_contra hns
    have hpR : ‖p.1‖ ≤ R := le_of_not_ge fun h => by
      rw [hR p.1 p.2 h, norm_one] at hwp
      linarith [min_le_right η (1 / 2)]
    exact absurd (hwp.trans (min_le_left _ _))
      (not_le.2 (hη' p ⟨⟨by simpa using hpR, hp⟩, hns⟩))
  set δ := η / 4 with hδ
  let χ : ContDiffBump (0 : ℝ) := ⟨δ, η / 2, by positivity, by linarith⟩
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, a = fun p =>
      χ (w p).re * χ (w p).im * β p.2 := ⟨_, rfl⟩
  have has : ContDiff ℝ ∞ a := by
    rw [ha]
    exact ((χ.contDiff.comp (Complex.reCLM.contDiff.comp hw)).mul
      (χ.contDiff.comp (Complex.imCLM.contDiff.comp hw))).mul (hβ.comp contDiff_snd)
  have hsub : tsupport a ⊆ {p | p.2 ∈ Icc (-2 : ℝ) 3 ∧ ‖w p‖ ≤ η} := by
    refine closure_minimal (fun p hp => ?_)
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le hw.continuous.norm continuous_const))
    simp only [ha, Function.mem_support, mul_ne_zero_iff] at hp
    refine ⟨by_contra fun h => hp.2 (hβ0 _ h), ?_⟩
    have h1 : ∀ y : ℝ, χ y ≠ 0 → |y| < η / 2 := fun y hy => by
      have : y ∈ Metric.ball (0 : ℝ) (η / 2) := by
        rw [← χ.support_eq]; exact hy
      simpa [Real.norm_eq_abs] using this
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h1 _ hp.1.1, h1 _ hp.1.2])
  obtain ⟨Y, hY, hY0, hYw, hYv⟩ :=
    exists_levelField hw has fun p hp => hηreg p (hsub hp).1 (hsub hp).2
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (-2 : ℝ) 3) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hYK : ∀ p, p ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (-2 : ℝ) 3 →
      Y p = 0 := fun p hp => hY0 p fun h => hp ⟨by
    by_contra h'
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h'
    have := (hsub h).2
    rw [hR p.1 p.2 h'.le, norm_one] at this
    linarith, (hsub h).1⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘint, hΘadd, -, -, -⟩ :=
    Manifold.exists_contMDiff_flow (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)))
        (M := (EuclideanSpace ℝ (Fin 3) × ℝ)) (v := Y)
      (contMDiff_vectorSpace_iff_contDiff.2 hY) hK
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hYK
  have hder : ∀ p t, HasDerivAt (fun t => Θ t p) (Y (Θ t p)) t := fun p t => by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact (hΘint p t).hasFDerivAt
  -- the height is fixed outside the slab
  obtain ⟨C, hC⟩ := hY.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hK hYK) (by simp)
  have hvert : ∀ s p, (p.2 ≤ 0 ∨ 1 ≤ p.2) → (Θ s p).2 = p.2 := fun s p hp => by
    have h := ODE_solution_unique_univ (v := fun t r => (Y ((Θ t p).1, r)).2)
      (s := fun _ => univ) (K := C) (f := fun t => (Θ t p).2) (g := fun _ => p.2) (t₀ := 0)
      (fun t => (LipschitzWith.of_dist_le_mul fun r r' => ?_).lipschitzOnWith)
      (fun t => ⟨((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          ℝ).hasFDerivAt.comp_hasDerivAt
        t (hder p t) :), mem_univ _⟩)
      (fun t => ⟨?_, mem_univ _⟩) (by simp [hΘ0])
    · exact congrFun h s
    · calc dist (Y ((Θ t p).1, r)).2 (Y ((Θ t p).1, r')).2
          ≤ dist (Y ((Θ t p).1, r)) (Y ((Θ t p).1, r')) := le_max_right _ _
        _ ≤ C * dist ((Θ t p).1, r) ((Θ t p).1, r') := hC.dist_le_mul _ _
        _ = C * dist r r' := by simp [Prod.dist_eq]
    · rw [hYv _ (fderiv_vertical_eq_zero hw h₀ h₁ (p := ((Θ t p).1, p.2)) hp)]
      exact hasDerivAt_const t p.2
  have hback : ∀ s p, Θ (-s) (Θ s p) = p := fun s p => by
    rw [← hΘadd, neg_add_cancel, hΘ0]
  have hslab : ∀ s p, p.2 ∈ Icc (0 : ℝ) 1 → (Θ s p).2 ∈ Icc (0 : ℝ) 1 := fun s p hp => by
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · have h' := hvert (-s) (Θ s p) (Or.inl h.le)
      rw [hback] at h'
      linarith [hp.1]
    · have h' := hvert (-s) (Θ s p) (Or.inr h.le)
      rw [hback] at h'
      linarith [hp.2]
  have hstrip : ∀ s p, p.2 ∈ Icc (-1 : ℝ) 2 → (Θ s p).2 ∈ Icc (-1 : ℝ) 2 := fun s p hp => by
    by_cases h : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rwa [hvert s p h]
    · simp only [not_or, not_le] at h
      obtain ⟨a, b⟩ := hslab s p ⟨h.1.le, h.2.le⟩
      exact ⟨by linarith, by linarith⟩
  refine ⟨δ, Θ, by positivity, hΘ.continuous, hΘ0, hΘadd, hvert, hslab,
    fun s p hp him hre hres => ?_⟩
  have hwd : ∀ t, HasDerivAt (fun t => w (Θ t p)) ((a (Θ t p) : ℝ) : ℂ) t := fun t => by
    rw [← hYw]
    exact (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hder p t)
  have himd : ∀ t, HasDerivAt (fun t => (w (Θ t p)).im) 0 t := fun t => by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hwd t)
    simp only [Complex.imCLM_apply, Complex.ofReal_im] at this
    exact this
  have him' : ∀ t, (w (Θ t p)).im = (w p).im := fun t => by
    have := is_const_of_deriv_eq_zero (fun r => (himd r).differentiableAt)
      (fun r => (himd r).deriv) t 0
    rwa [hΘ0] at this
  have hin : ∀ y : ℝ, |y| ≤ δ → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using hy)
  have hre' := Manifold.eq_add_of_hasDerivAt_comp (u := fun t => (w (Θ t p)).re) (χ := χ)
    (c := -δ) (d := δ) (r := s) (fun t => ?_) (fun y => χ.nonneg) (fun y => χ.le_one)
    (fun y hy => hin y (abs_le.2 hy)) (by simpa [hΘ0] using abs_le.1 hre)
    (by simpa [hΘ0] using abs_le.1 hres)
  · refine Complex.ext ?_ (by simpa using him' s)
    simpa [hΘ0] using hre'
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hwd t)
    simp only [Complex.reCLM_apply, Complex.ofReal_re, ha, him', hin _ him,
      hβ1 _ (hstrip t p hp), mul_one] at h
    exact h

end Knot
