/-
Difference quotients of critical connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HarmonicGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Mathlib.Topology.MetricSpace.Sequences
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr

/-!
# Difference quotients of critical connections

Let a perturbation of the Chern-Simons function depend on finitely many coefficients: it is the sum
of a fixed one and of a linear combination of functions of slice terms.  If critical connections for
a sequence of coefficients converge, then after gauge transformations their differences from the
limit, divided by their size, tend to a solution of the linearised equation, which does not vanish.

The gauge is harmonic up to terms of second order, so the linearised equation holds for the
quotients up to terms which tend to zero.  The extended Hessian is a solvable operator, so a
subsequence converges.

## Main results

* `SpectralFlow.SolvableOperator.exists_subseq_tendsto`: compactness for solvable operators.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_harmonicGauge_seq`: harmonic gauges for a
  sequence of connections.
* `FurtherProofs.Orbifold.SliceTerm.exists_quotient`: the limit of the difference quotients.
-/

open scoped Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory

noncomputable section

/-- **Compactness for solvable operators.**  If the images of a bounded sequence converge, a
subsequence converges to a solution. -/
theorem SpectralFlow.SolvableOperator.exists_subseq_tendsto {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T : Module.End ℝ S} (hT : SpectralFlow.SolvableOperator T) {u : ℕ → S}
    {f : S} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) (h : Tendsto (fun n => T (u n)) atTop (𝓝 f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Tendsto (u ∘ φ) atTop (𝓝 a) ∧ T a = f := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
  obtain ⟨φ, hφ, hC⟩ := hT.exists_cauchySeq_subseq (max C D) u
    (fun n => (hu n).trans (le_max_left _ _))
    fun n => (hD _ (mem_range_self n)).trans (le_max_right _ _)
  have hw (v : S) : Tendsto (fun n => ⟪(u ∘ φ) n, T v⟫) atTop (𝓝 ⟪f, v⟫) := by
    simp only [← hT.isSymmetric _ v]
    exact (h.comp hφ.tendsto_atTop).inner tendsto_const_nhds
  obtain ⟨a, ha⟩ := hT.exists_tendsto_source 0 f (u ∘ φ) hC fun v => by
    simpa only [zero_smul, sub_zero] using hw v
  refine ⟨φ, hφ, a, ha, ext_inner_right ℝ fun v => ?_⟩
  rw [hT.isSymmetric]
  exact tendsto_nhds_unique (ha.inner tendsto_const_nhds) (hw v)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {k : ℕ} {A a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The inner product of a pair with a one-form. -/
theorem inner_formPair (u : SmoothSection F.imaginaryPairs) (hb : F.IsConnection b) :
    ⟪u, formPair hb⟫ = ∫ x, ⟪(u x).1.snd, b x⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_right _)).trans
      (zero_add _))

/-- The projection of pairs to one-forms is orthogonal. -/
theorem inner_sub_formPair_snd (u : SmoothSection F.imaginaryPairs) (hb : F.IsConnection b) :
    ⟪u - formPair (isConnection_snd u), formPair hb⟫ = 0 := by
  rw [inner_sub_left, inner_formPair, inner_formPair, sub_eq_zero]
  rfl

open FurtherProofs.InstantonKnot (mapForm)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] in
/-- The imaginary part of a form in harmonic gauge. -/
theorem QuaternionBundle.covDivergence_im (hA : F.IsConnection A) (ha : F.forms.IsSmooth a) {μ : ℝ}
    (h : ∀ x, (F.recentre hA.1).divergence a x = -(μ : ℍ[ℝ]) - ∑ i, a x i * a x i)
    (hb : ∀ x i, b x i = (a x i).im) (x : N) :
    F.covDivergence A b x = -∑ i, (2 * (a x i).re) • b x i := by
  have h1 := (F.recentre hA.1).isParallel_im.divergence (a := a)
    (((isSmooth_forms_recentre hA.1).2 ha).isDiffAt x)
  have h2 : (fun y => mapForm 3 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (a y)) = b :=
    funext fun y => PiLp.ext fun i => (hb y i).symm
  rw [h2, divergence_recentre, h] at h1
  have h3 (q : ℍ[ℝ]) : PropertyP.imaginaryPart (q * q) = (2 * q.re) • q.im := by
    show (q * q).im = _
    ext <;> simp <;> ring
  have h4 : PropertyP.imaginaryPart (μ : ℍ[ℝ]) = 0 := Quaternion.im_coe μ
  refine h1.trans ((map_sub PropertyP.imaginaryPart _ _).trans ?_)
  rw [map_sum, map_neg, h4, neg_zero, zero_sub]
  simp only [h3, hb]

/-- **Harmonic gauges** for a sequence of connections with bounded curvature which tends to a
connection. -/
theorem QuaternionBundle.exists_harmonicGauge_seq [T2Space N] [ConnectedSpace N] {K : ℝ}
    {A : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : ∀ n, F.IsConnection (A n))
    (hK : ∀ n i j x, ‖F.curvature (A n) i j x‖ ≤ K) {A₀ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA₀ : F.IsConnection A₀) (hK₀ : ∀ i j x, ‖F.curvature A₀ i j x‖ ≤ K)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖A n x - A₀ x‖ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → N → ℍ[ℝ]), StrictMono φ ∧ (∀ n, u n ∈ F.gaugeGroup) ∧
      ∀ n x, ‖F.gaugeTransform (u n) (A (φ n)) x - A₀ x‖ ≤ 1 / (n + 1) ∧
        ‖F.covDivergence A₀ (F.gaugeTransform (u n) (A (φ n)) - A₀) x‖ ≤
          6 / (n + 1) * ‖F.gaugeTransform (u n) (A (φ n)) x - A₀ x‖ := by
  choose ε hε h using fun n : ℕ =>
    exists_harmonicGauge_le T K (η := 1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, hφε⟩ := extraction_forall_of_eventually fun n => hlim (ε n) (hε n)
  choose u hu a μ hμ ha ha1 hAa hdiv _ using fun n =>
    h n F (A (φ n)) A₀ (hA _) hA₀ (hK _) hK₀ (hφε n)
  refine ⟨φ, u, hφ, hu, fun n x => ?_⟩
  have hb (x : N) (i : Fin 3) : (F.gaugeTransform (u n) (A (φ n)) - A₀) x i = (a n x i).im := by
    rw [Pi.sub_apply, PiLp.sub_apply, hAa, add_sub_cancel_left]
  set b := F.gaugeTransform (u n) (A (φ n)) - A₀
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (ha1 n x)
    change ‖b x‖ ^ 2 ≤ _
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hb]
    exact pow_le_pow_left₀ (norm_nonneg _) (PropertyP.norm_im_le _) 2
  · rw [covDivergence_im hA₀ (ha n) (hdiv n) hb, norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 2 / ((n : ℝ) + 1) * ‖b x‖) fun i _ => ?_).trans_eq ?_)
    · rw [norm_smul, norm_mul, Real.norm_two, Real.norm_eq_abs]
      have h1 : |(a n x i).re| ≤ 1 / (n + 1) := by
        refine (abs_le_of_sq_le_sq ?_ (norm_nonneg _)).trans
          ((PiLp.norm_apply_le _ i).trans (ha1 n x))
        rw [← PropertyP.sq_re_add_sq_norm_im (a n x i)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      rw [← mul_one_div 2]
      gcongr
      exact PiLp.norm_apply_le _ i
    · change _ = 6 / ((n : ℝ) + 1) * ‖b x‖
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

namespace SliceTerm

/-- **The supremum of a pair** near the kernel of the extended Hessian is bounded by its norm in
`L²`. -/
theorem exists_norm_le_quarter_add [T2Space N] (S : SliceTerm F) (hA : S.IsCritical A) :
    ∃ C : ℝ, ∀ u : SmoothSection F.imaginaryPairs, (∀ x, ‖u x‖ ≤ 1) →
      (∀ x, ‖S.hessian hA.1 u x‖ ≤ 1) → ∀ x, ‖u x‖ ≤ 1 / 4 + C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := QuaternionBundle.exists_norm_le_hessian_add T
  let K : ℝ := S.bound
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  set r : ℝ := 1 / (4 * C * ((1 + 2 * K) * (1 + K)) + 1)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hrC : C * ((r + r ^ 2 * (2 * K)) * (1 + K)) ≤ 1 / 4 := by
    have h1 : r * (4 * C * ((1 + 2 * K) * (1 + K)) + 1) = 1 := one_div_mul_cancel (by positivity)
    have h2 : r ^ 2 ≤ r := pow_le_of_le_one hr.le hr1 two_ne_zero
    calc C * ((r + r ^ 2 * (2 * K)) * (1 + K)) ≤ C * ((r + r * (2 * K)) * (1 + K)) := by gcongr
      _ = (r * (4 * C * ((1 + 2 * K) * (1 + K)) + 1) - r) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  refine ⟨C * ((r ^ 2)⁻¹ * √(2 * r)), fun u hu hu1 x => ?_⟩
  refine (hbound F A hA.1 u r K (1 + K) hr hr1 (fun y => ?_) (fun y => (hu y).trans (by linarith))
    (fun y => ?_) x).trans (le_of_eq_of_le ?_ (add_le_add_left hrC _))
  · have h2 : F.starCurvature A y = S.gradient A y - S.toFun A y :=
      PiLp.ext fun i => (add_sub_cancel_right _ _).symm
    rw [h2, (S.isCritical_iff.1 hA).2, zero_sub, norm_neg]
    exact enorm_le_coe.1 (S.enorm_le y hA.1)
  · have h2 : (F.hessian hA.1.1 u y).1 = (S.hessian hA.1 u y).1 -
      WithLp.toLp 2 (0, S.deriv A (fun y => (u y).1.snd) y) := (add_sub_cancel_right _ _).symm
    refine (congrArg norm h2).trans_le ((norm_sub_le _ _).trans (add_le_add (hu1 y) ?_))
    rw [WithLp.norm_toLp_snd]
    exact (S.norm_deriv_le hA.1 (isConnection_snd u)
      (fun w => (WithLp.norm_snd_le _ (u w).1).trans (hu w)) y).trans_eq (mul_one _)
  · ring

variable {S : SliceTerm F} {R : Fin k → SliceTerm F} {P : (Fin k → ℝ) → SliceTerm F}

/-- The gradient of the perturbed Chern-Simons function for a linear combination. -/
theorem gradient_eq_add_sum {P : SliceTerm F} {c : Fin k → ℝ}
    (h : ∀ A, F.IsConnection A → P.function A = S.function A + ∑ j, c j * (R j).function A)
    (hA : F.IsConnection A) (x : N) :
    P.gradient A x = S.gradient A x + ∑ j, c j • (R j).toFun A x := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.add_apply, gradient_apply, gradient_apply, toFun_eq_add_sum h hA, add_assoc]
  simp

omit [I.Boundaryless] [CompactSpace N] in
/-- The norm of a combination of gradients. -/
theorem norm_sum_smul_toFun_le (hA : F.IsConnection A) (d : Fin k → ℝ) (x : N) :
    ‖∑ j, d j • (R j).toFun A x‖ ≤ ‖d‖ * ∑ j, ((R j).bound : ℝ) := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (norm_le_pi_norm d j) (enorm_le_coe.1 ((R j).enorm_le x hA)) (norm_nonneg _)
    (norm_nonneg _)

/-- The values of a combination of gradients, as a pair. -/
theorem sum_smul_gradientPair_apply (hA : F.IsConnection A) (d : Fin k → ℝ) (x : N) :
    ((∑ j, d j • (R j).gradientPair hA) x).1 = WithLp.toLp 2 (0, ∑ j, d j • (R j).toFun A x) :=
  WithLp.ofLp_injective 2 (Prod.ext ((SmoothSection.fst_sum _ _ x).trans
    (Finset.sum_eq_zero fun j _ => smul_zero (d j))) (SmoothSection.snd_sum _ _ x))

/-- **The linearised equation** for the difference of two critical connections holds up to a term of
second order. -/
theorem exists_norm_hessian_add_gradients_le (hP : ∀ c A, F.IsConnection A →
      (P c).function A = S.function A + ∑ j, c j * (R j).function A) (c₀ : Fin k → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A₀ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA₀ : (P c₀).IsCritical A₀)
      {c : Fin k → ℝ} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (_ : (P c).IsCritical A)
      (h : F.IsConnection (A - A₀)) {s t : ℝ}, (∀ x, ‖A x - A₀ x‖ ≤ s) →
      (∀ x, ‖F.covDivergence A₀ (A - A₀) x‖ ≤ t) → ∀ x,
        ‖((P c₀).hessian hA₀.1 (formPair h) + ∑ j, (c - c₀) j • (R j).gradientPair hA₀.1) x‖ ≤
          t + D * s * (s + ‖c - c₀‖) := by
  obtain ⟨C, hC, hquad⟩ := (P c₀).exists_norm_gradient_add_le
  set L : ℝ := ∑ j, ((R j).bound : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  refine ⟨C + L, by positivity, fun {A₀} hA₀ {c} {A} hA h {s t} hs ht x => ?_⟩
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs x)
  set d := c - c₀
  set w := ((P c₀).hessian hA₀.1 (formPair h) + ∑ j, d j • (R j).gradientPair hA₀.1) x
  have h1 : w.1.fst = F.covDivergence A₀ (A - A₀) x := by
    refine (congrArg (((P c₀).hessian hA₀.1 (formPair h) x).1.fst + ·.fst)
      (sum_smul_gradientPair_apply hA₀.1 d x)).trans ((add_zero _).trans ?_)
    exact hessian_formPair_fst _ hA₀.1 h x
  have h2 : w.1.snd = ((P c₀).hessian hA₀.1 (formPair h) x).1.snd + ∑ j, d j • (R j).toFun A₀ x :=
    congrArg (((P c₀).hessian hA₀.1 (formPair h) x).1.snd + ·.snd)
      (sum_smul_gradientPair_apply hA₀.1 d x)
  have h3 := hquad A₀ (A - A₀) hA₀.1 h s hs x
  rw [add_sub_cancel, ((P c₀).isCritical_iff.1 hA₀).2, sub_zero] at h3
  have h4 : (P c₀).gradient A x = -∑ j, d j • (R j).toFun A x := by
    have h5 := gradient_eq_add_sum (hP c) hA.1 x
    rw [((P c).isCritical_iff.1 hA).2] at h5
    rw [gradient_eq_add_sum (hP c₀) hA.1 x, eq_neg_of_add_eq_zero_left h5.symm]
    simp only [d, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  have h5 : ‖∑ j, d j • ((R j).toFun A x - (R j).toFun A₀ x)‖ ≤ ‖d‖ * (s * L) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h6 := enorm_toFun_add_sub_le (S := R j) hA₀.1 h x
    rw [add_sub_cancel] at h6
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm _ j) (enorm_le_coe.1 (h6.trans ((R j).majorant_le
      (c := ⟨s, hs0⟩) (fun z => enorm_le_coe.2 (hs z)) x))) (norm_nonneg _) (norm_nonneg _)
  have h6 : ‖w.1.snd‖ ≤ C * s ^ 2 + ‖d‖ * (s * L) := by
    have h7 : w.1.snd = -((P c₀).gradient A x - ((P c₀).hessian hA₀.1 (formPair h) x).1.snd) -
        ∑ j, d j • ((R j).toFun A x - (R j).toFun A₀ x) := by
      rw [h2, h4]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [h7]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le h3) h5)
  have h7 : w.1 = WithLp.toLp 2 (w.1.fst, 0) + WithLp.toLp 2 (0, w.1.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
  refine (congrArg norm h7).trans_le ((norm_add_le _ _).trans ?_)
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, h1]
  refine add_le_add (ht x) (h6.trans ?_)
  have h8 : 0 ≤ L * s ^ 2 + C * (s * ‖d‖) := by positivity
  linarith

/-- **Limits of approximate solutions** of the linearised equation. -/
theorem exists_subseq_hessian_add_gradients [T2Space N] (S : SliceTerm F) (hA : S.IsCritical A)
    {v : ℕ → SmoothSection F.imaginaryPairs} {m : ℕ → Fin k → ℝ} (hv : ∀ n x, ‖v n x‖ ≤ 1)
    (hm : ∀ n, ‖m n‖ ≤ 1) (h1 : ∀ n, ∃ x, 1 ≤ ‖v n x‖ + ‖m n‖) {D : ℝ}
    (h : ∀ n x, ‖(S.hessian hA.1 (v n) + ∑ j, m n j • (R j).gradientPair hA.1) x‖ ≤
      D * (1 / (n + 1))) :
    ∃ (ψ : ℕ → ℕ) (m₀ : Fin k → ℝ) (a : SmoothSection F.imaginaryPairs), StrictMono ψ ∧
      Tendsto (m ∘ ψ) atTop (𝓝 m₀) ∧ Tendsto (v ∘ ψ) atTop (𝓝 a) ∧
      S.hessian hA.1 a = -∑ j, m₀ j • (R j).gradientPair hA.1 ∧ (m₀ = 0 → a ≠ 0) := by
  have h0 : Tendsto (fun n : ℕ => D * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D
  obtain ⟨m₀, -, ψ, hψ, hm₀⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := 1))
    fun n => mem_closedBall_zero_iff.2 (hm n)
  have hG : Continuous fun d : Fin k → ℝ => ∑ j, d j • (R j).gradientPair hA.1 :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hHv : Tendsto (fun n => S.hessian hA.1 (v (ψ n))) atTop
      (𝓝 (-∑ j, m₀ j • (R j).gradientPair hA.1)) := by
    have h2 : Tendsto (fun n => S.hessian hA.1 (v n) + ∑ j, m n j • (R j).gradientPair hA.1) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun n => SmoothSection.norm_le _ ?_ (h n)) ?_
      · obtain ⟨x, -⟩ := h1 n
        exact (norm_nonneg _).trans (h n x)
      · simpa using h0.const_mul (√(T.volume.real univ))
    simpa using (h2.comp hψ.tendsto_atTop).sub ((hG.tendsto _).comp hm₀)
  obtain ⟨θ, hθ, a, ha, hHa⟩ := (S.solvableOperator_hessian hA.1).exists_subseq_tendsto
    (u := fun n => v (ψ n)) (fun n => SmoothSection.norm_le _ zero_le_one (hv (ψ n))) hHv
  refine ⟨ψ ∘ θ, m₀, a, hψ.comp hθ, hm₀.comp hθ.tendsto_atTop, ha, hHa, fun hm0 ha0 => ?_⟩
  obtain ⟨C, hC⟩ := S.exists_norm_le_quarter_add hA
  set L : ℝ := ∑ j, ((R j).bound : ℝ)
  have h2 : Tendsto (fun n => ‖m (ψ (θ n))‖) atTop (𝓝 0) := by
    simpa [hm0] using (hm₀.comp hθ.tendsto_atTop).norm
  have h3 : Tendsto (fun n => C * ‖v (ψ (θ n))‖) atTop (𝓝 0) := by
    simpa [ha0] using ha.norm.const_mul C
  have h4 : Tendsto (fun n => D * (1 / (((ψ (θ n) : ℕ) : ℝ) + 1)) + ‖m (ψ (θ n))‖ * L) atTop
      (𝓝 0) := by
    simpa using (h0.comp (hψ.comp hθ).tendsto_atTop).add (h2.mul_const L)
  obtain ⟨n, h5, h6, h7⟩ := ((h2.eventually_le_const (u := 1 / 4) (by norm_num)).and
    ((h3.eventually_le_const (u := 1 / 4) (by norm_num)).and
      (h4.eventually_le_const zero_lt_one))).exists
  obtain ⟨y, hy⟩ := h1 (ψ (θ n))
  have h8 := hC (v (ψ (θ n))) (hv _) (fun x => ?_) y
  · linarith
  · have h9 : S.hessian hA.1 (v (ψ (θ n))) x = (S.hessian hA.1 (v (ψ (θ n))) +
        ∑ j, m (ψ (θ n)) j • (R j).gradientPair hA.1) x -
          (∑ j, m (ψ (θ n)) j • (R j).gradientPair hA.1) x :=
      (add_sub_cancel_right _ _).symm
    rw [h9]
    exact (norm_sub_le _ _).trans ((add_le_add (h _ x) ((congrArg norm
      (sum_smul_gradientPair_apply hA.1 _ x)).trans_le ((WithLp.norm_toLp_snd 2 _ _ _).trans_le
        (norm_sum_smul_toFun_le hA.1 _ x)))).trans h7)

/-- **Difference quotients of critical connections.**  Let critical connections for the coefficients
`c n` tend to one for `c₀` which is not equivalent to any of them with the same coefficients.  After
gauge transformations the differences, divided by their size, tend to a solution of the linearised
equation, which does not vanish. -/
theorem exists_quotient [T2Space N] [ConnectedSpace N] (hP : ∀ c A, F.IsConnection A →
      (P c).function A = S.function A + ∑ j, c j * (R j).function A)
    {c : ℕ → Fin k → ℝ} {c₀ : Fin k → ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    {A : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : ∀ n, (P (c n)).IsCritical (A n))
    {A₀ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA₀ : (P c₀).IsCritical A₀)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖A n x - A₀ x‖ ≤ ε)
    (hne : ∀ n, c n = c₀ → ¬ F.IsGaugeEquivalent (A n) A₀) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → N → ℍ[ℝ]) (δ : ℕ → ℝ) (K : ℝ) (m : Fin k → ℝ)
      (b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), StrictMono φ ∧ (∀ n, u n ∈ F.gaugeGroup) ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ x, ‖F.gaugeTransform (u n) (A (φ n)) x - A₀ x‖ ≤ K * δ n) ∧
      Tendsto (fun n => (δ n)⁻¹ • (c (φ n) - c₀)) atTop (𝓝 m) ∧ F.IsConnection b ∧
      (∀ ε > 0, ∀ᶠ n in atTop,
        ∫ x, ‖(δ n)⁻¹ • (F.gaugeTransform (u n) (A (φ n)) x - A₀ x) - b x‖ ^ 2 ∂T.volume ≤ ε) ∧
      (m = 0 → b ≠ 0) ∧ F.covDivergence A₀ b = 0 ∧ ∀ x i,
        F.covExtDeriv A₀ b (i + 1) (i + 2) x + (P c₀).deriv A₀ b x i +
          ∑ j, m j • (R j).toFun A₀ x i = 0 := by
  -- the curvatures are bounded
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hc).exists_norm_le
  set L : ℝ := ∑ j, ((R j).bound : ℝ)
  have hK {d : Fin k → ℝ} (hd : ‖d‖ ≤ M) {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hB : (P d).IsCritical B) (i j : Fin 3) (x : N) :
      ‖F.curvature B i j x‖ ≤ M * L + S.bound := by
    refine (S.norm_curvature_le hB.1 i j x).trans (add_le_add_left ?_ _)
    have h1 := gradient_eq_add_sum (hP d) hB.1 x
    rw [((P d).isCritical_iff.1 hB).2] at h1
    rw [eq_neg_of_add_eq_zero_left h1.symm, norm_neg]
    exact (norm_sum_smul_toFun_le hB.1 d x).trans (by gcongr)
  obtain ⟨φ, u, hφ, hu, hb⟩ := QuaternionBundle.exists_harmonicGauge_seq (fun n => (hA n).1)
    (fun n => hK (hM _ (mem_range_self n)) (hA n)) hA₀.1
    (hK (le_of_tendsto' hc.norm fun n => hM _ (mem_range_self n)) hA₀) hlim
  -- the sizes
  set B : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun n => F.gaugeTransform (u n) (A (φ n))
  have hB (n : ℕ) : (P (c (φ n))).IsCritical (B n) := (hA _).gaugeTransform (hu n)
  have hβ (n : ℕ) : F.IsConnection (B n - A₀) := (hB n).1.sub hA₀.1
  have hmax (n : ℕ) : ∃ y, ∀ x, ‖B n x - A₀ x‖ ≤ ‖B n y - A₀ y‖ := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hβ n).1.continuous_norm.continuousOn
    exact ⟨y, fun x => hy (mem_univ x)⟩
  choose y hy using hmax
  set s : ℕ → ℝ := fun n => ‖B n (y n) - A₀ (y n)‖
  have hs (n : ℕ) : 0 ≤ s n := norm_nonneg _
  set δ : ℕ → ℝ := fun n => s n + ‖c (φ n) - c₀‖
  have hδ (n : ℕ) : 0 < δ n := by
    refine (add_nonneg (hs n) (norm_nonneg _)).lt_of_ne' fun h0 => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hs n) (norm_nonneg _)).1 h0
    exact hne (φ n) (sub_eq_zero.1 (norm_eq_zero.1 h2)) ⟨u n, hu n, funext fun x =>
      sub_eq_zero.1 (norm_le_zero_iff.1 ((hy n x).trans_eq h1))⟩
  have hsn (n : ℕ) : s n ≤ 1 / ((n : ℝ) + 1) := (hb n (y n)).1
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := (hc.comp hφ.tendsto_atTop).sub_const c₀
    rw [sub_self] at h1
    simpa using (squeeze_zero hs hsn tendsto_one_div_add_atTop_nhds_zero_nat).add h1.norm
  -- the quotients
  set m : ℕ → Fin k → ℝ := fun n => (δ n)⁻¹ • (c (φ n) - c₀)
  let v (n : ℕ) : SmoothSection F.imaginaryPairs := (δ n)⁻¹ • formPair (hβ n)
  have hm (n : ℕ) : ‖m n‖ = (δ n)⁻¹ * ‖c (φ n) - c₀‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le]
  have hv (n : ℕ) (x : N) : ‖v n x‖ = (δ n)⁻¹ * ‖B n x - A₀ x‖ := by
    refine (norm_smul (δ n)⁻¹ (formPair (hβ n) x)).trans ?_
    rw [norm_inv, Real.norm_of_nonneg (hδ n).le]
    exact congrArg _ (WithLp.norm_toLp_snd 2 _ _ _)
  have hsm (n : ℕ) : (δ n)⁻¹ * s n + ‖m n‖ = 1 := by
    rw [hm, ← mul_add]
    exact inv_mul_cancel₀ (hδ n).ne'
  have hv1 (n : ℕ) (x : N) : ‖v n x‖ ≤ 1 := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_left (hy n x) (inv_nonneg.2 (hδ n).le)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans_eq (hsm n))
  obtain ⟨D, hD, hlin⟩ := exists_norm_hessian_add_gradients_le hP c₀
  obtain ⟨ψ, m₀, a, hψ, hm₀, ha, hHa, ha0⟩ := (P c₀).exists_subseq_hessian_add_gradients hA₀
    (R := R) (v := v) (m := m) (D := 6 + D) hv1
    (fun n => (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 (hδ n).le) (hs n))).trans_eq (hsm n))
    (fun n => ⟨y n, (hsm n).symm.trans_le (by rw [hv])⟩) fun n x => by
      set w := (P c₀).hessian hA₀.1 (formPair (hβ n)) +
        ∑ j, (c (φ n) - c₀) j • (R j).gradientPair hA₀.1
      have h1 : (P c₀).hessian hA₀.1 (v n) + ∑ j, m n j • (R j).gradientPair hA₀.1 =
          (δ n)⁻¹ • w := by
        rw [smul_add, Finset.smul_sum, ← map_smul]
        simp only [m, Pi.smul_apply, smul_assoc]
        rfl
      have h2 := hlin hA₀ (hB n) (hβ n) (hy n) (t := 6 / (n + 1) * s n) (fun x =>
        (hb n x).2.trans (mul_le_mul_of_nonneg_left (hy n x) (by positivity))) x
      rw [h1]
      refine (norm_smul (δ n)⁻¹ (w x)).trans_le ?_
      rw [norm_inv, Real.norm_of_nonneg (hδ n).le, inv_mul_le_iff₀ (hδ n)]
      refine h2.trans ?_
      have h3 : s n ≤ δ n := le_add_of_nonneg_right (norm_nonneg _)
      have h4 := hδ n
      calc 6 / (n + 1) * s n + D * s n * δ n ≤
            6 / (n + 1) * δ n + D * (1 / (n + 1)) * δ n := by have := hsn n; gcongr
        _ = _ := by ring
  have haa : a = formPair (isConnection_snd a) := by
    have h1 {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
        ⟪a - formPair (isConnection_snd a), formPair hb⟫ = 0 := inner_sub_formPair_snd a hb
    have h2 : ⟪a - formPair (isConnection_snd a), a⟫ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.inner ha) (tendsto_const_nhds.congr fun n => by
        simp only [Function.comp_apply, v, real_inner_smul_right, h1, mul_zero])
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, h1, h2, sub_zero]
  set b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x => (a x).1.snd
  have hbF : F.IsConnection b := isConnection_snd a
  have hHb : (P c₀).hessian hA₀.1 (formPair hbF) = -∑ j, m₀ j • (R j).gradientPair hA₀.1 :=
    haa ▸ hHa
  refine ⟨φ ∘ ψ, u ∘ ψ, δ ∘ ψ, 1, m₀, b, hφ.comp hψ, fun n => hu _, fun n => hδ _,
    hδ0.comp hψ.tendsto_atTop, .of_forall fun n x => ?_, hm₀, hbF, fun ε hε => ?_,
    fun hm0 hb0 => ha0 hm0 ?_, funext fun x => ?_, fun x i => ?_⟩
  · rw [one_mul]
    exact (hy _ x).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have h1 : Tendsto (fun n => ‖v (ψ n) - a‖ ^ 2) atTop (𝓝 0) := by
      simpa using (ha.sub_const a).norm.pow 2
    refine (h1.eventually_le_const hε).mono fun n hn => le_of_eq_of_le ?_ hn
    have h2 (x : N) : ‖(v (ψ n) - a) x‖ = ‖(δ (ψ n))⁻¹ • (B (ψ n) x - A₀ x) - b x‖ := by
      have h1 : ((v (ψ n) - a) x).1 =
          WithLp.toLp 2 (0, (δ (ψ n))⁻¹ • (B (ψ n) x - A₀ x) - b x) := by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
        change (δ (ψ n))⁻¹ • (0 : ℍ[ℝ]) - (a x).1.fst = 0
        rw [haa, smul_zero]
        exact sub_zero _
      exact (congrArg norm h1).trans (WithLp.norm_toLp_snd 2 _ _ _)
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq, h2]
    rfl
  · rw [← inner_self_eq_zero (𝕜 := ℝ)]
    refine (congrArg (fun w => ⟪a, w⟫) haa).trans ((inner_formPair a hbF).trans ?_)
    change ∫ x, ⟪(a x).1.snd, b x⟫ ∂T.volume = 0
    simp only [hb0, Pi.zero_apply, inner_zero_right, integral_zero]
  · refine ((P c₀).hessian_formPair_fst hA₀.1 hbF x).symm.trans
      ((congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.fst) hHb).trans ?_)
    exact (congrArg (-·.fst) (sum_smul_gradientPair_apply hA₀.1 m₀ x)).trans neg_zero
  · have h1 := congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.snd i) hHb
    rw [((P c₀).hessian_formPair_snd hA₀.1 hbF x i).symm.trans h1]
    have h2 := congrArg (·.snd i) (sum_smul_gradientPair_apply (R := R) hA₀.1 m₀ x)
    change -((∑ j, m₀ j • (R j).gradientPair hA₀.1) x).1.snd i + _ = 0
    rw [h2, neg_add_eq_zero]
    exact map_sum (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]) _ _

end SliceTerm

end FurtherProofs.Orbifold
