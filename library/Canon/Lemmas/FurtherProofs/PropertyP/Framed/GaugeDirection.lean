/-
The linearised equation of anti-self-duality in the directions of the gauge orbits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.HomDeriv

/-!
# The linearised equation in gauge directions

The variation of a connection `A` by gauge transformations near `1` is `d_A f`, for functions `f`
with imaginary values.  The curvature and the terms of a perturbation vary by brackets with `f`, so
the linearised equation vanishes on these directions at a solution.

## Main results

* `FurtherProofs.PropertyP.Perturbation.deriv_covDeriv`: the variation of a perturbation.
* `FurtherProofs.PropertyP.IsSolution.deformation_covDeriv_add`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- A majorant takes bounded functions to functions which are finite almost everywhere. -/
theorem Majorant.ae_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X} (m : Majorant μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ x, f x ≤ C) :
    ∀ᵐ x ∂μ, m.toFun f x ≠ ⊤ := by
  have h1 : eLpNorm f ⊤ μ ≤ C := by
    rw [eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ (ae_of_all _ fun x => by simpa using hC x)
  have h2 : eLpNorm (m.toFun f) ⊤ μ < ⊤ :=
    ((m.eLpNorm_le hf le_top).trans (mul_le_mul_right h1 _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  rw [eLpNorm_exponent_top] at h2
  filter_upwards [enorm_ae_le_eLpNormEssSup (m.toFun f) μ] with x hx
  exact (lt_of_le_of_lt (by simpa using hx) h2).ne

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The covariant derivative of a section is a form with values in the bundle. -/
theorem IsConnection.covDeriv {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    {A : ι → M → ℍ[ℝ]} (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ x, (f x).re = 0)
    (hft : IsTwisted q f) : IsConnection I q (covDeriv e A f) := fun i => by
  have hd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) f := hf.mdifferentiable (by simp)
  have hm : ∀ {g h : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => g x * h x := fun hg hh =>
    contDiff_mul.comp_contMDiff (hg.prodMk_space hh)
  refine ⟨(contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hf).add
    ((hm (hA i).1 hf).sub (hm hf (hA i).1)), fun x => ?_,
    (hft.frameDeriv ht hd i).add ((hA i).2.2.lie ht.ne_zero hft)⟩
  have h1 : (frameDeriv e i f x).re = 0 := by
    have h := frameDeriv_clm_apply e i realPart (hd x)
    simp only [realPart_apply, hre, frameDeriv_fun_const] at h
    exact h.symm
  rw [FurtherProofs.PropertyP.covDeriv, Quaternion.re_add, h1, zero_add, Ring.lie_def,
    Quaternion.re_sub, re_mul_comm, sub_self]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] in
/-- Continuous forms with compact support are bounded. -/
theorem exists_formSize_le [T2Space M] {ι : Type*} [Fintype ι] {a : ι → M → ℍ[ℝ]}
    (ha : ∀ i, Continuous (a i)) {K : Set M} (hK : IsCompact K) (h0 : ∀ x ∉ K, ∀ i, a i x = 0) :
    ∃ C : ℝ≥0, ∀ x, formSize a x ≤ C := by
  choose C hC using fun i => (HasCompactSupport.intro hK fun x hx =>
    h0 x hx i).exists_bound_of_continuous (ha i)
  refine ⟨∑ i, (C i).toNNReal, fun x => ?_⟩
  rw [ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC i x)

/-- The first order part of an approximate intertwining relation. -/
private theorem eq_lie_of_forall_le {v p X : ℍ[ℝ]} {R : ℝ → ℍ[ℝ]} {K₁ K₂ : ℝ}
    (h1 : ∀ s : ℝ, 0 < s → ‖(1 + s • v) * R s - p * (1 + s • v)‖ ≤ s ^ 2 * K₁)
    (h2 : ∀ s : ℝ, 0 < s → ‖R s - p - s • X‖ ≤ s ^ 2 * K₂) : X = ⁅p, v⁆ := by
  have h3 : ∀ s : ℝ, 0 < s → s < 1 →
      ‖X - ⁅p, v⁆‖ ≤ s * (K₁ + ‖v‖ * ‖X‖ + (1 + ‖v‖) * K₂) := fun s hs hs1 => by
    have e1 : s • (X - ⁅p, v⁆) = ((1 + s • v) * R s - p * (1 + s • v)) - s ^ 2 • (v * X) -
        (1 + s • v) * (R s - p - s • X) := by
      simp only [Ring.lie_def, smul_sub, smul_add, mul_sub, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, sq, mul_smul]
      abel
    have e2 : ‖1 + s • v‖ ≤ 1 + ‖v‖ := by
      refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1.le
    have e3 : s * ‖X - ⁅p, v⁆‖ ≤ s ^ 2 * K₁ + s ^ 2 * (‖v‖ * ‖X‖) + (1 + ‖v‖) * (s ^ 2 * K₂) := by
      have h := congrArg norm e1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
      rw [h]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h1 s hs) ?_))
        ?_)
      · rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      · rw [norm_mul]
        exact mul_le_mul e2 (h2 s hs) (norm_nonneg _) (by positivity)
    refine le_of_mul_le_mul_left (e3.trans_eq ?_) hs
    ring
  have h4 : Tendsto (fun s : ℝ => s * (K₁ + ‖v‖ * ‖X‖ + (1 + ‖v‖) * K₂)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (K₁ + ‖v‖ * ‖X‖ + (1 + ‖v‖) * K₂)
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h5 : ‖X - ⁅p, v⁆‖ ≤ 0 := ge_of_tendsto h4 (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs using h3 s hs.1 hs.2)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of a constant plus a multiple of a function. -/
private theorem frameDeriv_const_add_smul {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → (x : M) → TangentSpace I x) (i : ι) (c : V) (s : ℝ) {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    frameDeriv e i (fun y => c + s • f y) x = s • frameDeriv e i f x := by
  have h1 := frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ V) hf
  have h2 := frameDeriv_fun_add e i (x := x) (mdifferentiableAt_const (c := c))
    ((s • ContinuousLinearMap.id ℝ V).mdifferentiableAt.comp x hf)
  rw [frameDeriv_fun_const, zero_add] at h2
  exact h2.trans h1

/-- The error of `1 + s v` in the intertwining relation of two forms. -/
private theorem defect_eq {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (v d a : R) :
    s • d + a * (1 + s • v) - (1 + s • v) * (a + s • (d + ⁅a, v⁆)) =
      (-s ^ 2) • (v * (d + ⁅a, v⁆)) := by
  simp only [Ring.lie_def, mul_add, add_mul, mul_one, one_mul, mul_sub, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, neg_smul, sq, mul_smul]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The error of `1 + s f` in the intertwining relation of a connection and its variation. -/
theorem frameDeriv_one_add_smul_add {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    {A : ι → M → ℍ[ℝ]} (hf : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) f) (s : ℝ) :
    (fun j y => frameDeriv e j (fun y => 1 + s • f y) y + A j y * (1 + s • f y) -
      (1 + s • f y) * (A + s • covDeriv e A f) j y) =
      (-s ^ 2) • fun j y => f y * covDeriv e A f j y := by
  funext j y
  exact (congrArg (fun d => d + _ - _) (frameDeriv_const_add_smul e j 1 s (hf y))).trans
    (defect_eq s (f y) _ (A j y))

/-- **A perturbation varies by brackets along gauge orbits.** -/
theorem Perturbation.deriv_covDeriv [T2Space M] (P : Perturbation (I := I) e q) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hfc : HasCompactSupport f) (hre : ∀ x, (f x).re = 0)
    (hft : IsTwisted q f) (i : Fin 3) (x : M) :
    P.deriv A (covDeriv e A f) i x = ⁅P.toFun A i x, f x⁆ := by
  have := isOpenPosMeasure_frameVolume he
  set a := covDeriv e A f
  have ha : IsConnection I q a := hA.covDeriv ht he hf hre hft
  have hc : Continuous fun x => ⁅P.toFun A i x, f x⁆ :=
    ((P.contMDiff i hA).continuous.mul hf.continuous).sub
      (hf.continuous.mul (P.contMDiff i hA).continuous)
  refine congrFun ((Continuous.ae_eq_iff_eq (frameVolume e) (P.contMDiff_deriv i hA ha).continuous
    hc).1 ?_) x
  have hfa : Continuous fun x => formSize (fun j y => f y * a j y) x :=
    continuous_finsetSum _ fun j _ => (hf.continuous.mul (ha j).1.continuous).enorm
  have hac : Continuous (formSize a) := continuous_finsetSum _ fun j _ => (ha j).1.continuous.enorm
  have hf0 : ∀ x ∉ tsupport f, f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C₁, hC₁⟩ := exists_formSize_le (a := fun j y => f y * a j y)
    (fun j => hf.continuous.mul (ha j).1.continuous) hfc.isCompact fun x hx j => by
      rw [hf0 x hx, zero_mul]
  obtain ⟨C₂, hC₂⟩ := exists_formSize_le (fun j => (ha j).1.continuous) hfc.isCompact
    fun x hx j => by
      show frameDeriv e j f x + ⁅A j x, f x⁆ = 0
      rw [frameDeriv_eq_zero_of_notMem_tsupport e j hx, hf0 x hx, Ring.lie_def, mul_zero,
        zero_mul, sub_zero, add_zero]
  filter_upwards [P.majorant.ae_ne_top hfa.measurable hC₁, P.majorant.ae_ne_top hac.measurable hC₂]
    with x h1 h2
  set B : ℝ → Fin 4 → M → ℍ[ℝ] := fun s => A + s • a
  have hsa : ∀ s : ℝ, IsConnection I q (s • a) := fun s j =>
    ⟨(s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha j).1, fun y => by
      simp [(ha j).2.1 y], (ha j).2.2.smul (w := fun _ => s) fun _ _ => rfl⟩
  have hB : ∀ s, IsConnection I q (B s) := fun s j =>
    ⟨(hA j).1.add (hsa s j).1, fun y => by simp [B, (hA j).2.1 y, (ha j).2.1 y],
      (hA j).2.2.add (hsa s j).2.2⟩
  have hx : ∀ {F : Fin 3 → M → ℍ[ℝ]} {s : ℝ} {r : ℝ≥0∞}, r ≠ ⊤ → 0 < s →
      formSize F x ≤ ENNReal.ofReal (s ^ 2) * r → ‖F i x‖ ≤ s ^ 2 * r.toReal :=
    fun {F s r} hr hs h => by
      rw [← ENNReal.toReal_ofReal (sq_nonneg s), ← ENNReal.toReal_mul, ← toReal_enorm]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr)
        ((Finset.single_le_sum (f := fun i => ‖F i x‖ₑ) (fun _ _ => zero_le)
          (Finset.mem_univ i)).trans h)
  have hm : ∀ {b : Fin 4 → M → ℍ[ℝ]} {c : ℝ}, Measurable (formSize b) →
      P.majorant.toFun (formSize (c • b)) x = ‖c‖ₑ * P.majorant.toFun (formSize b) x :=
    fun {b c} hb => by
      rw [funext (formSize_smul c b)]
      exact congrFun (P.majorant.smul ‖c‖₊ hb) x
  have hs2 : ∀ s : ℝ, ‖s ^ 2‖ₑ = ENNReal.ofReal (s ^ 2) := fun s =>
    Real.enorm_of_nonneg (sq_nonneg s)
  refine eq_lie_of_forall_le (R := fun s => P.toFun (B s) i x)
    (K₁ := (P.majorant.toFun (formSize fun j y => f y * a j y) x).toReal)
    (K₂ := (P.majorant.toFun (formSize a) x ^ 2).toReal) (fun s hs => ?_) fun s hs => ?_
  · have h3 := P.formSize_mul_sub_le (f := fun y => 1 + s • f y) x hA (hB s)
      (contMDiff_const.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf)) fun g y => by
        show 1 + s • f (g • y) = q g * (1 + s • f y) * (q g)⁻¹
        rw [hft, mul_add, add_mul, mul_one, mul_inv_cancel₀ (ht.ne_zero g), mul_smul_comm,
          smul_mul_assoc]
    rw [frameDeriv_one_add_smul_add (hf.mdifferentiable (by simp))] at h3
    have h5 := hx h1 hs (h3.trans_eq (by rw [hm hfa.measurable, enorm_neg, hs2]))
    exact h5
  · have h3 := P.formSize_sub_le x hA (hsa s)
    rw [P.deriv_smul s hA ha] at h3
    have h4 := hx (ENNReal.pow_ne_top h2) hs (h3.trans_eq (by
      rw [hm hac.measurable, mul_pow, ← hs2, sq s, enorm_mul, sq ‖s‖ₑ]))
    exact h4

/-- **The linearised equation vanishes on gauge directions** at a solution. -/
theorem IsSolution.deformation_covDeriv_add [T2Space M] {he : IsLocalFrameOn I E ∞ e univ}
    {P : Perturbation (I := I) e q} (hA : IsSolution he P A) (ht : IsTwist e q)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hfc : HasCompactSupport f) (hre : ∀ x, (f x).re = 0)
    (hft : IsTwisted q f) (i : Fin 3) (x : M) :
    deformation he A (covDeriv e A f) i.succ x + P.deriv A (covDeriv e A f) i x = 0 := by
  have h1 : deformation he A (covDeriv e A f) i.succ x = ⁅selfDualCurvature he A i x, f x⁆ := by
    simp only [deformation, Fin.cons_succ, selfDualCurvature, selfDual,
      covExtDeriv_covDeriv he (fun j => (hA.isConnection j).1) hf, Ring.lie_def, add_mul, mul_add]
    abel
  rw [h1, P.deriv_covDeriv ht he hA.isConnection hf hfc hre hft,
    eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), Ring.lie_def, Ring.lie_def,
    neg_mul, mul_neg]
  abel

end FurtherProofs.PropertyP
