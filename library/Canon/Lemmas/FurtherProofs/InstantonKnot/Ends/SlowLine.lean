/-
Gradient lines with little energy are slow.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StripBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity

/-!
# Slow gradient lines

The velocity of a gradient line of the perturbed Chern-Simons function is bounded by the energy, if
the energy is small.

## Main results

* `FurtherProofs.InstantonKnot.exists_le_of_strip`: a quadratic inequality on strips.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureMap_recentre`: the curvature of a new
  reference connection.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_velocity_le`: the bound of the velocity.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A quadratic inequality on strips.** If the values of a function are bounded by its values on
strips and by a small number, then they are bounded by this number. -/
theorem exists_le_of_strip {N : Type*} [TopologicalSpace N] [CompactSpace N] {C : ℝ} (hC : 0 < C) :
    ∃ ε > 0, ∃ C' > 0, ∀ (φ : ℝ × N → ℝ) (t e : ℝ), Continuous φ → (∀ p, 0 ≤ φ p) → 0 ≤ e → e ≤ ε →
      (∀ s r m y, 0 < r → |s - t| + r ≤ 1 → (∀ p : ℝ × N, |p.1 - s| < r → φ p ≤ m) →
        φ (s, y) ≤ C * ((r + r ^ 2 * m) * m + (r ^ 2)⁻¹ * e)) →
          ∀ s y, |s - t| ≤ 1 / 2 → φ (s, y) ≤ C' * e := by
  set θ : ℝ := min (1 / 2) (1 / (16 * C))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθC : 16 * C * θ ≤ 1 := by
    have := min_le_right (1 / 2) (1 / (16 * C))
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 this
  refine ⟨1 / (256 * C ^ 2), by positivity, 8 * C * (θ ^ 2)⁻¹, by positivity,
    fun φ t e hφ hφ0 he heε h s y hs => ?_⟩
  let ψ (p : ℝ × N) : ℝ := (1 - |p.1 - t|) ^ 2 * φ p
  have hψ : Continuous ψ := by fun_prop
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set N)) := isCompact_Icc.prod isCompact_univ
  have hmem {p : ℝ × N} : p ∈ Icc (t - 1) (t + 1) ×ˢ (univ : Set N) ↔ |p.1 - t| ≤ 1 := by
    simp only [mem_prod, mem_univ, and_true, mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨q, hq, hmax⟩ :=
    hK.exists_isMaxOn ⟨(s, y), hmem.2 (hs.trans (by norm_num))⟩ hψ.continuousOn
  set d : ℝ := 1 - |q.1 - t| with hd
  set M : ℝ := ψ q
  have hd0 : 0 ≤ d := sub_nonneg.2 (hmem.1 hq)
  have hd1 : d ≤ 1 := sub_le_self _ (abs_nonneg _)
  have hM0 : 0 ≤ M := mul_nonneg (sq_nonneg _) (hφ0 q)
  -- the inequality at the maximum
  have key (κ : ℝ) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) :
      M ≤ 4 * C * (κ + 4 * κ ^ 2 * M) * M + C * (κ ^ 2)⁻¹ * e := by
    rcases hd0.eq_or_lt with h0 | h0
    · have : M = 0 := by
        show d ^ 2 * φ q = 0
        rw [← h0]
        ring
      rw [this]
      positivity
    have h1 := h q.1 (κ * d) (4 * M / d ^ 2) q.2 (by positivity) (by nlinarith) fun p hp => ?_
    · have h2 : M = d ^ 2 * φ q := rfl
      have h3 : d ^ 2 * (C * ((κ * d + (κ * d) ^ 2 * (4 * M / d ^ 2)) * (4 * M / d ^ 2) +
          ((κ * d) ^ 2)⁻¹ * e)) = 4 * C * (κ * d + 4 * κ ^ 2 * M) * M + C * (κ ^ 2)⁻¹ * e := by
        field_simp
      rw [h2]
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg d)).trans (h3.trans_le ?_)
      rw [← h2]
      gcongr
      exact mul_le_of_le_one_right hκ.le hd1
    · have h2 : |p.1 - t| ≤ |p.1 - q.1| + |q.1 - t| := abs_sub_le _ _ _
      have h3 : κ * d ≤ 1 / 2 * d := by gcongr
      have h4 : ψ p ≤ M := hmax (hmem.2 (by linarith))
      have h5 : (d / 2) ^ 2 * φ p ≤ ψ p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (hφ0 p)
      rw [le_div_iff₀ (by positivity)]
      linarith
  have hM : M ≤ 2 * C * (θ ^ 2)⁻¹ * e := by
    rcases le_or_gt (64 * C * θ ^ 2 * M) 1 with h1 | h1
    · have h2 := key θ hθ hθ2
      have h3 : 4 * C * (θ + 4 * θ ^ 2 * M) ≤ 1 / 2 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hM0
      linarith
    · have hMpos : 0 < M := hM0.lt_of_ne fun h0 => by
        rw [← h0, mul_zero] at h1
        linarith
      set κ : ℝ := √(1 / (64 * C * M))
      have hκ : κ ^ 2 = 1 / (64 * C * M) := Real.sq_sqrt (by positivity)
      have hκθ : κ ≤ θ := by
        refine Real.sqrt_le_iff.2 ⟨hθ.le, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h2 := key κ (Real.sqrt_pos.2 (by positivity)) (hκθ.trans hθ2)
      have h3 : 64 * C * κ ^ 2 * M = 1 := by
        rw [hκ]
        field_simp
      have h4 : 4 * C * (κ + 4 * κ ^ 2 * M) ≤ 1 / 2 := by
        have : C * κ ≤ C * θ := by gcongr
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hM0
      have h6 : C * (κ ^ 2)⁻¹ * e ≤ M / 4 := by
        rw [hκ, one_div, inv_inv]
        have h7 := mul_le_mul_of_nonneg_left heε (by positivity : 0 ≤ 64 * C ^ 2 * M)
        have h8 : 64 * C ^ 2 * M * (1 / (256 * C ^ 2)) = M / 4 := by
          field_simp
          norm_num
        linarith
      linarith
  have h1 : ψ (s, y) ≤ M := hmax (hmem.2 (hs.trans (by norm_num)))
  have h2 : (1 / 2) ^ 2 * φ (s, y) ≤ ψ (s, y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (hφ0 _)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace QuaternionBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **The curvature of a new reference connection.** -/
theorem curvatureMap_recentre [BoundarylessManifold I M] {T : MetricFrame I M n}
    {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    (i j : Fin n) (x : M) (p : ℍ[ℝ]) :
    (F.recentre hA).curvatureMap i j x p = ⁅F.curvature A i j x, p⁆ := by
  set u : M → ℍ[ℝ] := fun y => (F.turn (T.index x) y).symm (F.turn (T.index x) x p)
  have hu : F.IsSmoothAt u x := by
    refine (contMDiffAt_const (c := F.turn (T.index x) x p)).congr_of_eventuallyEq ?_
    exact .of_forall fun y => (F.turn (T.index x) y).apply_symm_apply _
  have hp : u x = p := (F.turn (T.index x) x).symm_apply_apply p
  have h1 := MetricBundle.extDeriv_gradient (F := (F.recentre hA).toMetricBundle) hu i j
  rw [extDeriv_recentre, gradient_recentre, covExtDeriv_covForm (hA.isDiffAt x) hu, hp] at h1
  exact h1.symm

/-- The deformation operator in terms of a new reference connection. -/
theorem sum_valueSymbol_recentre {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) :
    ∑ i, valueSymbol ℍ[ℝ] i ((F.recentre hA).forms.deriv i a x) = F.deformation A a x := by
  rw [deformation_eq, formBracket_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]
  exact congrArg _ (PiLp.ext fun j => forms_deriv_recentre hA i a x j)

end QuaternionBundle

variable [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F) {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {m : ℝ}

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The derivative of the gradient of a slice term is bounded in the supremum norm. -/
theorem norm_deriv_le (hA : F.IsConnection A) (ha : F.IsConnection a) (hm : ∀ y, ‖a y‖ ≤ m)
    (x : N) : ‖S.deriv A a x‖ ≤ S.bound * m := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x)
  lift m to ℝ≥0 using hm0
  have h1 := (S.enorm_deriv_le x hA ha).trans
    (S.majorant_le (c := m) (fun y => enorm_le_coe.2 (hm y)) x)
  rwa [← ENNReal.coe_mul, enorm_le_coe, mul_comm] at h1

end SliceTerm

variable {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] in
/-- **The curvature of a path of connections** is bounded by its velocity and the curvature of the
slices. -/
theorem QuaternionBundle.IsConnectionPath.norm_curvature_le (hA : F.IsConnectionPath A) (t : ℝ)
    (x : N) (i j : Fin 4) : ‖F.cylinder.curvature (pathForm A) i j (t, x)‖ ≤
      ‖pathVelocity A t x‖ + ‖F.starCurvature (A t) x‖ := by
  have hd := hA.isConnection_pathForm.1.isDiffAt (t, x)
  have h0 (B : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (i : Fin 4) (p : ℝ × N) :
      F.cylinder.curvature B i i p = 0 := by
    have h := F.cylinder.curvature_swap B i i p
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  have h1 (j : Fin 3) : ‖F.cylinder.curvature (pathForm A) 0 j.succ (t, x)‖ ≤
      ‖pathVelocity A t x‖ := by
    have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) j).hasFDerivAt.comp_hasDerivAt t
      (MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
    have h2 : F.deriv j (fun _ => 0) x = 0 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a j)
      (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
    have h3 : F.cylinder.curvature (pathForm A) 0 j.succ (t, x) =
        _root_.deriv (fun s => A s x j) t - F.deriv j (fun _ => 0) x + ⁅(0 : ℍ[ℝ]), A t x j⁆ :=
      F.curvature_cylinder_zero hd j
    rw [h3, h2, sub_zero, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]
    exact (congrArg norm h1.deriv).trans_le (PiLp.norm_apply_le (pathVelocity A t x) j)
  have h2 (i j : Fin 3) : ‖F.cylinder.curvature (pathForm A) i.succ j.succ (t, x)‖ ≤
      ‖F.starCurvature (A t) x‖ := by
    have h2 : i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ i = k + 2 ∧ j = k + 1 := by
      revert i j
      decide
    have h1 : F.cylinder.curvature (pathForm A) i.succ j.succ (t, x) = F.curvature (A t) i j x :=
      F.curvature_cylinder_succ hd i j
    rw [h1]
    rcases h2 with rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [← h1, h0, norm_zero]
      exact norm_nonneg _
    · exact PiLp.norm_apply_le (F.starCurvature (A t) x) k
    · rw [F.curvature_swap, norm_neg]
      exact PiLp.norm_apply_le (F.starCurvature (A t) x) k
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · rw [h0, norm_zero]
    positivity
  · exact (h1 j).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [F.cylinder.curvature_swap, norm_neg]
    exact (h1 i).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (h2 i j).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem norm_toLp_cons (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ‖(WithLp.toLp 2 (Fin.cons 0 a) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ])‖ = ‖a‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
  simp

/-- The square of a path of one-forms on a strip. -/
private theorem integral_strip_eq (hA : F.IsConnectionPath A) (a b : ℝ) :
    ∫ p in Ioo a b ×ˢ univ, ‖pathForm A p‖ ^ 2 ∂T.cylinder.volume =
      ∫ s in Ioo a b, ∫ x, ‖A s x‖ ^ 2 ∂T.volume := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have h1 (p : ℝ × N) : ‖pathForm A p‖ = ‖A p.1 p.2‖ := norm_toLp_cons _
  have h2 : Continuous fun p : ℝ × N => ‖A p.1 p.2‖ ^ 2 := hA.isSmooth.continuous_norm.pow 2
  have h3 := h2.continuousOn.integrableOn_compact (μ := T.cylinder.volume)
    ((isCompact_Icc (a := a) (b := b)).prod isCompact_univ)
  simp only [h1]
  rw [T.volume_cylinder] at h3 ⊢
  rw [setIntegral_prod _ (h3.mono_set (prod_mono_left Ioo_subset_Icc_self)), Measure.restrict_univ]

private theorem le_of_le_strip {C b r m J x : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (hr : 0 < r)
    (hr1 : r ≤ 1) (hm : 0 ≤ m) (hJ : 0 ≤ J)
    (h : x ≤ C * ((r + r ^ 2 * (4 * m + 2 * b)) * ((1 + b) * m) + (r ^ 2)⁻¹ * J)) :
    x ≤ 4 * C * (1 + b) ^ 2 * ((r + r ^ 2 * m) * m + (r ^ 2)⁻¹ * J) := by
  have h1 : 1 ≤ (1 + b) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : (r ^ 2)⁻¹ * J ≤ 4 * (1 + b) ^ 2 * ((r ^ 2)⁻¹ * J) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h3 : r ^ 2 ≤ r := by nlinarith
  have h4 : (r + r ^ 2 * (4 * m + 2 * b)) * (1 + b) ≤ 4 * (1 + b) ^ 2 * (r + r ^ 2 * m) := by
    have h5 : r ^ 2 * b * (1 + b) ≤ r * b * (1 + b) := by gcongr
    have h6 : 0 ≤ r ^ 2 * m * b * (1 + b) := by positivity
    have h7 : 0 ≤ r * (1 + b) ^ 2 := by positivity
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 hm
  rw [← mul_assoc] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (add_le_add h5 h2) hC.le)).trans_eq (by ring)

variable (F) in
/-- **The strip bound for the velocity** of gradient lines, for all bounded slice terms. -/
private theorem exists_velocity_le_strip (K : ℝ≥0) : ∃ C > 0, ∀ S : SliceTerm F, S.bound ≤ K →
    ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t r m : ℝ), S.IsFlowLine (Ioo (t - r) (t + r)) A →
      0 < r → r ≤ 1 → (∀ p : ℝ × N, |p.1 - t| < r → ‖pathVelocity A p.1 p.2‖ ≤ m) →
        ∀ y, ‖pathVelocity A t y‖ ≤ C * ((r + r ^ 2 * m) * m + (r ^ 2)⁻¹ *
          √(∫ s in Ioo (t - r) (t + r), ∫ x, ‖pathVelocity A s x‖ ^ 2 ∂T.volume)) := by
  obtain ⟨C, hC, hS⟩ := MetricBundle.exists_norm_le_strip T ℍ[ℝ]
  refine ⟨4 * C * (1 + K) ^ 2, by positivity, fun S hSK A t r m h hr hr1 hm y => ?_⟩
  have hA := h.isConnectionPath
  have hv := hA.velocity
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (t, y) (by simpa))
  have hmem {s : ℝ} (hs : |s - t| < r) : s ∈ Ioo (t - r) (t + r) := by
    rw [abs_lt] at hs
    constructor <;> linarith
  have hb : (0 : ℝ) ≤ K := K.2
  have hSK : (S.bound : ℝ) ≤ K := NNReal.coe_le_coe.2 hSK
  have hm1 : m ≤ (1 + K) * m := le_mul_of_one_le_left hm0 (le_add_of_nonneg_right hb)
  have h1 := hS (F.cylinder.recentre hA.isConnection_pathForm.1).toMetricBundle
    (pathForm (pathVelocity A)) t r (4 * m + 2 * K) ((1 + K) * m)
    hv.isConnection_pathForm.1 hr hr1 (fun p hp => ⟨fun i j => ?_, ?_, ?_⟩) y
  · have h2 : ‖pathForm (pathVelocity A) (t, y)‖ = ‖pathVelocity A t y‖ := norm_toLp_cons _
    rw [integral_strip_eq hv, h2] at h1
    exact le_of_le_strip hC hb hr hr1 hm0 (Real.sqrt_nonneg _) h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    rw [QuaternionBundle.curvatureMap_recentre, Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul]
    have h2 := hA.norm_curvature_le p.1 p.2 i j
    have h3 : ‖F.starCurvature (A p.1) p.2‖ ≤ m + S.bound := by
      have h4 : F.starCurvature (A p.1) p.2 =
          -pathVelocity A p.1 p.2 - S.toFun (A p.1) p.2 := by
        rw [h.velocity_eq (hmem hp), neg_neg]
        exact PiLp.ext fun i => (add_sub_cancel_right _ _).symm
      rw [h4]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le (hm p hp)) ?_)
      exact enorm_le_coe.1 (S.enorm_le p.2 (hA.isConnection _))
    have h4 := hm p hp
    have h5 : ‖F.cylinder.curvature (pathForm A) i j p‖ ≤ 2 * m + K := by
      refine h2.trans ?_
      linarith
    calc _ ≤ 2 * ((2 * m + K) * ‖q‖) := by gcongr
      _ = _ := by ring
  · exact (norm_toLp_cons _).trans_le ((hm p hp).trans hm1)
  · rw [QuaternionBundle.sum_valueSymbol_recentre]
    have h2 := h.deformation_velocity (isOpen_Ioo.mem_nhds (hmem hp)) p.2
    refine (congrArg norm h2).trans_le ?_
    refine (norm_toLp_cons (-S.deriv (A p.1) (pathVelocity A p.1) p.2)).trans_le ?_
    rw [norm_neg]
    refine (S.norm_deriv_le (hA.isConnection _) (hv.isConnection _) (fun y => hm (p.1, y) hp)
      p.2).trans ?_
    gcongr
    linarith

namespace SliceTerm

variable {S : SliceTerm F} {s : Set ℝ}

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
theorem IsFlowLine.mono (h : S.IsFlowLine s A) {u : Set ℝ} (hu : u ⊆ s) : S.IsFlowLine u A :=
  ⟨h.isConnectionPath, fun t ht => h.hasDerivAt t (hu ht)⟩

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The energy of a gradient line. -/
theorem IsFlowLine.integral_gradient_eq (h : S.IsFlowLine s A) (hs : MeasurableSet s) :
    ∫ t in s, ∫ x, ‖S.gradient (A t) x‖ ^ 2 ∂T.volume =
      ∫ t in s, ∫ x, ‖pathVelocity A t x‖ ^ 2 ∂T.volume :=
  setIntegral_congr_fun hs fun t ht => by simp only [h.velocity_eq ht, norm_neg]

omit [T2Space N] in
/-- The energy on a smaller interval. -/
theorem IsFlowLine.integral_velocity_le {a b c d : ℝ} (h : S.IsFlowLine (Ioo a b) A) (hac : a ≤ c)
    (hdb : d ≤ b) : ∫ t in Ioo c d, ∫ x, ‖pathVelocity A t x‖ ^ 2 ∂T.volume ≤
      ∫ t in Ioo a b, ∫ x, ‖S.gradient (A t) x‖ ^ 2 ∂T.volume := by
  have h1 : Continuous fun p : ℝ × N => ‖pathVelocity A p.1 p.2‖ ^ 2 :=
    h.isConnectionPath.velocity.isSmooth.continuous_norm.pow 2
  have h2 : Continuous fun s => ∫ x, ‖pathVelocity A s x‖ ^ 2 ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun s x => ‖pathVelocity A s x‖ ^ 2) h1 isCompact_univ
  rw [h.integral_gradient_eq measurableSet_Ioo]
  exact setIntegral_mono_set
    ((h2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun t => integral_nonneg fun x => sq_nonneg _)
      (.of_forall (Ioo_subset_Ioo hac hdb))

variable (F) in
/-- **Gradient lines with little energy are slow**, with one constant for all bounded slice
terms. -/
theorem exists_velocity_le_of_bound_le (K : ℝ≥0) : ∃ ε > 0, ∃ C > 0, ∀ S : SliceTerm F,
    S.bound ≤ K → ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t e : ℝ),
      S.IsFlowLine (Ioo (t - 1) (t + 1)) A → 0 ≤ e → e ≤ ε →
        ∫ s in Ioo (t - 1) (t + 1), ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤ e ^ 2 →
          ∀ s, |s - t| ≤ 1 / 2 → ∀ x, ‖S.gradient (A s) x‖ ≤ C * e := by
  obtain ⟨K', hK', hS⟩ := exists_velocity_le_strip F K
  obtain ⟨ε, hε, C, hC, h⟩ := exists_le_of_strip (N := N) hK'
  refine ⟨ε, hε, C, hC, fun S hSK A t e hA he heε hint s hs x => ?_⟩
  have h1 := h (fun p => ‖pathVelocity A p.1 p.2‖) t e
    hA.isConnectionPath.velocity.isSmooth.continuous_norm (fun p => norm_nonneg _) he heε
    (fun s r m y hr hsr hm => ?_) s x hs
  · rw [abs_le] at hs
    rwa [hA.velocity_eq ⟨by linarith, by linarith⟩, norm_neg] at h1
  · have h1 := abs_le.1 (le_refl |s - t|)
    refine (hS S hSK A s r m (hA.mono (Ioo_subset_Ioo (by linarith) (by linarith))) hr
      (by linarith [abs_nonneg (s - t)]) hm y).trans ?_
    gcongr
    exact Real.sqrt_le_iff.2
      ⟨he, (hA.integral_velocity_le (by linarith) (by linarith)).trans hint⟩

variable (S) in
/-- **Gradient lines with little energy are slow.** -/
theorem exists_velocity_le : ∃ ε > 0, ∃ C > 0,
    ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t e : ℝ), S.IsFlowLine (Ioo (t - 1) (t + 1)) A →
      0 ≤ e → e ≤ ε →
        ∫ s in Ioo (t - 1) (t + 1), ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤ e ^ 2 →
          ∀ s, |s - t| ≤ 1 / 2 → ∀ x, ‖S.gradient (A s) x‖ ≤ C * e :=
  (exists_velocity_le_of_bound_le F S.bound).imp fun _ h => ⟨h.1, h.2.imp fun _ h =>
    ⟨h.1, h.2 S le_rfl⟩⟩

end SliceTerm

end FurtherProofs.InstantonKnot
