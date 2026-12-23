/-
The term of the parallel circles of a flat tube as a function of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections

/-!
# The term of the parallel circles as a function of paths

The term of the parallel circles of a flat tube is a function of the place in the slice and of the
path which the connection gives.  The function has bounded derivatives.  So the covariant
derivatives of the term and of its derivative are bounded by integrals over the circles.

## Main definitions

* `FurtherProofs.InstantonKnot.axisField`: the function.
* `FurtherProofs.InstantonKnot.FlatTube.term`: the term in the coordinates.
* `FurtherProofs.InstantonKnot.FlatTube.termDeriv`: its derivative.

## Main results

* `FurtherProofs.InstantonKnot.hasBoundedDerivs_axisField`
* `FurtherProofs.InstantonKnot.FlatTube.exists_orderSize_term_le`,
  `FurtherProofs.InstantonKnot.FlatTube.exists_orderSize_termDeriv_le`: the covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Laplacian
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Calculus

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : X → Y}

/-- The derivatives up to an order of a composition. -/
theorem exists_enorm_iteratedFDeriv_comp_le_pow (hG : ∀ n, HasBoundedDerivs n G) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : Z → X, ContDiff ℝ ∞ w → ∀ (z : Z) (K : ℝ≥0), 1 ≤ K →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i w z‖ₑ ≤ K ^ i) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => G (w z)) z‖ₑ ≤ C * K ^ m := by
  choose C hC using fun i => (hG i).exists_enorm_iteratedFDeriv_comp_le (X := Z)
  refine ⟨∑ i ∈ Finset.range (m + 1), C i, fun w hw z K hK h i hi => ?_⟩
  refine (hC i w (hw.of_le (mod_cast le_top)) z K fun j hj hj' => h j hj (hj'.trans hi)).trans
    (mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))) ?_)
  exact pow_le_pow_right₀ (ENNReal.one_le_coe_iff.2 hK) hi

/-- The derivatives up to an order of the derivative along a family of vectors. -/
theorem exists_enorm_iteratedFDeriv_fderiv_le_pow (hG : ∀ n, HasBoundedDerivs n G) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w u : Z → X, ContDiff ℝ ∞ w → ContDiff ℝ ∞ u → ∀ (z : Z) (K B : ℝ≥0), 1 ≤ K →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i w z‖ₑ ≤ K ^ i) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u z‖ₑ ≤ B * K ^ i) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ G (w z) (u z)) z‖ₑ ≤ C * B * K ^ m := by
  choose C hC using fun i => (hG (i + 1)).fderiv.exists_enorm_iteratedFDeriv_comp_le (X := Z)
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), i.choose j * C j,
    fun w u hw hu z K B hK h h' i hi => ?_⟩
  have h1 : ContDiff ℝ i fun z => fderiv ℝ G (w z) :=
    (hG (i + 1)).fderiv.contDiff.comp (hw.of_le (mod_cast le_top))
  have h2 : ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ G (w z) (u z)) z‖ₑ ≤
      (∑ j ∈ Finset.range (i + 1), i.choose j * C j : ℝ≥0) * (B * (K : ℝ≥0∞) ^ i) := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_iteratedFDeriv_clm_apply h1
      (hu.of_le (mod_cast le_top)) z le_rfl)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofNNReal_finsetSum,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h3 := hC j w (hw.of_le (mod_cast le_top)) z K fun l hl hl' =>
      h l hl (hl'.trans (hj'.trans hi))
    have h4 := h' (i - j) ((Nat.sub_le i j).trans hi)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
      ofReal_norm, ENNReal.ofReal_natCast]
    refine (mul_le_mul' (mul_le_mul_right h3 _) h4).trans_eq ?_
    have h5 : (K : ℝ≥0∞) ^ i = K ^ j * K ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [h5]
    push_cast
    ring
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (i + 1), i.choose j * C j) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))) (mul_le_mul' le_rfl ?_)
  exact pow_le_pow_right₀ (ENNReal.one_le_coe_iff.2 hK) hi

/-- The derivative of a function in a direction in which it vanishes. -/
theorem fderiv_apply_eq_zero {x u : X} (hG : DifferentiableAt ℝ G x)
    (h : ∀ t : ℝ, G (x + t • u) = 0) : fderiv ℝ G x u = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h2 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => x + t • u) (l := G)
    (by simpa using hG.hasFDerivAt) h1
  have h3 : (G ∘ fun t : ℝ => x + t • u) = fun _ => 0 := funext h
  rw [h3] at h2
  simpa using h2.unique (hasDerivAt_const 0 0)

/-- The remainder of second order. -/
theorem exists_enorm_sub_sub_fderiv_le (hG : HasBoundedDerivs 2 G) : ∃ C : ℝ≥0, ∀ x u,
    ‖G (x + u) - G x - fderiv ℝ G x u‖ₑ ≤ C * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := hG.fderiv.exists_enorm_sub_le
  refine ⟨C, fun x u => ?_⟩
  have h := (convex_closedBall x ‖u‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := G)
    (φ := fderiv ℝ G x) (C := C * ‖u‖) (fun y _ => hG.contDiff.differentiable (by simp) y)
    (fun y hy => ?_) (Metric.mem_closedBall_self (norm_nonneg u)) (y := x + u) (by simp)
  · rw [add_sub_cancel_left] at h
    refine ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal h)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C.coe_nonneg, ofReal_norm,
      ENNReal.ofReal_coe_nnreal, mul_assoc, sq]
  · have h1 : ‖fderiv ℝ G y - fderiv ℝ G x‖₊ ≤ C * ‖y - x‖₊ := by
      have := hC x (y - x)
      rw [add_sub_cancel, enorm_eq_nnnorm, enorm_eq_nnnorm] at this
      exact_mod_cast this
    exact (NNReal.coe_le_coe.2 h1).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) C.coe_nonneg)

/-- The first derivative of the derivative along a family of vectors. -/
theorem exists_enorm_fderiv_fderiv_le (hG : HasBoundedDerivs 2 G) : ∃ C : ℝ≥0,
    ∀ (w u : Z → X) (z : Z), DifferentiableAt ℝ w z → DifferentiableAt ℝ u z →
      ‖fderiv ℝ (fun z => fderiv ℝ G (w z) (u z)) z‖ₑ ≤
        C * (‖fderiv ℝ u z‖ₑ + ‖fderiv ℝ w z‖ₑ * ‖u z‖ₑ) := by
  obtain ⟨C, hC⟩ := hG.fderiv.exists_enorm_le
  obtain ⟨D, hD⟩ := hG.fderiv.fderiv.exists_enorm_le
  refine ⟨C + D, fun w u z hw hu => ?_⟩
  have h1 : HasFDerivAt (fun z => fderiv ℝ G (w z) (u z)) _ z :=
    ((hG.fderiv.contDiff.differentiable (by simp) (w z)).hasFDerivAt.comp z
      hw.hasFDerivAt).clm_apply hu.hasFDerivAt
  have hC1 : ‖fderiv ℝ G (w z)‖₊ ≤ C := by exact_mod_cast hC (w z)
  have hD1 : ‖fderiv ℝ (fderiv ℝ G) (w z)‖₊ ≤ D := by exact_mod_cast hD (w z)
  have h2 : ‖fderiv ℝ (fun z => fderiv ℝ G (w z) (u z)) z‖₊ ≤
      (C + D) * (‖fderiv ℝ u z‖₊ + ‖fderiv ℝ w z‖₊ * ‖u z‖₊) := by
    rw [h1.fderiv]
    refine (nnnorm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.opNNNorm_comp_le _ _).trans
      (mul_le_mul' (hC1.trans le_self_add) le_rfl)) ?_).trans_eq (mul_add _ _ _).symm)
    refine (ContinuousLinearMap.le_opNNNorm _ _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    exact (ContinuousLinearMap.opNorm_flip _).trans_le ((ContinuousLinearMap.opNNNorm_comp_le _
      _).trans (mul_le_mul' (hD1.trans le_add_self) le_rfl))
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h2

end Calculus

variable {R r : ℝ}

/-- The axis of the transport along a path, with the weight of a tube at a place of the slice. -/
def axisField (R r : ℝ) (z : EuclideanSpace ℝ (Fin 3) × PathSpace) : ℍ[ℝ] :=
  -(Δ (tubePotential R) z.1) • rotationAxis r z.2.turn

theorem axisField_eq_zero (hR : 0 < R) {z : EuclideanSpace ℝ (Fin 3) × PathSpace}
    (hz : ¬ (R / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ R)) : axisField R r z = 0 := by
  rw [axisField, laplacian_tubePotential hR hz, neg_zero, zero_smul]

theorem contDiff_laplacian_tubePotential (R : ℝ) : ContDiff ℝ ∞ (Δ (tubePotential R)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact ContDiff.sum fun i _ => (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 3)) ℝ _).contDiff.comp
      ((contDiff_tubePotential R).iteratedFDeriv_right (i := 2) le_rfl)

/-- **The derivatives of the term** as a function of paths are bounded. -/
theorem hasBoundedDerivs_axisField (hR : 0 < R) (hr : 0 < r) (n : ℕ) :
    HasBoundedDerivs n (axisField R r) := by
  have h1 : HasCompactSupport (Δ (tubePotential R)) :=
    .intro (isCompact_closedBall 0 R) fun y hy => laplacian_tubePotential hR fun h =>
      hy (mem_closedBall_zero_iff.2 h.2)
  have h2 : HasBoundedDerivs n fun z : EuclideanSpace ℝ (Fin 3) × PathSpace =>
      -(Δ (tubePotential R) z.1) :=
    ((HasBoundedDerivs.of_hasCompactSupport (contDiff_laplacian_tubePotential R) h1).comp_clm
      (.fst ℝ (EuclideanSpace ℝ (Fin 3)) PathSpace)).neg
  exact h2.bilinear (.lsmul ℝ ℝ) (.comp_contDiff (contDiff_rotationAxis hr)
    ((PathSpace.hasBoundedDerivs_turn n).comp_clm (.snd ℝ (EuclideanSpace ℝ (Fin 3)) PathSpace)))

namespace FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ)
  {F : QuaternionBundle T} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

omit [FiniteDimensional ℝ E] in
theorem path_add_period (hχ : IsShellWeight σ ρ R χ) (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (n : ℤ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : U.path F χ a (v.1 + n * ℓ, v.2) = U.path F χ a v := by
  rw [show (v.1 + n * ℓ, v.2) = v + (n * ℓ, 0) from Prod.ext rfl (add_zero _).symm]
  exact linePath_add (U.pull_add_period hχ _ n) v

omit [FiniteDimensional ℝ E] in
theorem state_add_period (hχ : IsShellWeight σ ρ R χ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (n : ℤ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : U.state F χ A (v.1 + n * ℓ, v.2) = U.state F χ A v := by
  have h := linePath_add (ℓ := ℓ) (U.pull_add_period hχ (U.baseComponent F) n) v
  rw [show v + (n * ℓ, 0) = (v.1 + n * ℓ, v.2) from Prod.ext rfl (add_zero _)] at h
  rw [state, state, h, U.path_add_period hχ]

omit [FiniteDimensional ℝ E] in
/-- **The transport along a circle.** -/
theorem turn_state (hχ : IsShellWeight σ ρ R χ) (hA : F.IsConnection A) (hσ : σ < R / 2)
    (hR : R < ρ) (hv : R / 2 ≤ ‖v.2‖) (hv' : ‖v.2‖ ≤ R) : (U.state F χ A v).2.turn =
      PropertyP.transport (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) ℓ := by
  have hvd : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv, hv'.trans_lt hR⟩
  have h1 := (U.contDiff_pull hχ (U.contMDiffOn_baseComponent (F := F))).continuous
  have h2 := (U.contDiff_pull hχ (U.contMDiffOn_component hA.1)).continuous
  have h3 (s : ℝ) : (U.pull χ (U.baseComponent F) + U.pull χ (U.component F A)) (v.1 + s, v.2) =
      F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s := by
    rw [U.alongCurve_eq hvd, Pi.add_apply, pull, pull, hχ.eq_one hv hv', one_smul, one_smul,
      smul_add, add_comm]
    rfl
  rw [state, path, ← linePath_fun_add h1 h2, turn_linePath (h1.add h2) fun s => by
    rw [h3]
    exact (U.isImaginaryPath_alongCurve hvd hA).re s]
  exact congrArg (PropertyP.transport · ℓ) (funext h3)

variable (F) in
/-- The term of the parallel circles in the coordinates. -/
def term (R r : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := axisField R r (U.state F χ A v)

variable (F) in
/-- The derivative of the term in the coordinates. -/
def termDeriv (R r : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  fderiv ℝ (axisField R r) (U.state F χ A v) (0, U.path F χ a v)

omit [FiniteDimensional ℝ E] in
theorem isShellFunction_term (hχ : IsShellWeight σ ρ R χ) (hR0 : 0 < R) (hr : 0 < r)
    (hA : F.forms.IsSmooth A) : IsShellFunction ℓ σ ρ R (U.term F R r χ A) where
  contDiffOn := ((contDiff_infty.2 fun n => (hasBoundedDerivs_axisField hR0 hr n).contDiff).comp
    (U.contDiff_state hχ hA)).contDiffOn
  add_period n _ := congrArg (axisField R r) (U.state_add_period hχ A n _)
  eq_zero _ h := axisField_eq_zero hR0 h

omit [FiniteDimensional ℝ E] in
theorem isShellFunction_termDeriv (hχ : IsShellWeight σ ρ R χ) (hR0 : 0 < R) (hr : 0 < r)
    (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) :
    IsShellFunction ℓ σ ρ R (U.termDeriv F R r χ A a) where
  contDiffOn := (((contDiff_infty.2 fun n =>
    (hasBoundedDerivs_axisField hR0 hr (n + 1)).fderiv.contDiff).comp
      (U.contDiff_state hχ hA)).clm_apply
        (contDiff_const.prodMk (U.contDiff_path hχ ha))).contDiffOn
  add_period n _ := by rw [termDeriv, termDeriv, U.state_add_period hχ, U.path_add_period hχ]
  eq_zero _ h := fderiv_apply_eq_zero ((hasBoundedDerivs_axisField hR0 hr 1).contDiff.differentiable
    (by simp) _) fun t => axisField_eq_zero hR0 (by simpa [state] using h)

/-- **The covariant derivatives of the term.** -/
theorem exists_orderSize_term_le [T2Space M] (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ) (hR0 : 0 < R)
    (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (m : ℕ) : ∃ C : ℝ≥0, ∀ A, F.forms.IsSmooth A →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ∀ K : ℝ≥0, 1 ≤ K →
        (∀ i, 1 ≤ i → i ≤ m → U.average (F.forms.orderSize i A) v.2 ≤ K ^ i) →
          F.values.orderSize m (U.spread F R (U.term F R r χ A)) (U.map v) ≤ C * K ^ m := by
  obtain ⟨C, hC⟩ := U.exists_orderSize_spread_le F hℓ hσ hR m
  obtain ⟨D, hD⟩ := U.exists_enorm_iteratedFDeriv_state_le (F := F) hχ hℓ hσ hR m
  obtain ⟨B, hB⟩ := exists_enorm_iteratedFDeriv_comp_le_pow (Z := ℝ × EuclideanSpace ℝ (Fin 3))
    (hasBoundedDerivs_axisField hR0 hr) m
  refine ⟨C * (B * (1 + D) ^ m), fun A hA v hv hv' K hK h => ?_⟩
  refine (hC _ (U.isShellFunction_term hχ hR0 hr hA) v hv hv' _ (hB _ (U.contDiff_state hχ hA) v
    ((1 + D) * K) (one_le_mul le_self_add hK) fun i hi hi' => (hD A hA v hv hv' K hK h i hi
      hi').trans (pow_le_pow_left' (ENNReal.coe_le_coe.2 (mul_le_mul' le_add_self le_rfl)) i))
        ).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]

/-- **The covariant derivatives of the derivative of the term.** -/
theorem exists_orderSize_termDeriv_le [T2Space M] (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (m : ℕ) : ∃ C : ℝ≥0, ∀ A a,
      F.forms.IsSmooth A → F.forms.IsSmooth a → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
        R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ∀ K B : ℝ≥0, 1 ≤ K →
          (∀ i, 1 ≤ i → i ≤ m → U.average (F.forms.orderSize i A) v.2 ≤ K ^ i) →
          (∀ i ≤ m, U.average (F.forms.orderSize i a) v.2 ≤ B * K ^ i) →
            F.values.orderSize m (U.spread F R (U.termDeriv F R r χ A a)) (U.map v) ≤
              C * B * K ^ m := by
  obtain ⟨C, hC⟩ := U.exists_orderSize_spread_le F hℓ hσ hR m
  obtain ⟨D, hD⟩ := U.exists_enorm_iteratedFDeriv_state_le (F := F) hχ hℓ hσ hR m
  choose P hP using U.exists_enorm_iteratedFDeriv_path_le (F := F) hχ hℓ hσ hR
  obtain ⟨Q, hQ⟩ := exists_enorm_iteratedFDeriv_fderiv_le_pow (Z := ℝ × EuclideanSpace ℝ (Fin 3))
    (hasBoundedDerivs_axisField hR0 hr) m
  let J : PathSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) × PathSpace := .inr ℝ _ _
  set S : ℝ≥0 := ∑ i ∈ Finset.range (m + 1), ‖J‖₊ * P i
  refine ⟨C * (Q * S * (1 + D) ^ m), fun A a hA ha v hv hv' K B hK h h' => ?_⟩
  have h1 (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (fun v => J (U.path F χ a v)) v‖ₑ ≤
      (S * B : ℝ≥0) * ((1 + D) * K : ℝ≥0) ^ i := by
    refine (enorm_iteratedFDeriv_comp_left_le J ((U.contDiff_path hχ ha).of_le
      (mod_cast le_top)) v).trans ((mul_le_mul' le_rfl ((hP i a ha v hv hv').trans
        (mul_le_mul' le_rfl (h' i hi)))).trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul' (Finset.single_le_sum
      (f := fun i => ‖J‖₊ * P i) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) le_rfl)) (pow_le_pow_left' ?_ i)
    exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add)
  refine (hC _ (U.isShellFunction_termDeriv hχ hR0 hr hA ha) v hv hv' _ (hQ _
    (fun v => J (U.path F χ a v)) (U.contDiff_state hχ hA) (J.contDiff.comp (U.contDiff_path hχ ha))
      v ((1 + D) * K) (S * B) (one_le_mul le_self_add hK) (fun i hi hi' =>
        (hD A hA v hv hv' K hK h i hi hi').trans (pow_le_pow_left' (ENNReal.coe_le_coe.2
          (mul_le_mul' le_add_self le_rfl)) i)) h1)).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, mul_pow]
  ring

end FlatTube

end FurtherProofs.InstantonKnot
