/-
Bounds of all orders on strips of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Symbol

/-!
# Bounds of all orders on strips

Let `a` be a one-form on a cylinder over a closed three-manifold, with values in a bundle which
comes from the slice.  If the covariant derivatives of `(d*, d⁺) a` up to each order are bounded by
those of `a` on every slice of a strip, up to a small number, and if `a` is small in the mean, then
all its covariant derivatives are small on the central slice.

The proof is by induction on the order.  The covariant derivative of `a` is again a one-form, with
values in the one-forms, and the operator commutes with the derivative up to the curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.symbolMap_gradient_swapForm`: the operator and the
  covariant derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_strip`: the bounds on strips.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The contracted curvature** is smooth. -/
theorem MetricBundle.isSmooth_symbolCurvature [BoundarylessManifold I M] {F : MetricBundle T V}
    {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} (h : IsParallelSymbol F F' γ) {u : M → V}
    (hu : F.IsSmooth u) : F'.forms.IsSmooth fun p => F.symbolCurvature γ p (u p) := by
  have hg := isSmooth_gradient hu
  have h1 : (fun p => F.symbolCurvature γ p (u p)) = fun p =>
      symbolMap (formsSymbol γ) (F.forms.gradient (F.gradient u) p) -
        F'.gradient (fun q => symbolMap γ (F.gradient u q)) p :=
    funext fun p => eq_sub_of_add_eq' (h.symbolMap_gradient_gradient hu p).symm
  rw [h1]
  exact ((isParallelSymbol_iff.1 h.forms).isSmooth (isSmooth_gradient hg)).sub
    (isSmooth_gradient ((isParallelSymbol_iff.1 h).isSmooth hg))

end Field

section Swap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem norm_swapForm {n : ℕ} (a : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) :
    ‖swapForm a‖ = ‖a‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [PiLp.norm_sq_eq_of_L2, swapForm_apply]
  exact Finset.sum_comm

/-- The transposition of one-forms with values in the values of the deformation operator. -/
theorem MetricBundle.isParallel_swapForm_values (F : MetricBundle T V) :
    IsParallel F.values.forms F.forms.values swapForm where
  turn {k x} hk a := by
    ext i j
    simp [forms_turn_apply, values_turn_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  form {k x} hk i a := by
    ext j m
    simp [forms_form_apply, values_form_apply]
    abel

/-- The symbol of the deformation operator on the derivative of a one-form. -/
private theorem symbolMap_swapForm
    (b : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) :
    symbolMap (valueSymbol (PiLp 2 fun _ : Fin 4 => V)) (mapForm 4 swapForm b) =
      swapForm (symbolMap (formsSymbol (valueSymbol V)) b) := by
  ext l i
  simp [symbolMap_apply, valueSymbol_apply, Finset.sum_apply]

/-- **The deformation operator and the covariant derivative** of a one-form. -/
theorem MetricBundle.symbolMap_gradient_swapForm [BoundarylessManifold I M] {F : MetricBundle T V}
    {a : M → PiLp 2 fun _ : Fin 4 => V} (ha : F.forms.IsSmooth a) (x : M) :
    symbolMap (valueSymbol (PiLp 2 fun _ : Fin 4 => V))
        (F.forms.forms.gradient (fun y => swapForm (F.forms.gradient a y)) x) =
      swapForm (F.values.gradient (fun y => symbolMap (valueSymbol V) (F.forms.gradient a y)) x +
        F.forms.symbolCurvature (valueSymbol V) x (a x)) := by
  have h1 : F.forms.forms.gradient (fun y => swapForm (F.forms.gradient a y)) x =
      mapForm 4 swapForm (F.forms.forms.gradient (F.forms.gradient a) x) := PiLp.ext
    (F.isParallel_swapForm.deriv ((isSmooth_gradient ha).isDiffAt x))
  rw [h1, symbolMap_swapForm, F.isParallelSymbol_valueSymbol.symbolMap_gradient_gradient ha]

/-- The sizes of the two sides. -/
theorem MetricBundle.orderSize_symbolMap_swapForm_le [hE : CompleteSpace E]
    [BoundarylessManifold I M] {F : MetricBundle T V}
    {a : M → PiLp 2 fun _ : Fin 4 => V} (ha : F.forms.IsSmooth a) (m : ℕ) (x : M) :
    F.forms.values.orderSize m (fun p => symbolMap (valueSymbol (PiLp 2 fun _ : Fin 4 => V))
        (F.forms.forms.gradient (fun y => swapForm (F.forms.gradient a y)) p)) x ≤
      F.values.orderSize (m + 1) (fun p => symbolMap (valueSymbol V) (F.forms.gradient a p)) x +
        F.values.forms.orderSize m
          (fun p => F.forms.symbolCurvature (valueSymbol V) p (a p)) x := by
  obtain rfl : hE = complete_of_proper := rfl
  have h1 : F.values.IsSmooth fun p => symbolMap (valueSymbol V) (F.forms.gradient a p) :=
    (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmooth (isSmooth_gradient ha)
  have h2 := isSmooth_gradient h1
  have h3 := isSmooth_symbolCurvature F.isParallelSymbol_valueSymbol ha
  set f := F.values.gradient fun p => symbolMap (valueSymbol V) (F.forms.gradient a p)
  set g := fun p => F.forms.symbolCurvature (valueSymbol V) p (a p)
  have h4 : (fun p => symbolMap (valueSymbol (PiLp 2 fun _ : Fin 4 => V))
      (F.forms.forms.gradient (fun y => swapForm (F.forms.gradient a y)) p)) =
        fun p => swapForm (f p + g p) := funext (symbolMap_gradient_swapForm ha)
  rw [h4]
  refine (F.isParallel_swapForm_values.orderSize_le (f := fun p => f p + g p)
    (fun v => (norm_swapForm v).le) m (h2.add h3) x).trans ?_
  exact (orderSize_add_le m h2 h3 x).trans (add_le_add le_add_self le_rfl)

end Swap

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] {n : ℕ} {T : MetricFrame (𝓘(ℝ, ℝ).prod I) (ℝ × N) n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The bundle is the same at all times. -/
private def IsInvariant (F : MetricBundle T V) : Prop :=
  ∀ c, F.IsIdentification F (translate N c)

omit [CompactSpace N] in
/-- Every point is a translate of a point of the slice. -/
private theorem translate_zero (p : ℝ × N) : translate N p.1 (0, p.2) = p := by
  simp [translate]

private theorem isCompact_slice : IsCompact ({0} ×ˢ univ : Set (ℝ × N)) :=
  isCompact_singleton.prod isCompact_univ

/-- The curvature is bounded. -/
private theorem IsInvariant.exists_norm_curvatureMap_le (hF : IsInvariant F) :
    ∃ K : ℝ≥0, ∀ p i j, ‖F.curvatureMap i j p‖ ≤ K := by
  obtain ⟨R, hR⟩ := F.exists_norm_curvatureMap_le isCompact_slice
  refine ⟨R.toNNReal, fun p i j => ?_⟩
  rw [← translate_zero p, ← (hF p.1).curvatureMap_eq (mem_univ _)]
  exact (hR _ (mk_mem_prod rfl (mem_univ _)) i j).trans (Real.le_coe_toNNReal R)

variable [T2Space N]

omit [I.Boundaryless] in
/-- Images under fields of linear maps which are the same at all times. -/
private theorem IsInvariant.exists_orderSize_field_le (hF : IsInvariant F) (hF' : IsInvariant F')
    {Y : ℝ × N → V →L[ℝ] W} (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x))
    (h : ∀ c p, Y (translate N c p) = Y p) (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ p,
      F'.orderSize m (fun y => Y y (u y)) p ≤ C * F.orderSize m u p := by
  obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_field_le hY isCompact_slice m
  refine ⟨C, fun u hu p => ?_⟩
  rw [← translate_zero p, ← (hF p.1).orderSize_comp m (mem_univ _) (hu.isSmoothAt _),
    ← (hF' p.1).orderSize_comp m (mem_univ _) ((hY u hu).isSmoothAt _)]
  have h1 := hC (u ∘ translate N p.1) (MetricBundle.isSmooth_iff.2 fun q =>
    ((hF p.1).isSmoothAt_comp_iff (mem_univ q)).2 (hu.isSmoothAt _)) (0, p.2)
      (mk_mem_prod rfl (mem_univ _))
  refine le_trans (le_of_eq ?_) h1
  exact congrArg (fun f => F'.orderSize m f (0, p.2)) (funext fun q => by simp [h])

/-- The contracted curvature of a section. -/
private theorem IsInvariant.exists_orderSize_symbolCurvature_le (hF : IsInvariant F)
    (hF' : IsInvariant F') {γ : Fin n → V →L[ℝ] W} (h : IsParallelSymbol F F' γ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ p,
      F'.forms.orderSize m (fun y => F.symbolCurvature γ y (u y)) p ≤ C * F.orderSize m u p :=
  hF.exists_orderSize_field_le (fun c => (hF' c).forms)
    (fun _ hu => MetricBundle.isSmooth_symbolCurvature h hu)
    (fun c p => by simp only [MetricBundle.symbolCurvature, (hF c).curvatureMap_eq (mem_univ p)]) m

end Invariant

/-- A linear inequality on strips. -/
private theorem exists_le_of_strip_linear {N : Type*} [TopologicalSpace N] [CompactSpace N]
    {C w : ℝ} (hC : 0 < C) (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ C' > 0, ∀ (φ : ℝ × N → ℝ) (t e : ℝ), Continuous φ → (∀ p, 0 ≤ φ p) → 0 ≤ e →
      (∀ s r m y, 0 < r → |s - t| + r ≤ w → (∀ p : ℝ × N, |p.1 - s| < r → φ p ≤ m) →
        φ (s, y) ≤ C * (r * m + (r ^ 2)⁻¹ * e)) → ∀ y, φ (t, y) ≤ C' * e := by
  obtain ⟨ε, hε, C', hC', h⟩ := exists_le_of_strip (N := N) (C := C * (w ^ 2)⁻¹) (by positivity)
  refine ⟨C', hC', fun φ t e hφ hφ0 he hs y => ?_⟩
  set l := ε / (1 + e)
  have hl : 0 < l := by positivity
  have hle : l * e ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := h (fun p => l * φ (t + w * p.1, p.2)) 0 (l * e) (by fun_prop)
    (fun p => mul_nonneg hl.le (hφ0 _)) (by positivity) hle (fun s r m y hr hsr hm => ?_) 0 y
      (by simp)
  · rw [mul_zero, add_zero, mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hl
  have hm0 : 0 ≤ m := (mul_nonneg hl.le (hφ0 _)).trans (hm (s, y) (by simpa))
  have h2 := hs (t + w * s) (w * r) (m / l) y (by positivity) ?_ fun p hp => ?_
  · calc l * φ (t + w * s, y) ≤ l * (C * (w * r * (m / l) + ((w * r) ^ 2)⁻¹ * e)) := by gcongr
      _ = C * (w * (r * m) + (w ^ 2)⁻¹ * ((r ^ 2)⁻¹ * (l * e))) := by
        field_simp
      _ ≤ C * ((w ^ 2)⁻¹ * (r * m) + (w ^ 2)⁻¹ * ((r ^ 2)⁻¹ * (l * e))) := by
        have : w ≤ (w ^ 2)⁻¹ := hw1.trans (one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hw.le hw1))
        gcongr
      _ = C * (w ^ 2)⁻¹ * (r * m + (r ^ 2)⁻¹ * (l * e)) := by ring
      _ ≤ _ := by
        have : 0 ≤ r ^ 2 * m := by positivity
        gcongr
        linarith
  · rw [sub_zero] at hsr
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hw, ← mul_add]
    exact mul_le_of_le_one_right hw.le hsr
  · have h3 := hm ((p.1 - t) / w, p.2) ?_
    · rw [le_div_iff₀ hl, mul_comm]
      simpa [mul_div_cancel₀ _ hw.ne'] using h3
    · have h4 : (p.1 - t) / w - s = (p.1 - (t + w * s)) / w := by
        field_simp
        ring
      rw [h4, abs_div, abs_of_pos hw, div_lt_iff₀ hw, mul_comm r]
      exact hp

section Strip

/- The frame `T'` of the cylinder is a variable, so that its dimension is `4` and not `3 + 1`. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod I) (ℝ × N) 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T' V}

/-- The bound of the form itself. -/
private theorem IsInvariant.exists_norm_le (hF : IsInvariant F) (hT : T.cylinder = T') (K : ℝ≥0)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : ∃ C : ℝ≥0,
      ∀ (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V) (t : ℝ) (ε : ℝ≥0), F.forms.IsSmooth a →
      (∀ s, |s - t| < w → ∀ b : ℝ≥0, (∀ y, ‖a (s, y)‖ ≤ b) → ∀ y,
        ‖symbolMap (valueSymbol V) (F.forms.gradient a (s, y))‖ ≤ K * b + ε) →
      ∫ p in Ioo (t - w) (t + w) ×ˢ univ, ‖a p‖ ^ 2 ∂T'.volume ≤ ε ^ 2 →
        ∀ y, ‖a (t, y)‖ ≤ C * ε := by
  subst hT
  obtain ⟨R, hR⟩ := hF.exists_norm_curvatureMap_le
  obtain ⟨C, hC, h⟩ := MetricBundle.exists_norm_le_strip T V
  obtain ⟨C', hC', h'⟩ := exists_le_of_strip_linear (N := N)
    (C := C * ((1 + R) * (1 + K) + (1 + R) + 1)) (by positivity) hw hw1
  lift C' to ℝ≥0 using hC'.le
  refine ⟨C', fun a t ε ha hD hint y => h' (fun p => ‖a p‖) t ε ha.continuous_norm
    (fun p => norm_nonneg _) ε.2 (fun s r m y hr hsr hm => ?_) y⟩
  have hr1 : r ≤ 1 := by linarith [abs_nonneg (s - t)]
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (s, y) (by simpa))
  lift m to ℝ≥0 using hm0
  have hst := abs_le.1 (le_refl |s - t|)
  have h1 := h F a s r R ((1 + K) * m + ε) ha hr hr1 (fun p hp => ⟨hR p, ?_, ?_⟩) y
  · have h2 : √(∫ p in Ioo (s - r) (s + r) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume) ≤ ε := by
      refine Real.sqrt_le_iff.2 ⟨ε.2, (setIntegral_mono_set ?_ (ae_of_all _ fun p => sq_nonneg _)
        (.of_forall (prod_mono_left (Ioo_subset_Ioo (by linarith) (by linarith))))).trans hint⟩
      exact ((ha.continuous_norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono_left Ioo_subset_Icc_self)
    have h3 : 1 ≤ (r ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hr.le hr1)
    have h4 : r + r ^ 2 * R ≤ r * (1 + R) := by
      have : r ^ 2 * R ≤ r * R := by
        gcongr
        nlinarith
      linarith
    refine h1.trans ?_
    calc C * ((r + r ^ 2 * R) * ((1 + K) * m + ε) + (r ^ 2)⁻¹ * _)
        ≤ C * (r * (1 + R) * ((1 + K) * m + ε) + (r ^ 2)⁻¹ * ε) := by gcongr
      _ ≤ C * ((1 + R) * (1 + K) * (r * m) + ((1 + R) + 1) * ((r ^ 2)⁻¹ * ε)) := by
        have : r * ε ≤ (r ^ 2)⁻¹ * ε := by
          gcongr
          exact hr1.trans h3
        have : (1 + R) * (r * ε) ≤ (1 + R) * ((r ^ 2)⁻¹ * ε) := by gcongr
        gcongr ?_ * ?_
        linarith
      _ ≤ _ := by
        have h5 : 0 ≤ (1 + R) * (1 + K) * ((r ^ 2)⁻¹ * ε) := by positivity
        have h6 : 0 ≤ ((1 + R) + 1) * (r * m) := by positivity
        rw [mul_assoc C]
        gcongr
        linarith
  · refine (hm p hp).trans ?_
    nlinarith [m.2, K.2, ε.2, mul_nonneg K.2 m.2]
  · have h2 : |p.1 - t| < w := by
      have := abs_sub_le p.1 s t
      linarith
    have h3 := hD p.1 h2 m (fun y => hm (p.1, y) hp) p.2
    rw [symbolMap_apply] at h3
    refine h3.trans ?_
    linarith [m.2]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] in
private theorem IsInvariant.forms (hF : IsInvariant F) : IsInvariant F.forms :=
  fun c => (hF c).forms

/-- The bound of the derivative in the mean. -/
private theorem IsInvariant.exists_integral_gradient_le (hF : IsInvariant F)
    (hT : T.cylinder = T') {w : ℝ} (hw : 0 < w) : ∃ C : ℝ≥0,
      ∀ (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V) (t : ℝ) (ε : ℝ≥0), F.forms.IsSmooth a →
      (∀ p : ℝ × N, |p.1 - t| < w → ‖a p‖ ≤ ε ∧
        ‖symbolMap (valueSymbol V) (F.forms.gradient a p)‖ ≤ ε) →
      ∫ p in Ioo (t - w / 2) (t + w / 2) ×ˢ univ, ‖F.forms.gradient a p‖ ^ 2 ∂T'.volume ≤
        (C * ε) ^ 2 := by
  subst hT
  obtain ⟨R, hR⟩ := hF.forms.exists_norm_curvatureMap_le
  have hN := MetricBundle.isCurvatureBound_of_curvatureMap R.coe_nonneg hR
  let χ : ContDiffBump (0 : ℝ) := ⟨w / 2, 3 * w / 4, by positivity, by linarith⟩
  obtain ⟨C₁, hC₁⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    (χ.contDiff (n := 1)).continuous_deriv_one
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  lift C₁ to ℝ≥0 using hC₁0
  set B : ℝ≥0 := ‖symbolMap (valueSymbol V)‖₊
  set D : ℝ≥0 := 1 + B * (2 * C₁)
  set v : ℝ≥0 := (ENNReal.ofReal (2 * w) * T.volume univ).toNNReal
  refine ⟨NNReal.sqrt ((D ^ 2 + 8 * R) * v), fun a t ε ha h => ?_⟩
  set θ : ℝ × N → ℝ := fun p => χ (p.1 - t)
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ :=
    (χ.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_fst
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  set S : Set (ℝ × N) := Ioo (t - w) (t + w) ×ˢ univ
  have hS {p : ℝ × N} : p ∈ S ↔ |p.1 - t| < w := by
    simp only [S, mem_prod, mem_univ, and_true, mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hv : T.cylinder.volume.real S = v := by
    rw [measureReal_def, T.volume_cylinder, Measure.prod_prod, Real.volume_Ioo]
    congr 4
    ring
  have hvt : T.cylinder.volume S ≠ ⊤ := by
    rw [T.volume_cylinder, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  -- the bound of an integral over the strip
  have hint {g : ℝ × N → ℝ} {c : ℝ} (hg : ∀ p ∈ S, g p ^ 2 ≤ c) (hg0 : ∀ p ∉ S, g p = 0) :
      ∫ p, g p ^ 2 ∂T.cylinder.volume ≤ c * v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [hg0 p hp, zero_pow two_ne_zero], ← hv]
    exact (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const hvt.lt_top fun p hp => by simpa using hg p hp)
  set u := fun p => θ p • a p
  have hu : F.forms.IsSmooth u := ha.smul hθ
  have hsub (p) (hp : p ∈ tsupport u) : |p.1 - t| ≤ 3 * w / 4 := by
    refine closure_minimal (t := {p : ℝ × N | |p.1 - t| ≤ 3 * w / 4}) (fun p hp => ?_)
      (isClosed_le (by fun_prop) continuous_const) hp
    by_contra h'
    refine hp ?_
    show χ (p.1 - t) • a p = 0
    rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using (not_le.1 h').le), zero_smul]
  have hc : HasCompactSupport u := by
    refine ((isCompact_Icc (a := t - w) (b := t + w)).prod isCompact_univ).of_isClosed_subset
      (isClosed_tsupport u) fun p hp => ⟨?_, mem_univ _⟩
    have := abs_le.1 (hsub p hp)
    constructor <;> linarith
  have hgS {p : ℝ × N} (hp : p ∉ S) : F.forms.gradient u p = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport fun h' =>
      hp (hS.2 ((hsub p h').trans_lt (by linarith)))
  obtain ⟨J, hJ⟩ := hu.exists_isJet hc
  have e1 : F.forms.jetValue J =ᵐ[T.cylinder.volume] u := hJ.fst_ae_eq
  have e2 : F.forms.jetGradient J =ᵐ[T.cylinder.volume] F.forms.gradient u := hJ.snd_ae_eq
  have h1 := F.isParallelSymbol_valueSymbol.norm_sq_jetGradient_le isDiracSymbol_valueSymbol hN J
  rw [PropertyP.norm_sq_eq_integral e2, PropertyP.norm_sq_eq_integral (hJ.coeFn_diracOperator _),
    PropertyP.norm_sq_eq_integral e1] at h1
  have h2 : ∫ p, ‖u p‖ ^ 2 ∂T.cylinder.volume ≤ ε ^ 2 * v := by
    refine hint (fun p hp => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) fun p hp => ?_
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (h p (hS.1 hp)).1
    · rw [norm_eq_zero]
      exact image_eq_zero_of_notMem_tsupport fun h' =>
        hp (hS.2 ((hsub p h').trans_lt (by linarith)))
  have h3 : ∫ p, ‖∑ i, valueSymbol V i (F.forms.deriv i u p)‖ ^ 2 ∂T.cylinder.volume ≤
      (D * ε) ^ 2 * v := by
    refine hint (fun p hp => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) fun p hp => ?_
    · have h4 : ∑ i, valueSymbol V i (F.forms.deriv i u p) =
          θ p • symbolMap (valueSymbol V) (F.forms.gradient a p) +
            symbolMap (valueSymbol V) (T.cylinder.tensorDeriv _ θ p (a p)) := by
        rw [← map_smul, ← map_add, ← MetricBundle.gradient_smul (hθ.mdifferentiableAt (by simp))
          (ha.isDiffAt p), symbolMap_apply]
        rfl
      have h5 : ‖T.cylinder.tensorDeriv (PiLp 2 fun _ : Fin 4 => V) θ p‖ ≤ √(4 : ℕ) * C₁ := by
        refine T.cylinder.norm_tensorDeriv_le C₁.2 fun i => ?_
        have h6 := hθ.mdifferentiableAt (x := p) (by simp)
        refine Fin.cases ?_ (fun i => ?_) i
        · have h7 : frameDeriv (cylinderFrame T.frame) 0 θ p = deriv χ (p.1 - t) :=
            (frameDeriv_cylinderFrame_zero h6).trans (deriv_comp_sub_const χ t p.1)
          exact (congrArg abs h7).trans_le (hC₁ _)
        · have h7 : frameDeriv (cylinderFrame T.frame) i.succ θ p = 0 :=
            (frameDeriv_cylinderFrame_succ h6 i).trans
              (frameDeriv_fun_const T.frame i (χ (p.1 - t)) p.2)
          exact (congrArg abs h7).trans_le (by simp)
      have h6 : √(4 : ℕ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq zero_le_two
      rw [h6] at h5
      have h7 := h p (hS.1 hp)
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      have h8 := (mul_le_of_le_one_left (norm_nonneg _) (χ.le_one (x := p.1 - t))).trans h7.2
      have h9 := (symbolMap (valueSymbol V)).le_opNorm_of_le
        ((T.cylinder.tensorDeriv (PiLp 2 fun _ : Fin 4 => V) θ p).le_of_opNorm_le_of_le h5 h7.1)
      refine (add_le_add h8 h9).trans_eq ?_
      simp only [D, B]
      push_cast
      ring
    · rw [norm_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h4 : F.forms.deriv i u p = 0 :=
        congrArg (fun a : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V => a i) (hgS hp)
      rw [h4, map_zero]
  have h4 : ∫ p in Ioo (t - w / 2) (t + w / 2) ×ˢ univ, ‖F.forms.gradient a p‖ ^ 2
      ∂T.cylinder.volume ≤ ∫ p, ‖F.forms.gradient u p‖ ^ 2 ∂T.cylinder.volume := by
    refine (setIntegral_congr_fun (measurableSet_Ioo.prod .univ) fun p hp => ?_).trans_le
      (setIntegral_le_integral ((hu.memLp_gradient hc 2).integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun p => sq_nonneg _))
    have h5 : u =ᶠ[𝓝 p] a := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
      have h6 : |q.1 - t| ≤ w / 2 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      show χ (q.1 - t) • a q = a q
      rw [χ.one_of_mem_closedBall (by simpa using h6), one_smul]
    exact congrArg (‖·‖ ^ 2) (PiLp.ext fun i =>
      (MetricBundle.deriv_congr_of_eventuallyEq h5 i).symm)
  have h5 : ((NNReal.sqrt ((D ^ 2 + 8 * R) * v) : ℝ≥0) * ε : ℝ) ^ 2 =
      (D ^ 2 + 8 * R) * v * ε ^ 2 := by
    rw [mul_pow]
    exact congrArg (· * _) (congrArg NNReal.toReal (NNReal.sq_sqrt _))
  rw [h5]
  refine h4.trans (h1.trans ((add_le_add h3 (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
    ?_))
  push_cast
  ring

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] in
private theorem IsInvariant.values (hF : IsInvariant F) : IsInvariant F.values :=
  fun c => (hF c).values

/-- The bounds for a bundle which is the same at all times. -/
private theorem IsInvariant.exists_orderSize_le (hF : IsInvariant F) (hT : T.cylinder = T') (m : ℕ)
    (K : ℝ≥0) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : ∃ C : ℝ≥0,
      ∀ (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V) (t : ℝ) (ε : ℝ≥0), F.forms.IsSmooth a →
      (∀ i ≤ m, ∀ s, |s - t| < w → ∀ b : ℝ≥0, (∀ y, F.forms.orderSize i a (s, y) ≤ b) → ∀ y,
        F.values.orderSize i (fun p => symbolMap (valueSymbol V) (F.forms.gradient a p)) (s, y) ≤
          K * b + ε) →
      ∫ p in Ioo (t - w) (t + w) ×ˢ univ, ‖a p‖ ^ 2 ∂T'.volume ≤ ε ^ 2 →
        ∀ y, F.forms.orderSize m a (t, y) ≤ C * ε := by
  induction m generalizing V w with
  | zero =>
    obtain ⟨C, hC⟩ := hF.exists_norm_le hT K hw hw1
    refine ⟨C, fun a t ε ha h hint y => ?_⟩
    refine enorm_le_coe.2 (hC a t ε ha (fun s hs b hb y => ?_) hint y)
    exact enorm_le_coe.1 (h 0 le_rfl s hs b (fun y => enorm_le_coe.2 (hb y)) y)
  | succ m ih =>
    obtain ⟨C₀, hC₀⟩ := ih hF (half_pos hw) (by linarith)
    obtain ⟨C₁, hC₁⟩ := ih hF.forms (w := w / 2 / 2) (by positivity) (by linarith)
    obtain ⟨G, hG⟩ := hF.exists_integral_gradient_le hT (half_pos hw)
    choose P hP using
      hF.forms.exists_orderSize_symbolCurvature_le hF.values F.isParallelSymbol_valueSymbol
    set Q : ℝ≥0 := ∑ i ∈ Finset.range (m + 1), P i
    set B : ℝ≥0 := C₀ + (K * C₀ + 1)
    set D : ℝ≥0 := G * B + (K * C₀ + 1 + Q * C₀)
    refine ⟨C₀ + C₁ * D, fun a t ε ha h hint y => ?_⟩
    have hg := MetricBundle.isSmooth_gradient ha
    have hmono {s r r' : ℝ} (h' : |s - t| + r' ≤ r) (b : ℝ × N → PiLp 2 fun _ : Fin 4 => V)
        (hb : F.forms.IsSmooth b) : ∫ p in Ioo (s - r') (s + r') ×ˢ univ, ‖b p‖ ^ 2
          ∂T'.volume ≤ ∫ p in Ioo (t - r) (t + r) ×ˢ univ, ‖b p‖ ^ 2 ∂T'.volume := by
      have := abs_le.1 (le_refl |s - t|)
      refine setIntegral_mono_set ?_ (ae_of_all _ fun p => sq_nonneg _)
        (.of_forall (prod_mono_left (Ioo_subset_Ioo (by linarith) (by linarith))))
      exact ((hb.continuous_norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono_left Ioo_subset_Icc_self)
    -- the form itself on a smaller strip
    have h0 (s : ℝ) (hs : |s - t| < w / 2) (y : N) : F.forms.orderSize m a (s, y) ≤ C₀ * ε := by
      refine hC₀ a s ε ha (fun i hi s' hs' => h i (hi.trans m.le_succ) s' ?_)
        ((hmono (by linarith) a ha).trans hint) y
      linarith [abs_sub_le s' s t]
    have h0' (i : ℕ) (hi : i ≤ m) (s : ℝ) (hs : |s - t| < w / 2) (y : N) :
        F.forms.orderSize i a (s, y) ≤ C₀ * ε :=
      (MetricBundle.orderSize_le_orderSize hi).trans (h0 s hs y)
    obtain ⟨a', ha₁⟩ : ∃ a', a' = fun p => swapForm (F.forms.gradient a p) := ⟨_, rfl⟩
    have ha' : F.forms.forms.IsSmooth a' := ha₁ ▸ F.isParallel_swapForm.isSmooth hg
    have hsw (i : ℕ) (p : ℝ × N) : F.forms.forms.orderSize i (F.forms.gradient a) p ≤
        F.forms.forms.orderSize i a' p := by
      have h1 := F.isParallel_swapForm.orderSize_le (fun v => (norm_swapForm v).le) i ha' p
      rw [ha₁] at h1 ⊢
      exact h1
    have h1 := hC₁ a' t (D * ε) ha' (fun i hi s hs b hb y => ?_) ?_ y
    · rw [MetricBundle.orderSize_succ]
      refine (add_le_add ((F.forms.enorm_le_orderSize m a _).trans (h0 t (by simpa) y))
        ((hsw m _).trans h1)).trans_eq ?_
      push_cast
      ring
    · have hs' : |s - t| < w / 2 := hs.trans (half_lt_self (half_pos hw))
      have h3 : F.values.orderSize (i + 1)
          (fun p => symbolMap (valueSymbol V) (F.forms.gradient a p)) (s, y) ≤
            K * ↑(C₀ * ε + b) + ε := by
        refine h (i + 1) (by omega) s (by linarith) (C₀ * ε + b) (fun y => ?_) y
        rw [MetricBundle.orderSize_succ]
        exact add_le_add ((F.forms.enorm_le_orderSize i a _).trans (h0' i hi s hs' y))
          ((hsw i _).trans (hb y))
      have h4 := (hP i a ha (s, y)).trans (mul_le_mul_right (h0' i hi s hs' y) _)
      have h5 : P i ≤ Q := Finset.single_le_sum (f := P) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
      have h6 := (MetricBundle.orderSize_symbolMap_swapForm_le ha i (s, y)).trans (add_le_add h3 h4)
      rw [← ha₁] at h6
      refine h6.trans ?_
      have h7 : K * (C₀ * ε + b) + ε + P i * (C₀ * ε) ≤ K * b + D * ε := by
        calc K * (C₀ * ε + b) + ε + P i * (C₀ * ε) = K * b + (K * C₀ + 1 + P i * C₀) * ε := by ring
          _ ≤ K * b + (K * C₀ + 1 + Q * C₀) * ε := by gcongr
          _ ≤ K * b + D * ε := by
            gcongr
            exact le_add_self
      exact_mod_cast h7
    · have h2 := hG a t (B * ε) ha fun p hp => ⟨?_, ?_⟩
      · simp only [ha₁, norm_swapForm]
        refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        have h3 : G * (B * ε) ≤ D * ε := by
          rw [← mul_assoc]
          gcongr
          exact le_self_add
        exact_mod_cast h3
      · have h3 := (F.forms.enorm_le_orderSize m a p).trans (h0 p.1 hp p.2)
        have h4 : C₀ * ε ≤ B * ε := by
          gcongr
          exact le_self_add
        exact enorm_le_coe.1 (h3.trans (mod_cast h4))
      · have h3 := h 0 (Nat.zero_le _) p.1 (by linarith) (C₀ * ε) (h0' 0 (Nat.zero_le _) p.1 hp) p.2
        have h4 : K * (C₀ * ε) + ε ≤ B * ε := by
          calc K * (C₀ * ε) + ε = (K * C₀ + 1) * ε := by ring
            _ ≤ B * ε := by
              gcongr
              exact le_add_self
        exact enorm_le_coe.1 (h3.trans (mod_cast h4))

/-- **All derivatives on strips.** -/
theorem MetricBundle.exists_orderSize_le_strip (F : MetricBundle T V) (m : ℕ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V) (t : ℝ) (ε : ℝ≥0),
      F.cylinder.forms.IsSmooth a →
      (∀ i ≤ m, ∀ s, |s - t| < 1 → ∀ b : ℝ≥0,
        (∀ y, F.cylinder.forms.orderSize i a (s, y) ≤ b) → ∀ y,
          F.cylinder.values.orderSize i
            (fun p => ∑ j, valueSymbol V j (F.cylinder.forms.deriv j a p)) (s, y) ≤ K * b + ε) →
      ∫ p in Ioo (t - 1) (t + 1) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume ≤ ε ^ 2 →
        ∀ y, F.cylinder.forms.orderSize m a (t, y) ≤ C * ε := by
  have h := IsInvariant.exists_orderSize_le (F := F.cylinder) F.isIdentification_translate rfl m K
    one_pos le_rfl
  simp only [symbolMap_apply] at h
  exact h

end Strip

end FurtherProofs.InstantonKnot
