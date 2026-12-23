/-
Slices of harmonic one-forms on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath

/-!
# Slices of harmonic one-forms

A one-form on the cylinder over a three-manifold is a path of pairs of a function and a one-form on
the slice.  In these terms the operator `(d*, d⁺)` is the derivative along the line plus the operator
`(f, a) ↦ (div a, curl a - grad f)` of the slices, which is symmetric.  So the product of a solution
with a pair in the kernel of the latter is constant in time, and it vanishes if the solution is
square integrable on a half line.

## Main definitions

* `FurtherProofs.InstantonKnot.slicePath`: one-forms on a cylinder as paths.
* `FurtherProofs.InstantonKnot.MetricFrame.End.sliceForm`: the restriction to a slice of an end.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_slicePath`: the operator in terms of paths.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isSmooth_cylinder`: sections over an end as
  sections over the cylinder.
* `FurtherProofs.InstantonKnot.IsEndSystem.integral_inner_slice_eq_zero`: slices of square
  integrable solutions are orthogonal to the kernel.
* `FurtherProofs.InstantonKnot.IsEndSystem.integral_inner_zero_eq_zero`,
  `FurtherProofs.InstantonKnot.IsEndSystem.integral_inner_sliceForm_eq_zero`: parallel sections,
  and forms which are closed and coclosed.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The symbol of the extended Hessian is that of the operator `(d*, d⁺)` on the slices. -/
theorem consForm_hessianMap (i : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    consForm 3 V (hessianMap i p) = valueSymbol V i.succ (consForm 3 V p) := by
  refine PiLp.ext fun j => ?_
  rw [valueSymbol_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, consForm_zero, consForm_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [consForm_zero, hessianMap_fst]
    fin_cases i <;> simp [symbolMatrix]
  · rw [consForm_succ, hessianMap_snd]
    fin_cases i <;> fin_cases j <;> simp [symbolMatrix]

private theorem gradient_zero {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} (F : MetricBundle T V) (y : N) :
    F.gradient 0 y = 0 :=
  gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Cylinder

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless]
  {T : MetricFrame I N 3} {F : MetricBundle T V} {a : ℝ × N → PiLp 2 fun _ : Fin 4 => V} {s t : ℝ}

/-- A one-form on the cylinder as a path of pairs of a function and a one-form on the slice. -/
def slicePath (ha : F.cylinder.forms.IsSmooth a) : ℝ → SmoothSection (F.prod F.forms) :=
  (F.isParallel_consForm.symm.isSmooth ha).path

variable [CompactSpace N] [T2Space N]

/-- A parallel section and a form which is closed and coclosed are a pair in the kernel of the
operator of the slice. -/
theorem operator_hessianSymbol_eq_zero {f : N → V} {b : N → PiLp 2 fun _ : Fin 3 => V}
    (hf : F.IsSmooth f) (hb : F.forms.IsSmooth b) (h0 : F.gradient f = 0) (h1 : F.curl b = 0)
    (h2 : F.divergence b = 0) : (isParallelSymbol_hessianSymbol F).operator
      (.mk _ (fun y => WithLp.toLp 2 (f y, b y)) (isSmooth_prod.2 ⟨hf, hb⟩)) = 0 :=
  DFunLike.ext _ _ fun y => by
    have h := (isSmooth_prod (f := fun y => WithLp.toLp 2 (f y, b y)).2 ⟨hf, hb⟩).isDiffAt y
    refine (IsParallelSymbol.operator_apply _ _ y).trans (WithLp.ofLp_injective 2 (Prod.ext
      ((sum_hessianMap_fst h).trans (congrFun h2 y)) (PiLp.ext fun j =>
        (sum_hessianMap_snd h j).trans ?_)))
    show F.curl b y j - F.gradient f y j = 0
    rw [h0, h1]
    exact sub_self _

variable (ha : F.cylinder.forms.IsSmooth a)

/-- **The operator `(d*, d⁺)` on a cylinder** in terms of paths. -/
theorem hasDerivAt_slicePath (h : ∀ y, F.cylinder.forms.deriv 0 a (t, y) =
      s • ∑ i : Fin 3, valueSymbol V i.succ (F.cylinder.forms.deriv i.succ a (t, y))) :
    HasDerivAt (slicePath ha)
      (s • (isParallelSymbol_hessianSymbol F).operator (slicePath ha t)) t := by
  have hu := F.isParallel_consForm.symm.isSmooth ha
  have hd (i : Fin 4) (p : ℝ × N) := F.isParallel_consForm.symm.deriv (ha.isDiffAt p) i
  refine (hu.hasDerivAt_path t).congr_deriv (DFunLike.ext _ _ fun y => (consForm 3 V).injective ?_)
  have h1 : consForm 3 V ((isParallelSymbol_hessianSymbol F).operator (slicePath ha t) y) =
      ∑ i : Fin 3, valueSymbol V i.succ (F.cylinder.forms.deriv i.succ a (t, y)) := by
    rw [IsParallelSymbol.operator_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => (consForm_hessianMap i _).trans (congrArg _ ?_)
    exact (congrArg _ ((cylinder_deriv_succ (hu.isDiffAt (t, y)) i).symm.trans
      (hd i.succ (t, y)))).trans ((consForm 3 V).apply_symm_apply _)
  rw [SmoothSection.coe_smul, Pi.smul_apply, map_smul, h1, ← h y]
  exact (congrArg _ (hd 0 (t, y))).trans ((consForm 3 V).apply_symm_apply _)

variable [MeasurableSpace N] [BorelSpace N]

theorem inner_slicePath (z : SmoothSection (F.prod F.forms)) :
    ⟪slicePath ha t, z⟫ = ∫ y, ⟪a (t, y), consForm 3 V (z y)⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ⟪(consForm 3 V).symm (a (t, y)), z y⟫ = _
  rw [← (consForm 3 V).inner_map_map, LinearIsometryEquiv.apply_symm_apply]

theorem norm_sq_slicePath : ‖slicePath ha t‖ ^ 2 = ∫ y, ‖a (t, y)‖ ^ 2 ∂T.volume := by
  rw [← real_inner_self_eq_norm_sq, inner_slicePath]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact (congrArg (fun p => ⟪a (t, y), p⟫) ((consForm 3 V).apply_symm_apply _)).trans
    (real_inner_self_eq_norm_sq _)

end Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ}

namespace IsEndSystem

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] in
/-- **Sections over an end**, from some time on, are sections over the whole cylinder. -/
theorem exists_isSmooth_cylinder {n : ℕ} {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) {k : κ} {F : MetricBundle (Φ k).frame.cylinder V} {G : MetricBundle T V}
    (hG : F.IsIdentification G (Φ k).map) {a : M → V} (ha : G.IsSmooth a) {c : ℝ} (hc : 0 < c) :
    ∃ v, F.IsSmooth v ∧ ∀ p, c < (Φ k).sign * p.1 →
      v p = a ((Φ k).map p) ∧ ∀ i, F.deriv i v p = G.deriv i a ((Φ k).map p) := by
  set u : M → V := fun x => Real.smoothTransition (2 * τ x / c - 1) • a x
  have hu : G.IsSmooth u := ha.smul <| Real.smoothTransition.contDiff.contMDiff.comp
    (((contMDiff_const.mul h.contMDiff).div_const c).sub contMDiff_const)
  have hu0 : ∀ p ∈ (Φ k).map.source, (Φ k).sign * p.1 ≤ c / 2 → u ((Φ k).map p) = 0 :=
    fun p hp hpc => by
      have h1 : 2 * ((Φ k).sign * p.1) / c - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hc]
        linarith
      simp only [u, h.apply_map k p hp, Real.smoothTransition.zero_of_nonpos h1, zero_smul]
  have hva (p : ℝ × (Φ k).Slice) (hp : c < (Φ k).sign * p.1) :
      (Φ k).pull u p = a ((Φ k).map p) := by
    have hp' := ((Φ k).mem_source_map p).2 (hc.trans hp)
    have h1 : 1 ≤ 2 * ((Φ k).sign * p.1) / c - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hc]
      linarith
    simp only [MetricFrame.End.pull_apply u hp', u, h.apply_map k p hp',
      Real.smoothTransition.one_of_one_le h1, one_smul]
  refine ⟨(Φ k).pull u, isSmooth_iff.2 fun p => ?_, fun p hp => ⟨hva p hp, fun i => ?_⟩⟩
  · rcases lt_or_ge ((Φ k).sign * p.1) (c / 2) with hp | hp
    · exact (isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq
        (MetricFrame.End.pull_eventuallyEq_zero hu0 hp)
    · have hp' := ((Φ k).mem_source_map p).2 ((half_pos hc).trans_le hp)
      exact IsSmoothAt.congr_of_eventuallyEq ((hG.contMDiffAt_read_comp_iff hp'
        (T.mem_source_index _) ((Φ k).frame.cylinder.mem_source_index p)).2 (hu.isSmoothAt _))
          (MetricFrame.End.pull_eventuallyEq u hp')
  · rw [← hG.deriv_comp (((Φ k).mem_source_map p).2 (hc.trans hp)) (ha.isDiffAt _)]
    refine deriv_congr_of_eventuallyEq ?_ i
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp]
      with q hq using hva q hq

end IsEndSystem

/-- The restriction of a one-form to a slice of an end. -/
def MetricFrame.End.sliceForm {n : ℕ} {T : MetricFrame I M (n + 1)} (e : T.End J)
    (a : M → PiLp 2 fun _ : Fin (n + 1) => V) (t : ℝ) (y : e.Slice) : PiLp 2 fun _ : Fin n => V :=
  WithLp.toLp 2 fun i => a (e.map (t, y)) i.succ

namespace IsEndSystem

variable [J.Boundaryless]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The restriction to a slice** of a smooth one-form, with its derivatives. -/
theorem isSmooth_sliceForm {n : ℕ} {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) {k : κ} {F : MetricBundle (Φ k).frame V}
    {G : MetricBundle T (PiLp 2 fun _ : Fin (n + 1) => V)}
    (hG : F.cylinder.forms.IsIdentification G (Φ k).map)
    {a : M → PiLp 2 fun _ : Fin (n + 1) => V} (ha : G.IsSmooth a) {t : ℝ}
    (ht : 0 < (Φ k).sign * t) : F.forms.IsSmooth ((Φ k).sliceForm a t) ∧ ∀ i j y,
      F.forms.deriv i ((Φ k).sliceForm a t) y j = G.deriv i.succ a ((Φ k).map (t, y)) j.succ := by
  obtain ⟨v, hv, hva⟩ := h.exists_isSmooth_cylinder hG ha (half_pos ht)
  have h1 (y : (Φ k).Slice) := hva (t, y) (half_lt_self ht)
  have h2 : (Φ k).sliceForm a t = fun y => WithLp.toLp 2 fun i => v (t, y) i.succ := by
    funext y
    rw [(h1 y).1]
    rfl
  rw [h2]
  refine ⟨(isSmooth_forms_cylinder_iff.1 hv).2.slice t, fun i j y => ?_⟩
  rw [← (h1 y).2, deriv_forms_cylinder_right (hv.isDiffAt _), cylinder_deriv_succ]
  exact (isDiffAt_forms_cylinder (hv.isDiffAt (t, y))).2

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {k : κ}
  {F : MetricBundle (Φ k).frame V} {G : MetricBundle T (PiLp 2 fun _ : Fin 4 => V)}
  (hG : F.cylinder.forms.IsIdentification G (Φ k).map) {a : M → PiLp 2 fun _ : Fin 4 => V}
  (ha : G.IsSmooth a) {s : ℝ}
  (hs : ∀ x, G.deriv 0 a x = s • ∑ i : Fin 3, valueSymbol V i.succ (G.deriv i.succ a x))
  (hL : MemLp ((Φ k).map.target.indicator a) 2 T.volume) {t : ℝ} (ht : 0 < (Φ k).sign * t)
include h hG ha hs hL ht

/-- **Slices of harmonic one-forms.**  Let a one-form, or a pair of a function and a self-dual form,
be square integrable on an end and solve the equation `(d*, d⁺) a = 0` or the adjoint one.  Then its
slices are orthogonal to the kernel of the operator of the slice. -/
theorem integral_inner_slice_eq_zero {z : SmoothSection (F.prod F.forms)}
    (hz : (isParallelSymbol_hessianSymbol F).operator z = 0) :
    ∫ y, ⟪a ((Φ k).map (t, y)), consForm 3 V (z y)⟫ ∂(Φ k).frame.volume = 0 := by
  obtain ⟨c, hc, hct⟩ : ∃ c > 0, c < (Φ k).sign * t := ⟨_, half_pos ht, half_lt_self ht⟩
  obtain ⟨v, hv, hva⟩ := h.exists_isSmooth_cylinder hG ha hc
  set S : Set ℝ := {r | c < (Φ k).sign * r}
  have h1 (r : ℝ) (hr : r ∈ S) : HasDerivAt (fun r => ⟪slicePath hv r, z⟫) 0 r := by
    have h1 := (hasDerivAt_slicePath hv (s := s) (t := r) fun y => by
      simp only [(hva (r, y) hr).2, hs]).inner ℝ (hasDerivAt_const r z)
    rwa [inner_zero_right, zero_add, real_inner_smul_left,
      IsParallelSymbol.isSymmetric_operator _ (fun i p q => inner_hessianMap i p q), hz,
      inner_zero_right, mul_zero] at h1
  have h2 (r : ℝ) (hr : r ∈ S) : ⟪slicePath hv r, z⟫ = ⟪slicePath hv t, z⟫ :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).is_const_of_deriv_eq_zero
      ((convex_Ioi c).linear_preimage (LinearMap.mulLeft ℝ (Φ k).sign)).isPreconnected
        (fun r hr => (h1 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (h1 r hr).deriv) hr hct
  have h3 : ⟪slicePath hv t, z⟫ =
      ∫ y, ⟪a ((Φ k).map (t, y)), consForm 3 V (z y)⟫ ∂(Φ k).frame.volume := by
    simp only [inner_slicePath, (hva (t, _) hct).1]
  rw [← h3]
  by_contra h0
  have hz0 : z ≠ 0 := fun h4 => h0 (by rw [h4, inner_zero_right])
  set q : ℝ → ℝ := fun r => ∫ y, ‖(Φ k).pull ((Φ k).map.target.indicator a) (r, y)‖ ^ 2
    ∂(Φ k).frame.volume
  have hq : Integrable q := by
    have h4 := (Φ k).isIdentification.memLp_indicator_comp hL
    rw [MetricFrame.volume_cylinder] at h4
    exact ((memLp_two_iff_integrable_sq_norm h4.1).1 h4).integral_prod_left
  have h4 : S ⊆ {r | ⟪slicePath hv t, z⟫ ^ 2 / ‖z‖ ^ 2 ≤ ‖q r‖} := fun r hr => by
    have h5 : q r = ‖slicePath hv r‖ ^ 2 := by
      rw [norm_sq_slicePath]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hp := ((Φ k).mem_source_map (r, y)).2 (hc.trans hr)
      simp only [(hva (r, y) hr).1, MetricFrame.End.pull_apply _ hp,
        indicator_of_mem ((Φ k).map.map_source hp)]
    show _ / _ ≤ ‖q r‖
    rw [h5, Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity), ← h2 r hr, ← mul_pow,
      ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h5 : volume S = ⊤ := by
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h5 | h5
    · simp only [S, h5, one_mul]
      exact Real.volume_Ioi
    · simp only [S, h5, neg_one_mul, lt_neg]
      exact Real.volume_Iio
  exact ((measure_mono h4).trans_lt (hq.measure_norm_ge_lt_top (by positivity))).ne h5

/-- The first component is orthogonal to the parallel sections. -/
theorem integral_inner_zero_eq_zero {f : (Φ k).Slice → V} (hf : F.IsSmooth f)
    (hf0 : F.gradient f = 0) : ∫ y, ⟪a ((Φ k).map (t, y)) 0, f y⟫ ∂(Φ k).frame.volume = 0 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    (h.integral_inner_slice_eq_zero hG ha hs hL ht
      (operator_hessianSymbol_eq_zero hf isSmooth_zero hf0
        (funext fun y => (F.curl_eq 0 y).trans (by rw [gradient_zero, map_zero]; rfl))
        (funext fun y => (congrArg traceForm (gradient_zero F.forms y)).trans (map_zero _))))
  show _ = ⟪a _, consForm 3 V (WithLp.toLp 2 (f y, 0))⟫
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

/-- The other components are orthogonal to the forms which are closed and coclosed. -/
theorem integral_inner_sliceForm_eq_zero {b : (Φ k).Slice → PiLp 2 fun _ : Fin 3 => V}
    (hb : F.forms.IsSmooth b) (hb1 : F.curl b = 0) (hb2 : F.divergence b = 0) :
    ∫ y, ⟪(Φ k).sliceForm a t y, b y⟫ ∂(Φ k).frame.volume = 0 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    (h.integral_inner_slice_eq_zero hG ha hs hL ht
      (operator_hessianSymbol_eq_zero isSmooth_zero hb (funext (gradient_zero F)) hb1 hb2))
  show _ = ⟪a _, consForm 3 V (WithLp.toLp 2 (0, b y))⟫
  simp [PiLp.inner_apply, Fin.sum_univ_succ, MetricFrame.End.sliceForm]

end IsEndSystem

end FurtherProofs.InstantonKnot
