/-
The form of degree one of a map to the circle on a four-manifold with ends, cut off on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TripleForm

/-!
# Maps to the circle on manifolds with ends

A map `θ` to the circle on a four-manifold with ends does not depend on the time far out.  Its
one-form is closed.  Cut off on the ends, it is an antisymmetric field with three indices, the
divergence of which lives on the ends, where it is the field of the map on the slices.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isTrivector`: the field and the
  integrals against its divergence.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Circle

/-- The component of the second number in the direction of the circle at the first. -/
private def anglePairing : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => (2 * Real.pi)⁻¹ * (starRingEnd ℂ p * q).im)
    (fun p p' q => by simp; ring) (fun c p q => by simp; ring)
    (fun p q q' => by simp; ring) fun c p q => by simp; ring

private theorem anglePairing_apply (p q : ℂ) :
    anglePairing p q = (2 * Real.pi)⁻¹ * (starRingEnd ℂ p * q).im := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {θ : M → ℂ}

omit [FiniteDimensional ℝ E] in
private theorem isParallelPairing_anglePairing : IsParallelPairing (MetricBundle.trivial T ℂ)
    (MetricBundle.trivial T ℂ) (MetricBundle.trivial T ℝ) anglePairing where
  turn _ _ _ := rfl
  form _ _ _ _ := by simp

/-- The components of the form of a map to the circle. -/
private def angleForm (T : MetricFrame I M n) (θ : M → ℂ) (x : M) : PiLp 2 fun _ : Fin n => ℝ :=
  mapForm n (anglePairing (θ x)) ((MetricBundle.trivial T ℂ).gradient θ x)

private theorem isSmooth_angleForm (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) :
    (MetricBundle.trivial T ℝ).forms.IsSmooth (angleForm T θ) :=
  isParallelPairing_anglePairing.forms.isSmooth (MetricBundle.isSmooth_trivial.2 hθ)
    (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hθ))

private theorem extDeriv_angleForm [BoundarylessManifold I M] (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ x, ‖θ x‖ = 1) (i j : Fin n) (x : M) :
    (MetricBundle.trivial T ℝ).extDeriv (angleForm T θ) i j x = 0 := by
  have hs := MetricBundle.isSmooth_trivial (T := T).2 hθ
  have h2 := isParallelPairing_anglePairing.extDeriv (i := i) (j := j) (hs.isDiffAt x)
    ((MetricBundle.isSmooth_gradient hs).isDiffAt x)
  have h3 (i : Fin n) : ⟪θ x, (MetricBundle.trivial T ℂ).deriv i θ x⟫ = 0 := by
    have h4 := (MetricBundle.trivial T ℂ).isParallelPairing_inner.deriv (hs.isDiffAt x)
      (hs.isDiffAt x) i
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, h1, MetricBundle.deriv_trivial,
      frameDeriv_fun_const] at h4
    rw [real_inner_comm, ← two_mul] at h4
    rw [MetricBundle.deriv_trivial]
    linarith
  have h4 (p q : ℂ) (hp : ⟪θ x, p⟫ = 0) (hq : ⟪θ x, q⟫ = 0) : anglePairing p q = 0 := by
    have h5 : (θ x).re ^ 2 + (θ x).im ^ 2 = 1 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, h1, one_pow]
    rw [Complex.inner] at hp hq
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hp hq
    rw [anglePairing_apply, mul_eq_zero]
    right
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination -(p.re * q.im - p.im * q.re) * h5 + (θ x).re * (q.im * hp - p.im * hq) +
      (θ x).im * (p.re * hq - q.re * hp)
  refine h2.trans ?_
  rw [MetricBundle.extDeriv_gradient_trivial (hθ x), map_zero, add_zero]
  exact (congrArg₂ (· - ·) (h4 _ _ (h3 i) (h3 j)) (h4 _ _ (h3 j) (h3 i))).trans (sub_zero 0)

omit [FiniteDimensional ℝ E] in
/-- **The components on an end** where the map does not depend on the time. -/
private theorem angleForm_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)}
    (e : T.End J) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {g : e.Slice → ℂ} {p : ℝ × e.Slice}
    (hp : p ∈ e.map.source) (h : θ ∘ e.map =ᶠ[𝓝 p] fun q => g q.2) (i : Fin n) :
    angleForm T θ (e.map p) i.succ = angularForm J g p.2 fun _ => e.frame.frame i p.2 := by
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℂ) (fun q : ℝ × e.Slice => g q.2) p :=
    MDifferentiableAt.congr_of_eventuallyEq ((hθ.mdifferentiableAt (by simp)).comp p
      ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))) h.symm
  have h3 : frameDeriv T.frame i.succ θ (e.map p) = frameDeriv e.frame.frame i g p.2 := by
    rw [← e.isIdentification.frameDeriv_comp hp i.succ (hθ.mdifferentiableAt (by simp)),
      ← frameDeriv_cylinderFrame_succ h2, frameDeriv, h.mfderiv_eq]
    rfl
  have h4 : θ (e.map p) = g p.2 := h.self_of_nhds
  rw [angleForm, mapForm_apply, MetricBundle.gradient_apply, MetricBundle.deriv_trivial, h3, h4]
  rfl

end Circle

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **The form of a map to the circle, cut off on the ends.**  The divergence of the dual field
lives on the ends, at the times where the weight `ρ` is not zero. -/
theorem exists_isTrivector (W : F.Ends N ε) {θ : M → ℂ} {f : ∀ k, (N k).Slice → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ∀ x, ‖θ x‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ k (p : ℝ × (N k).Slice), r < ε k * p.1 → θ ((W.endAt k).map p) = f k p.2)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ' : HasCompactSupport ρ) (hρr : tsupport ρ ⊆ Ioi r)
    (hρ1 : ∫ t, ρ t = 1) :
    ∃ ζ, IsTrivector T ζ ∧ (∀ b, tsupport ρ ⊆ Iio b → tsupport ζ ⊆ {x | W.time x < b}) ∧
      ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
        ∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j * c x i j
          ∂T.volume = ∑ k, ε k * ∫ t, ρ (ε k * t) * ∫ y, ∑ i, ∑ j,
            dualForm ((N k).frame.formComponents (angularForm J (f k)) y) i j *
              c ((W.endAt k).map (t, y)) i.succ j.succ ∂(N k).frame.volume := by
  have hne : (tsupport ρ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at h
    simp [h] at hρ1
  set b₀ := sSup (tsupport ρ)
  have hb₀ : b₀ ∈ tsupport ρ := hρ'.isCompact.sSup_mem hne
  have hle (t : ℝ) (ht : t ∈ tsupport ρ) : t ≤ b₀ := le_csSup hρ'.isCompact.bddAbove ht
  let G : ℝ → ℝ := fun t => (∫ u in r..t, ρ u) - 1
  have hG (t : ℝ) : HasDerivAt G (ρ t) t :=
    (hρ.continuous.integral_hasStrictDerivAt r t).hasDerivAt.sub_const 1
  have hG' : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun t => (hG t).differentiableAt, by rwa [funext fun t => (hG t).deriv]⟩
  have hG0 (t : ℝ) (ht : b₀ ≤ t) : G t = 0 := by
    show (∫ u in r..t, ρ u) - 1 = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset fun u hu =>
      ⟨hρr (subset_tsupport ρ hu), (hle u (subset_tsupport ρ hu)).trans ht⟩, hρ1, sub_self]
  have hW := W.isEndSystem
  let χ : M → ℝ := fun x => G (W.time x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hG'.contMDiff.comp hW.contMDiff
  have hχs : tsupport χ ⊆ {x | W.time x ≤ b₀} := closure_minimal
    (fun x hx => le_of_not_ge fun h => hx (hG0 _ h))
    (isClosed_le hW.contMDiff.continuous continuous_const)
  have hχc : HasCompactSupport χ :=
    (hW.isCompact_le b₀).of_isClosed_subset (isClosed_tsupport χ) hχs
  have hη := isSmooth_angleForm (T := T) hθ
  have hζ := isTrivector_smul_tripleForm hχ hη hχc
  refine ⟨_, hζ, fun b hb => ?_, fun c hc => ?_⟩
  · exact ((closure_mono (Function.support_smul_subset_left _ _)).trans hχs).trans fun x hx =>
      mem_ofPred.2 (lt_of_le_of_lt hx (hb hb₀))
  have h0 := divergence_smul_tripleForm hχ hη (extDeriv_angleForm hθ hθ')
  have h1 (x : M) (l : Fin 4) :
      frameDeriv T.frame l χ x = ρ (W.time x) * frameDeriv T.frame l W.time x := by
    rw [hW.isExhaustion.frameDeriv_comp (fun t => (hG t).differentiableAt) x l, (hG _).deriv]
  set ζ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ :=
    fun x => χ x • tripleForm (angleForm T θ x)
  let g (x : M) : ℝ :=
    ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j * c x i j
  have h2 (x : M) : g x = ρ (W.time x) * ∑ i, ∑ j, (∑ l, frameDeriv T.frame l W.time x *
      tripleForm (angleForm T θ x) l i j) * c x i j := by
    simp only [g, h0, h1, mul_assoc, ← Finset.mul_sum]
  have h3 : Integrable g T.volume := by
    have h4 := (MetricBundle.trivial T ℝ).forms.forms.isParallel_traceForm.isSmooth
      (MetricBundle.isSmooth_gradient hζ.isSmooth)
    have h5 := MetricBundle.hasCompactSupport_gradient
      (F := (MetricBundle.trivial T ℝ).forms.forms.forms) hζ.hasCompactSupport
    have h6 (x : M) : traceForm ((MetricBundle.trivial T ℝ).forms.forms.forms.gradient ζ x) =
      (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x := rfl
    exact (h4.integrable_inner (h5.comp_left (map_zero traceForm)) hc).congr
      (.of_forall fun x => (congrArg (inner ℝ · (c x)) (h6 x)).trans (inner_eq_sum_mul _ _))
  refine (hW.integral_eq_sum h3 fun x hx => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
  · rw [h2, image_eq_zero_of_notMem_tsupport fun h => (hx.trans hr).not_gt (hρr h), zero_mul]
  set e := ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd
  have h4 : Integrable (e.pull g) ((volume : Measure ℝ).prod e.frame.volume) := by
    rw [← MetricFrame.volume_cylinder, ← memLp_one_iff_integrable]
    exact e.isIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 h3)
  rw [integral_prod _ h4, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : ρ (ε k * t) = 0
  · have h5 (y : e.Slice) : e.pull g (t, y) = 0 := by
      by_cases hp : (t, y) ∈ e.map.source
      · rw [MetricFrame.End.pull_apply _ hp, h2, hW.apply_map k _ hp]
        exact mul_eq_zero_of_left ht _
      · exact indicator_of_notMem hp _
    simp only [h5, ht, integral_zero, zero_mul, mul_zero]
  have hr' : r < ε k * t := hρr (subset_tsupport ρ ht)
  beta_reduce
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hp : (t, y) ∈ e.map.source := ((W.endAt k).mem_source_map _).2 (hr.trans_lt hr')
  have h5 : (MetricBundle.trivial T ℝ).gradient W.time (e.map (t, y)) =
      EuclideanSpace.single 0 (ε k) :=
    e.gradient_map (f := fun s => ε k * s) (fun q hq => hW.apply_map k q hq) hp
      (hW.contMDiff.mdifferentiableAt (by simp)) (by simpa using (hasDerivAt_id t).const_mul (ε k))
  have h6 (l : Fin 4) : frameDeriv T.frame l W.time (e.map (t, y)) =
      EuclideanSpace.single (0 : Fin 4) (ε k) l :=
    (MetricBundle.deriv_trivial l _ _).symm.trans (congrArg (· l) h5)
  have h7 (i j : Fin 4) : ∑ l, frameDeriv T.frame l W.time (e.map (t, y)) *
      tripleForm (angleForm T θ (e.map (t, y))) l i j =
        ε k * tripleForm (angleForm T θ (e.map (t, y))) 0 i j := by
    simp [h6]
  have h8 : tailForm 3 ℝ (angleForm T θ (e.map (t, y))) =
      (N k).frame.formComponents (angularForm J (f k)) y := by
    ext i
    refine angleForm_map e hθ hp ?_ i
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      (show (t, y) ∈ {q : ℝ × (N k).Slice | r < ε k * q.1} from hr')] with q hq using hf k q hq
  beta_reduce
  rw [MetricFrame.End.pull_apply _ hp, h2, hW.apply_map k _ hp]
  simp only [h7, mul_assoc, ← Finset.mul_sum, sum_tripleForm_zero_mul, h8]
  exact mul_left_comm _ _ _

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
