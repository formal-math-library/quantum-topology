import Canon.Lemmas.Manifold.Morse

/-!
# Changing the value of a Morse function

For a real function `h` on a manifold and a function `g` of one real variable with positive
derivative the composite `g ∘ h` has the critical points of `h`, non-degenerate at the same
points and of the same indices.

## Main results

* `FurtherProofs.DInvariant.Manifold.chartHessianB_postcomp`: at a critical point the Hessian is
  multiplied by `g' (h x)`;
* `FurtherProofs.DInvariant.Manifold.isCriticalPoint_postcomp_iff`,
  `FurtherProofs.DInvariant.Manifold.isNondegenerateCriticalPointB_postcomp_iff`;
* `FurtherProofs.DInvariant.Manifold.morseIndexB_postcomp`: the index. -/

open scoped Manifold

open Filter Topology Set

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {h : M → ℝ} {g : ℝ → ℝ} {x : M}

/-- The differential of the composite is a multiple of that of the function. -/
theorem mfderiv_postcomp (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hg : DifferentiableAt ℝ g (h x)) :
    (mfderiv I 𝓘(ℝ, ℝ) (g ∘ h) x : E →L[ℝ] ℝ) =
      deriv g (h x) • (mfderiv I 𝓘(ℝ, ℝ) h x : E →L[ℝ] ℝ) := by
  rw [mfderiv_comp x hg.mdifferentiableAt hh, mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  exact (fderiv_eq_smul_deriv (f := g) (mfderiv I 𝓘(ℝ, ℝ) h x v : ℝ)).trans (mul_comm _ _)

/-- A change of the value with non-zero derivative keeps the critical points. -/
theorem isCriticalPoint_postcomp_iff (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hg : DifferentiableAt ℝ g (h x)) (h' : deriv g (h x) ≠ 0) :
    IsCriticalPoint I (g ∘ h) x ↔ IsCriticalPoint I h x := by
  have e := mfderiv_postcomp hh hg
  refine ⟨fun hc => ⟨hh, ?_⟩, fun hc => ⟨hg.mdifferentiableAt.comp x hh, ?_⟩⟩
  · exact (smul_eq_zero.1 (e.symm.trans hc.2)).resolve_left h'
  · exact e.trans (smul_eq_zero_of_right _ hc.2)

/-- **Chain rule at a critical point.**  The Hessian of the composite at a critical point of the
function is multiplied by the derivative at the value. -/
theorem chartHessianB_postcomp (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x))
    (hc : IsCriticalPoint I h x) :
    chartHessianB I (g ∘ h) x = deriv g (h x) • chartHessianB I h x := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  obtain ⟨φ, hφdef⟩ : ∃ φ : E → ℝ, φ = h ∘ (extChartAt I x).symm := ⟨_, rfl⟩
  have hφx : φ (extChartAt I x x) = h x := by rw [hφdef, Function.comp_apply, hinv]
  have hφ : ContDiffWithinAt ℝ 2 φ (range I) (extChartAt I x x) := by
    have h1 := (contMDiffAt_iff.1 hh).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1
    rw [hφdef]
    exact h1
  have hφ0 : fderivWithin ℝ φ (range I) (extChartAt I x x) = 0 := by
    have := hc.2
    rw [(hh.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt_real] at this
    rw [hφdef]
    exact this
  obtain ⟨o, ho, hxo, hφo⟩ := hφ.contDiffOn' (m := 2) le_rfl (by simp)
  rw [insert_eq_of_mem hp] at hφo
  have hdiff : ∀ y ∈ range I ∩ o, DifferentiableWithinAt ℝ φ (range I) y := fun y hy =>
    ((hφo y hy).differentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ho.mem_nhds hy.2))
  have hg1' : ∀ᶠ y in 𝓝[range I] (extChartAt I x x), DifferentiableAt ℝ g (φ y) := by
    have ht : Tendsto φ (𝓝[range I] (extChartAt I x x)) (𝓝 (h x)) := by
      have := hφ.continuousWithinAt.tendsto
      rwa [hφx] at this
    exact ht.eventually
      ((hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num))
  have heq : fderivWithin ℝ (g ∘ φ) (range I) =ᶠ[𝓝[range I] (extChartAt I x x)]
      fun y => deriv g (φ y) • fderivWithin ℝ φ (range I) y := by
    filter_upwards [hg1', inter_mem_nhdsWithin _ (ho.mem_nhds hxo)] with y hy hy'
    exact (hy.hasDerivAt.comp_hasFDerivWithinAt y (hdiff y hy').hasFDerivWithinAt).fderivWithin
      (I.uniqueDiffOn y hy'.1)
  have hd : DifferentiableAt ℝ (deriv g) (φ (extChartAt I x x)) := by
    rw [hφx]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const 1)
  have hc' : DifferentiableWithinAt ℝ (fun y => deriv g (φ y)) (range I) (extChartAt I x x) :=
    hd.comp_differentiableWithinAt _ (hφ.differentiableWithinAt (by norm_num))
  have hL : DifferentiableWithinAt ℝ (fderivWithin ℝ φ (range I)) (range I) (extChartAt I x x) :=
    (hφ.fderivWithin_right I.uniqueDiffOn (m := 1) (by norm_num) hp).differentiableWithinAt
      (by norm_num)
  have hcomp : (g ∘ h) ∘ (extChartAt I x).symm = g ∘ φ := by rw [hφdef]; rfl
  rw [chartHessianB, hcomp, heq.fderivWithin_eq (heq.self_of_nhdsWithin hp),
    fderivWithin_fun_smul (I.uniqueDiffOn _ hp) hc' hL, hφ0, hφx, chartHessianB, ← hφdef]
  ext u v
  simp

/-- A change of the value with positive derivative keeps non-degeneracy. -/
theorem isNondegenerateCriticalPointB_postcomp_iff [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x)) (h' : deriv g (h x) ≠ 0) :
    IsNondegenerateCriticalPointB I (g ∘ h) x ↔ IsNondegenerateCriticalPointB I h x := by
  have hiff := isCriticalPoint_postcomp_iff (hh.mdifferentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)) h'
  refine and_congr_right fun _ => ⟨fun ⟨hc, hn⟩ => ⟨hiff.1 hc, fun u hu => ?_⟩,
    fun ⟨hc, hn⟩ => ⟨hiff.2 hc, fun u hu => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hn u hu
    rw [chartHessianB_postcomp hh hg (hiff.1 hc)] at hv
    exact ⟨v, fun e => hv (by simp [e])⟩
  · obtain ⟨v, hv⟩ := hn u hu
    exact ⟨v, by rw [chartHessianB_postcomp hh hg hc]; simp [h', hv]⟩

/-- A change of the value with positive derivative keeps the index of a critical point. -/
theorem morseIndexB_postcomp (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x))
    (h' : 0 < deriv g (h x)) (hc : IsCriticalPoint I h x) :
    morseIndexB I (g ∘ h) x = morseIndexB I h x := by
  have e : ∀ v, chartHessianB I (g ∘ h) x v v < 0 ↔ chartHessianB I h x v v < 0 := fun v => by
    rw [chartHessianB_postcomp hh hg hc]
    simp [mul_neg_iff, h', h'.not_gt]
  simp only [morseIndexB, e]

end FurtherProofs.DInvariant.Manifold
