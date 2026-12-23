/-
Lipschitz one-forms on three-manifolds with `α ∧ dα > 0` almost everywhere.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Lipschitz one-forms with a positive contact volume

A one-form `α` that is Lipschitz in the charts has a derivative almost everywhere, by Rademacher's
theorem.  It is a contact form in the weak sense when `α ∧ dα` is bounded from below by a positive
constant near every point.  Both properties are invariant under diffeomorphisms.

## Main definitions

* `FurtherProofs.TautFoliation.IsLipschitzAt α x`: the form `α` is Lipschitz near `x`.
* `FurtherProofs.TautFoliation.HasPositiveVolumeAt o α x`: near `x` the form `α ∧ dα` is bounded
  from below almost everywhere.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame)
open Manifold (formInChartB pullback)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

section Model

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- The composition of two maps that are Lipschitz near a point and its image. -/
theorem exists_lipschitzOnWith_comp {f : Y → Z} {g : X → Y} {x : X} (hc : ContinuousAt g x)
    (hg : ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K g U) (hf : ∃ K, ∃ U ∈ 𝓝 (g x), LipschitzOnWith K f U) :
    ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (f ∘ g) U := by
  obtain ⟨K, U, hU, hg⟩ := hg
  obtain ⟨L, V, hV, hf⟩ := hf
  exact ⟨L * K, U ∩ g ⁻¹' V, inter_mem hU (hc hV), hf.comp (hg.mono inter_subset_left)
    fun _ h => h.2⟩

/-- Preimages of null sets under a local diffeomorphism are null sets. -/
theorem tendsto_inf_ae {τ : Space3 → Space3} {z : Space3} (hτ : ContDiffAt ℝ 1 τ z)
    {L : Space3 ≃L[ℝ] Space3} (hL : HasFDerivAt τ (L : Space3 →L[ℝ] Space3) z) :
    Tendsto τ (𝓝 z ⊓ ae volume) (𝓝 (τ z) ⊓ ae volume) := by
  let e := hτ.toOpenPartialHomeomorph τ hL one_ne_zero
  have hz : z ∈ e.source := hτ.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  have hs : ContDiffAt ℝ 1 e.symm (τ z) := hτ.to_localInverse hL one_ne_zero
  obtain ⟨f', u, hu, -, hd⟩ := contDiffAt_one_iff.1 hs
  refine tendsto_inf.2 ⟨hτ.continuousAt.tendsto.mono_left inf_le_left, fun s hs => ?_⟩
  have h0 : volume (e.symm '' (sᶜ ∩ u)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (fun y hy => (hd y hy.2).differentiableAt.differentiableWithinAt)
      (measure_mono_null inter_subset_left hs)
  refine mem_inf_iff_superset.2 ⟨_, inter_mem (e.open_source.mem_nhds hz) (hτ.continuousAt hu),
    (e.symm '' (sᶜ ∩ u))ᶜ, compl_mem_ae_iff.2 h0, fun x hx => ?_⟩
  by_contra hxs
  exact hx.2 ⟨τ x, ⟨hxs, hx.1.2⟩, e.left_inv hx.1.1⟩

/-- A three-form is multiplied by the determinant of a linear map. -/
theorem apply_comp_eq_det_mul (Ω : Space3 [⋀^Fin 3]→L[ℝ] ℝ) (g : Space3 →L[ℝ] Space3)
    (v : Fin 3 → Space3) : Ω (fun i => g (v i)) = g.det * Ω v := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h := fun w => DFunLike.congr_fun (Ω.toAlternatingMap.eq_smul_basis_det e) w
  have h1 : Ω (fun i => g (v i)) = Ω e * e.det (g ∘ v) := h _
  have h2 : Ω v = Ω e * e.det v := h _
  rw [h1, h2, ContinuousLinearMap.det, ← ContinuousLinearMap.coe_coe, e.det_comp]
  ring

end Model

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace Space3 N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- The one-form `α`, read in the chart at `x₀`, is Lipschitz near this point. -/
def IsLipschitzAt (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : M) : Prop :=
  ∃ K, ∃ U ∈ 𝓝 (extChartAt (𝓡 3) x₀ x₀), LipschitzOnWith K (formInChartB (𝓡 3) x₀ α) U

/-- The three-form `α ∧ dα` in the chart at `c`.  Where `α` is Lipschitz it is defined almost
everywhere, by Rademacher's theorem. -/
def volumeInChart (c : M) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (z : Space3) :
    Space3 [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (formInChartB (𝓡 3) c α z)
    (extDeriv (formInChartB (𝓡 3) c α) z)

/-- The form `α ∧ dα` is bounded from below near `x₀` by a positive constant: almost everywhere
near this point it is at least a positive number on a positive frame, fixed in the chart. -/
def HasPositiveVolumeAt (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x₀), b.orientation = o.toFun x₀ →
    ∃ δ > 0, ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x₀ x₀) ⊓ ae volume, δ ≤ volumeInChart x₀ α z (frame b)

/-- The form `α ∧ dα` is almost everywhere non-negative near `x₀`. -/
def HasNonnegVolumeAt (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x₀), b.orientation = o.toFun x₀ →
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x₀ x₀) ⊓ ae volume, 0 ≤ volumeInChart x₀ α z (frame b)

/-- Near a point, a form that is a pull-back is one in the charts. -/
theorem formInChart_eventuallyEq {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y) :
    formInChartB (𝓡 3) x α =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] fun z =>
      (formInChartB (𝓡 3) (f x) β (writtenInExtChartAt (𝓡 3) (𝓡 3) x f z)).compContinuousLinearMap
        (fderiv ℝ (writtenInExtChartAt (𝓡 3) (𝓡 3) x f) z) := by
  have h1 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) (η := α) x
    (mem_extChartAt_target x) (by rw [extChartAt_to_inv]; exact h)
  have h2 := Manifold.formInChart_pullback_eventuallyEq (I := 𝓡 3) (I' := 𝓡 3) (f := f) (x₀ := x)
    (((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun y hy => hy.mdifferentiableAt one_ne_zero) β
  simp only [ModelWithCorners.range_eq_univ, nhdsWithin_univ, fderivWithin_univ] at h1 h2
  exact h1.trans h2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A map that is smooth at a point is so in the charts. -/
theorem contDiffAt_writtenInExtChartAt {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt (𝓡 3) (𝓡 3) x f) (extChartAt (𝓡 3) x x) := by
  have := (contMDiffAt_iff.1 hf).2
  rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this

/-- A form that is a pull-back of a Lipschitz form near a point is Lipschitz there. -/
theorem IsLipschitzAt.of_pullback {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hβ : IsLipschitzAt β (f x)) (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y) :
    IsLipschitzAt α x := by
  have hτ := contDiffAt_writtenInExtChartAt hf
  have heq := formInChart_eventuallyEq hf h
  set τ := writtenInExtChartAt (𝓡 3) (𝓡 3) x f
  have hz : τ (extChartAt (𝓡 3) x x) = extChartAt (𝓡 3) (f x) (f x) := by
    simp only [τ, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [IsLipschitzAt, ← hz] at hβ
  have h1 := exists_lipschitzOnWith_comp hτ.continuousAt
    ((hτ.of_le (by simp)).exists_lipschitzOnWith) hβ
  have h2 := ((hτ.fderiv_right (m := ∞) (by simp)).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨K₁, U₁, hU₁, h1⟩ := h1
  obtain ⟨K₂, U₂, hU₂, h2⟩ := h2
  have hβc : ContinuousAt (formInChartB (𝓡 3) (f x) β) (τ (extChartAt (𝓡 3) x x)) := by
    obtain ⟨K, U, hU, hL⟩ := hβ
    exact hL.continuousOn.continuousAt hU
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_comp
    (f := fun p : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) × (Space3 →L[ℝ] Space3) =>
      p.1.compContinuousLinearMap p.2)
    (g := fun z => (formInChartB (𝓡 3) (f x) β (τ z), fderiv ℝ τ z))
    ((hβc.comp hτ.continuousAt).prodMk (hτ.fderiv_right (m := ∞) (by simp)).continuousAt)
    ⟨_, _, inter_mem hU₁ hU₂, (h1.mono inter_subset_left).prodMk (h2.mono inter_subset_right)⟩
    ((Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.of_le
      (by simp)).exists_lipschitzOnWith)
  obtain ⟨V, hV, he⟩ := heq.exists_mem
  exact ⟨K, U ∩ V, inter_mem hU hV, fun z hz w hw => by
    rw [he hz.2, he hw.2]
    exact hL hz.1 hw.1⟩

/-- The chart readings of a Lipschitz form are differentiable almost everywhere. -/
theorem IsLipschitzAt.eventually_differentiableAt {x : M} (h : IsLipschitzAt α x) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume,
      DifferentiableAt ℝ (formInChartB (𝓡 3) x α) z := by
  obtain ⟨K, U, hU, hL⟩ := h
  have : FiniteDimensional ℝ (Space3 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv.finiteDimensional
  refine eventually_inf.2 ⟨_, interior_mem_nhds.2 hU, _, hL.ae_differentiableWithinAt_of_mem, ?_⟩
  intro z hz
  exact (hz.2 (interior_subset hz.1)).differentiableAt (mem_interior_iff_mem_nhds.1 hz.1)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The derivative in the charts of a map with an invertible differential. -/
theorem hasFDerivAt_writtenInExtChartAt {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    {L : Space3 ≃L[ℝ] Space3} (hL : ∀ v, L v = mfderiv (𝓡 3) (𝓡 3) f x v) :
    HasFDerivAt (writtenInExtChartAt (𝓡 3) (𝓡 3) x f) (L : Space3 →L[ℝ] Space3)
      (extChartAt (𝓡 3) x x) := by
  have h1 := (hf.mdifferentiableAt (by simp)).mfderiv
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h1
  rw [show (L : Space3 →L[ℝ] Space3) = fderiv ℝ (writtenInExtChartAt (𝓡 3) (𝓡 3) x f)
    (extChartAt (𝓡 3) x x) from h1 ▸ ContinuousLinearMap.ext hL]
  exact ((contDiffAt_writtenInExtChartAt hf).differentiableAt (by simp)).hasFDerivAt

/-- Almost everywhere the volume of a pull-back is the pull-back of the volume. -/
theorem eventually_volumeInChart_eq {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    {L : Space3 ≃L[ℝ] Space3} (hL : ∀ v, L v = mfderiv (𝓡 3) (𝓡 3) f x v)
    (hβ : IsLipschitzAt β (f x)) (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume, volumeInChart x α z =
      (volumeInChart (f x) β (writtenInExtChartAt (𝓡 3) (𝓡 3) x f z)).compContinuousLinearMap
        (fderiv ℝ (writtenInExtChartAt (𝓡 3) (𝓡 3) x f) z) := by
  have hτ := contDiffAt_writtenInExtChartAt hf
  have heq := formInChart_eventuallyEq hf h
  have hd := hβ.eventually_differentiableAt
  have hL' := hasFDerivAt_writtenInExtChartAt hf hL
  set τ := writtenInExtChartAt (𝓡 3) (𝓡 3) x f
  have hz : τ (extChartAt (𝓡 3) x x) = extChartAt (𝓡 3) (f x) (f x) := by
    simp only [τ, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [← hz] at hd
  filter_upwards [(tendsto_inf_ae (hτ.of_le (by simp)) hL').eventually hd,
    heq.eventuallyEq_nhds.filter_mono inf_le_left,
    ((hτ.of_le (m := 2) ENat.LEInfty.out).eventually (by simp)).filter_mono inf_le_left]
    with z h1 h2 h3
  have h4 := h2.extDeriv_eq.trans (extDeriv_pullback h1 h3 (by simp))
  rw [volumeInChart, h4, h2.self_of_nhds]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, volumeInChart,
    Manifold.wedgeOneAt_apply, Manifold.wedgeOneAt_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : ((formInChartB (𝓡 3) (f x) β (τ z)).compContinuousLinearMap (fderiv ℝ τ z)) ![v i] =
      formInChartB (𝓡 3) (f x) β (τ z) ![fderiv ℝ τ z (v i)] :=
    congrArg (formInChartB (𝓡 3) (f x) β (τ z)) (funext fun j => by fin_cases j; rfl)
  rw [h5]
  rfl

/-- The volume of a pull-back on a positive frame is at least half the volume of the form on the
image of the frame. -/
theorem eventually_exists_volumeInChart_eq {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x) (ho : o.PreservesAt o' f x) (hβ : IsLipschitzAt β (f x))
    (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)} (hb : b.orientation = o.toFun x) :
    ∃ b' : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (f x)),
      b'.orientation = o'.toFun (f x) ∧ ∀ {P : ℝ → Prop},
        (∀ᶠ w in 𝓝 (extChartAt (𝓡 3) (f x) (f x)) ⊓ ae volume,
          P (volumeInChart (f x) β w (frame b'))) →
        ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume, ∃ c t, 1 / 2 ≤ c ∧ P t ∧
          volumeInChart x α z (frame b) = c * t := by
  obtain ⟨A, hA, hAo⟩ := ho
  let L : Space3 ≃L[ℝ] Space3 := (show Space3 ≃ₗ[ℝ] Space3 from A).toContinuousLinearEquiv
  have hb' : (b.map A).orientation = o'.toFun (f x) := by
    rw [Basis.orientation_map, hb]
    refine Eq.trans ?_ hAo
    generalize Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun x) = w
    induction w using Module.Ray.ind with | _ u hu => ?_
    rfl
  refine ⟨b.map A, hb', fun {P} hP => ?_⟩
  have hτ := contDiffAt_writtenInExtChartAt hf
  have hL := hasFDerivAt_writtenInExtChartAt hf (L := L) hA
  have hv := eventually_volumeInChart_eq hf (L := L) hA hβ h
  set τ := writtenInExtChartAt (𝓡 3) (𝓡 3) x f
  have hz : τ (extChartAt (𝓡 3) x x) = extChartAt (𝓡 3) (f x) (f x) := by
    simp only [τ, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [← hz] at hP
  have hdet : ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x),
      1 / 2 < ((fderiv ℝ τ z).comp (L.symm : Space3 →L[ℝ] Space3)).det := by
    have hc : ContinuousAt (fun z => ((fderiv ℝ τ z).comp (L.symm : Space3 →L[ℝ] Space3)).det)
        (extChartAt (𝓡 3) x x) := ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hτ.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const)
    refine hc.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hL.fderiv, L.coe_comp_coe_symm, ContinuousLinearMap.det]
    norm_num
  filter_upwards [hv, (tendsto_inf_ae (hτ.of_le (by simp)) hL).eventually hP,
    hdet.filter_mono inf_le_left] with z h1 h2 h3
  refine ⟨_, _, h3.le, h2, ?_⟩
  refine Eq.trans ?_ (apply_comp_eq_det_mul (volumeInChart (f x) β (τ z)) _ (frame (b.map A)))
  refine (DFunLike.congr_fun h1 (frame b)).trans
    (congrArg (volumeInChart (f x) β (τ z)) (funext fun i => ?_))
  exact congrArg (fderiv ℝ τ z) (L.symm_apply_apply (frame b i)).symm

/-- The volume stays positive under orientation preserving local diffeomorphisms. -/
theorem HasPositiveVolumeAt.of_pullback {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : o.PreservesAt o' f x) (hβ : IsLipschitzAt β (f x)) (hv : HasPositiveVolumeAt o' β (f x))
    (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y) : HasPositiveVolumeAt o α x := by
  intro b hb
  obtain ⟨b', hb', hP⟩ := eventually_exists_volumeInChart_eq hf ho hβ h hb
  obtain ⟨δ, hδ, hv⟩ := hv b' hb'
  refine ⟨1 / 2 * δ, by positivity, (hP hv).mono fun z ⟨c, t, hc, ht, he⟩ => ?_⟩
  exact he ▸ mul_le_mul hc ht hδ.le (le_trans (by norm_num) hc)

/-- The volume stays non-negative under orientation preserving local diffeomorphisms. -/
theorem HasNonnegVolumeAt.of_pullback {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : o.PreservesAt o' f x) (hβ : IsLipschitzAt β (f x)) (hv : HasNonnegVolumeAt o' β (f x))
    (h : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f β y) : HasNonnegVolumeAt o α x := by
  intro b hb
  obtain ⟨b', hb', hP⟩ := eventually_exists_volumeInChart_eq hf ho hβ h hb
  refine (hP (P := fun t => 0 ≤ t) (hv b' hb')).mono fun z ⟨c, t, hc, ht, he⟩ => ?_
  exact he ▸ mul_nonneg (le_trans (by norm_num) hc) ht

end FurtherProofs.TautFoliation
