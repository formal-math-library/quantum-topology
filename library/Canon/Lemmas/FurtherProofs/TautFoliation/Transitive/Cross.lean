/-
The first order change of the contact volume of a Lipschitz one-form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.MollifyForm

/-!
# The first order change of the contact volume

For Lipschitz one-forms `α` and `β` the contact volume of `α + ε β` is
`α ∧ dα + ε (α ∧ dβ + β ∧ dα) + ε² β ∧ dβ` almost everywhere.  The form `β` pushes `α` where the
term of first order is positive.
-/

open Set Filter Module MeasureTheory Metric
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame IsPositiveAt)
open Manifold (formInChartB pullback)
open Manifold.LocalCohomology (chartForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace Space3 N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' β' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- The form `α ∧ dβ + β ∧ dα` in the chart at `c`. -/
def crossInChart (c : M) (α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (z : Space3) :
    Space3 [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (formInChartB (𝓡 3) c α z)
      (extDeriv (formInChartB (𝓡 3) c β) z) +
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (formInChartB (𝓡 3) c β z)
      (extDeriv (formInChartB (𝓡 3) c α) z)

/-- Multiplying the second form multiplies the cross term. -/
theorem volumeInChart_add_smul {c : M} {z : Space3}
    (hα : DifferentiableAt ℝ (formInChartB (𝓡 3) c α) z)
    (hβ : DifferentiableAt ℝ (formInChartB (𝓡 3) c β) z) (ε : ℝ) :
    volumeInChart c (α + ε • β) z =
      volumeInChart c α z + ε • crossInChart c α β z + ε ^ 2 • volumeInChart c β z := by
  rw [volumeInChart, Manifold.formInChart_add, Manifold.formInChart_smul,
    extDeriv_add hα (hβ.const_smul ε), extDeriv_smul]
  ext v
  simp only [volumeInChart, crossInChart, Manifold.wedgeOneAt_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, zsmul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Sums of Lipschitz forms are Lipschitz. -/
theorem IsLipschitzAt.add {x : M} (hα : IsLipschitzAt α x) (hβ : IsLipschitzAt β x) :
    IsLipschitzAt (α + β) x := by
  obtain ⟨K, U, hU, hα⟩ := hα
  obtain ⟨L, V, hV, hβ⟩ := hβ
  refine ⟨K + L, U ∩ V, inter_mem hU hV, ?_⟩
  rw [Manifold.formInChart_add]
  exact (hα.mono inter_subset_left).add (hβ.mono inter_subset_right)

/-- Multiples of Lipschitz forms are Lipschitz. -/
theorem IsLipschitzAt.const_smul {x : M} (hα : IsLipschitzAt α x) (c : ℝ) :
    IsLipschitzAt (c • α) x := by
  obtain ⟨K, U, hU, hα⟩ := hα
  refine ⟨‖c‖₊ * K, U, hU, ?_⟩
  rw [Manifold.formInChart_smul]
  exact (lipschitzWith_smul c).comp_lipschitzOnWith hα

/-- The cross term is a difference of contact volumes. -/
theorem crossInChart_eq {c : M} {z : Space3} (hα : DifferentiableAt ℝ (formInChartB (𝓡 3) c α) z)
    (hβ : DifferentiableAt ℝ (formInChartB (𝓡 3) c β) z) :
    crossInChart c α β z =
      volumeInChart c (α + β) z - volumeInChart c α z - volumeInChart c β z := by
  have h := volumeInChart_add_smul hα hβ 1
  rw [one_smul, one_smul, one_pow, one_smul] at h
  rw [h]
  abel

/-- Almost everywhere the cross term of pull-backs is the pull-back of the cross term. -/
theorem eventually_crossInChart_eq {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    {L : Space3 ≃L[ℝ] Space3} (hL : ∀ v, L v = mfderiv (𝓡 3) (𝓡 3) f x v)
    (hα' : IsLipschitzAt α' (f x)) (hβ' : IsLipschitzAt β' (f x))
    (hα : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f α' y)
    (hβ : ∀ᶠ y in 𝓝 x, β y = pullback (𝓡 3) (𝓡 3) f β' y) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume, crossInChart x α β z =
      (crossInChart (f x) α' β' (writtenInExtChartAt (𝓡 3) (𝓡 3) x f z)).compContinuousLinearMap
        (fderiv ℝ (writtenInExtChartAt (𝓡 3) (𝓡 3) x f) z) := by
  have hadd : ∀ᶠ y in 𝓝 x, (α + β) y = pullback (𝓡 3) (𝓡 3) f (α' + β') y := by
    filter_upwards [hα, hβ] with y h1 h2
    rw [Manifold.pullback_add, Pi.add_apply, Pi.add_apply, h1, h2]
  have ht := tendsto_inf_ae ((contDiffAt_writtenInExtChartAt hf).of_le (by simp))
    (hasFDerivAt_writtenInExtChartAt hf hL)
  have hz : writtenInExtChartAt (𝓡 3) (𝓡 3) x f (extChartAt (𝓡 3) x x) =
      extChartAt (𝓡 3) (f x) (f x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [hz] at ht
  filter_upwards [eventually_volumeInChart_eq hf hL (hα'.add hβ') hadd,
    eventually_volumeInChart_eq hf hL hα' hα, eventually_volumeInChart_eq hf hL hβ' hβ,
    ht.eventually hα'.eventually_differentiableAt, ht.eventually hβ'.eventually_differentiableAt,
    (IsLipschitzAt.of_pullback hf hα' hα).eventually_differentiableAt,
    (IsLipschitzAt.of_pullback hf hβ' hβ).eventually_differentiableAt] with z h1 h2 h3 h4 h5 h6 h7
  rw [crossInChart_eq h6 h7, crossInChart_eq h4 h5, h1, h2, h3]
  rfl

/-- The form `α ∧ dβ + β ∧ dα` is bounded from below near `x₀` by a positive constant: `β` pushes
the planes of `α` towards positive contact planes. -/
def HasPositiveCrossAt (o : Manifold.Orientation (𝓡 3) M)
    (α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x₀), b.orientation = o.toFun x₀ →
    ∃ δ > 0, ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x₀ x₀) ⊓ ae volume, δ ≤ crossInChart x₀ α β z (frame b)

/-- The form `α ∧ dβ + β ∧ dα` is almost everywhere non-negative near `x₀`. -/
def HasNonnegCrossAt (o : Manifold.Orientation (𝓡 3) M)
    (α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x₀), b.orientation = o.toFun x₀ →
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x₀ x₀) ⊓ ae volume, 0 ≤ crossInChart x₀ α β z (frame b)

/-- The cross term of pull-backs on a positive frame is at least half the cross term on the image
of the frame. -/
theorem eventually_exists_crossInChart_eq {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x) (ho : o.PreservesAt o' f x)
    (hα' : IsLipschitzAt α' (f x)) (hβ' : IsLipschitzAt β' (f x))
    (hα : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f α' y)
    (hβ : ∀ᶠ y in 𝓝 x, β y = pullback (𝓡 3) (𝓡 3) f β' y)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)} (hb : b.orientation = o.toFun x) :
    ∃ b' : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (f x)),
      b'.orientation = o'.toFun (f x) ∧ ∀ {P : ℝ → Prop},
        (∀ᶠ w in 𝓝 (extChartAt (𝓡 3) (f x) (f x)) ⊓ ae volume,
          P (crossInChart (f x) α' β' w (frame b'))) →
        ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume, ∃ c t, 1 / 2 ≤ c ∧ P t ∧
          crossInChart x α β z (frame b) = c * t := by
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
  have hv := eventually_crossInChart_eq hf (L := L) hA hα' hβ' hα hβ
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
  refine Eq.trans ?_ (apply_comp_eq_det_mul (crossInChart (f x) α' β' (τ z)) _ (frame (b.map A)))
  refine (DFunLike.congr_fun h1 (frame b)).trans
    (congrArg (crossInChart (f x) α' β' (τ z)) (funext fun i => ?_))
  exact congrArg (fderiv ℝ τ z) (L.symm_apply_apply (frame b i)).symm

/-- The cross term stays positive under orientation preserving local diffeomorphisms. -/
theorem HasPositiveCrossAt.of_pullback {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : o.PreservesAt o' f x) (hα' : IsLipschitzAt α' (f x)) (hβ' : IsLipschitzAt β' (f x))
    (h : HasPositiveCrossAt o' α' β' (f x))
    (hα : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f α' y)
    (hβ : ∀ᶠ y in 𝓝 x, β y = pullback (𝓡 3) (𝓡 3) f β' y) : HasPositiveCrossAt o α β x := by
  intro b hb
  obtain ⟨b', hb', hP⟩ := eventually_exists_crossInChart_eq hf ho hα' hβ' hα hβ hb
  obtain ⟨δ, hδ, hv⟩ := h b' hb'
  refine ⟨1 / 2 * δ, by positivity, (hP hv).mono fun z ⟨c, t, hc, ht, he⟩ => ?_⟩
  exact he ▸ mul_le_mul hc ht hδ.le (le_trans (by norm_num) hc)

/-- The cross term stays non-negative under orientation preserving local diffeomorphisms. -/
theorem HasNonnegCrossAt.of_pullback {f : M → N} {x : M} (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : o.PreservesAt o' f x) (hα' : IsLipschitzAt α' (f x)) (hβ' : IsLipschitzAt β' (f x))
    (h : HasNonnegCrossAt o' α' β' (f x))
    (hα : ∀ᶠ y in 𝓝 x, α y = pullback (𝓡 3) (𝓡 3) f α' y)
    (hβ : ∀ᶠ y in 𝓝 x, β y = pullback (𝓡 3) (𝓡 3) f β' y) : HasNonnegCrossAt o α β x := by
  intro b hb
  obtain ⟨b', hb', hP⟩ := eventually_exists_crossInChart_eq hf ho hα' hβ' hα hβ hb
  refine (hP (P := fun t => 0 ≤ t) (h b' hb')).mono fun z ⟨c, t, hc, ht, he⟩ => ?_
  exact he ▸ mul_nonneg (le_trans (by norm_num) hc) ht

/-- The cross term of forms on Euclidean space. -/
theorem crossInChart_space3 (z : Space3) (θ η : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) :
    crossInChart (M := Space3) z θ η = fun w =>
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (θ w) (extDeriv η w) +
        Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (η w) (extDeriv θ w) := by
  funext w
  change Manifold.wedgeOneAt _ (formInChartB (𝓡 3) (M := Space3) z θ w)
      (extDeriv (formInChartB (𝓡 3) (M := Space3) z η) w) +
    Manifold.wedgeOneAt _ (formInChartB (𝓡 3) (M := Space3) z η w)
      (extDeriv (formInChartB (𝓡 3) (M := Space3) z θ) w) = _
  rw [formInChartB_space3, formInChartB_space3]

/-- Near a point of the domain of a chart a form is the pull-back of its reading. -/
theorem eventually_eq_pullback_formInChartB {k : ℕ} {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ᶠ y in 𝓝 x, η y = pullback (𝓡 3) (𝓡 3) (N := Space3) (extChartAt (𝓡 3) c)
      (formInChartB (𝓡 3) c η) y := by
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx] with y hy
  rw [← chartForm_eq_pullback hy, Manifold.LocalCohomology.chartForm_formInChartB c η hy]

/-- The sign of the cross term may be read in any chart. -/
theorem hasPositiveCrossAt_of_chart {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    {w : Orientation ℝ Space3 (Fin (finrank ℝ Space3))}
    (ho : o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c) x)
    (hα : IsLipschitzAt α x) (hβ : IsLipschitzAt β x)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) c)} (hb : b.orientation = w)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c x) ⊓ ae volume,
      δ ≤ crossInChart c α β z (frame b)) : HasPositiveCrossAt o α β x := by
  refine HasPositiveCrossAt.of_pullback (N := Space3) (f := extChartAt (𝓡 3) c)
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)) ho
    (isLipschitzAt_space3_iff.2 (hα.exists_lipschitzOnWith hx))
    (isLipschitzAt_space3_iff.2 (hβ.exists_lipschitzOnWith hx)) (fun b' hb' => ?_)
    (eventually_eq_pullback_formInChartB hx α) (eventually_eq_pullback_formInChartB hx β)
  have hd : 0 < b.det b' := (Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
  refine ⟨b.det b' * δ, mul_pos hd hδ, ?_⟩
  rw [crossInChart_space3]
  refine h.mono fun z hz => (mul_le_mul_of_nonneg_left hz hd.le).trans_eq ?_
  exact (GaugeAnalysis.ContactExistence.apply_frame_eq (M := Space3) (x := extChartAt (𝓡 3) c x)
    (fun _ => crossInChart c α β z) b' b).symm

/-- The cross term may be seen to be non-negative in any chart. -/
theorem hasNonnegCrossAt_of_chart {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    {w : Orientation ℝ Space3 (Fin (finrank ℝ Space3))}
    (ho : o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c) x)
    (hα : IsLipschitzAt α x) (hβ : IsLipschitzAt β x)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) c)} (hb : b.orientation = w)
    (h : ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c x) ⊓ ae volume, 0 ≤ crossInChart c α β z (frame b)) :
    HasNonnegCrossAt o α β x := by
  refine HasNonnegCrossAt.of_pullback (N := Space3) (f := extChartAt (𝓡 3) c)
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)) ho
    (isLipschitzAt_space3_iff.2 (hα.exists_lipschitzOnWith hx))
    (isLipschitzAt_space3_iff.2 (hβ.exists_lipschitzOnWith hx)) (fun b' hb' => ?_)
    (eventually_eq_pullback_formInChartB hx α) (eventually_eq_pullback_formInChartB hx β)
  have hd : 0 < b.det b' := (Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
  rw [crossInChart_space3]
  refine h.mono fun z hz => (mul_nonneg hd.le hz).trans_eq ?_
  exact (GaugeAnalysis.ContactExistence.apply_frame_eq (M := Space3) (x := extChartAt (𝓡 3) c x)
    (fun _ => crossInChart c α β z) b' b).symm

/-- What holds almost everywhere near a point does so near the points around it. -/
theorem eventually_eventually_inf_ae {p : Space3 → Prop} {z : Space3}
    (h : ∀ᶠ w in 𝓝 z ⊓ ae volume, p w) : ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y ⊓ ae volume, p w := by
  obtain ⟨u, hu, v, hv, h⟩ := eventually_inf.1 h
  filter_upwards [eventually_mem_nhds_iff.2 hu] with y hy
  exact eventually_inf.2 ⟨u, hy, v, hv, h⟩

/-- Positivity of the cross term is open. -/
theorem HasPositiveCrossAt.eventually {x : M} (h : HasPositiveCrossAt o α β x)
    (hα : ∀ y, IsLipschitzAt α y) (hβ : ∀ y, IsLipschitzAt β y) :
    ∀ᶠ y in 𝓝 x, HasPositiveCrossAt o α β y := by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  obtain ⟨δ, hδ, h⟩ := h b hb
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x, eventually_preservesAt_extChartAt o x,
    (continuousAt_extChartAt (I := 𝓡 3) x).eventually (eventually_eventually_inf_ae h)]
    with y h1 h2 h3
  exact hasPositiveCrossAt_of_chart h1 h2 (hα y) (hβ y) hb hδ h3

/-- Positivity of the contact volume is open. -/
theorem HasPositiveVolumeAt.eventually {x : M} (h : HasPositiveVolumeAt o α x)
    (hα : ∀ y, IsLipschitzAt α y) : ∀ᶠ y in 𝓝 x, HasPositiveVolumeAt o α y := by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  obtain ⟨δ, hδ, h⟩ := h b hb
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x, eventually_preservesAt_extChartAt o x,
    (continuousAt_extChartAt (I := 𝓡 3) x).eventually (eventually_eventually_inf_ae h)]
    with y h1 h2 h3
  refine (hasPositiveVolumeAt_chartForm h1 h2 ((hα y).exists_lipschitzOnWith h1) hb hδ h3).congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) x).mem_nhds h1] with z hz
  exact (Manifold.LocalCohomology.chartForm_formInChartB x α hz).symm

/-- Products of Lipschitz forms and of their derivatives are bounded. -/
theorem exists_eventually_wedge_le {x : M} (hα : IsLipschitzAt α x) (hβ : IsLipschitzAt β x)
    (v : Fin 3 → Space3) : ∃ C, ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x),
      |Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (formInChartB (𝓡 3) x α z)
        (extDeriv (formInChartB (𝓡 3) x β) z) v| ≤ C := by
  obtain ⟨K, U, hU, hα⟩ := hα
  obtain ⟨L, V, hV, hβ⟩ := hβ
  obtain ⟨Q, hQ⟩ := exists_forall_wedgeOneAt_extDeriv_eq v
  simp only [hQ]
  refine ⟨‖Q‖ * (‖formInChartB (𝓡 3) x α (extChartAt (𝓡 3) x x)‖ + 1) * L, ?_⟩
  filter_upwards [eventually_mem_nhds_iff.2 hV,
    (hα.continuousOn.continuousAt hU).norm.eventually (ge_mem_nhds (lt_add_one _))] with z h1 h2
  exact (Q.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg Q))
    (norm_fderiv_le_of_lipschitzOn ℝ h1 hβ) (norm_nonneg _) (by positivity))

variable {β₁ β₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The cross term is linear in the second form. -/
theorem crossInChart_add_smul {c : M} {z : Space3}
    (h₁ : DifferentiableAt ℝ (formInChartB (𝓡 3) c β₁) z)
    (h₂ : DifferentiableAt ℝ (formInChartB (𝓡 3) c β₂) z) (t : ℝ) :
    crossInChart c α (β₁ + t • β₂) z = crossInChart c α β₁ z + t • crossInChart c α β₂ z := by
  rw [crossInChart, Manifold.formInChart_add, Manifold.formInChart_smul,
    extDeriv_add h₁ (h₂.const_smul t), extDeriv_smul]
  ext v
  simp only [crossInChart, Manifold.wedgeOneAt_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, zsmul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Sums of forms with non-negative cross terms have one. -/
theorem HasNonnegCrossAt.add_smul {x : M} (h₁ : HasNonnegCrossAt o α β₁ x)
    (h₂ : HasNonnegCrossAt o α β₂ x) (hl₁ : IsLipschitzAt β₁ x) (hl₂ : IsLipschitzAt β₂ x) {t : ℝ}
    (ht : 0 ≤ t) : HasNonnegCrossAt o α (β₁ + t • β₂) x := by
  intro b hb
  filter_upwards [h₁ b hb, h₂ b hb, hl₁.eventually_differentiableAt,
    hl₂.eventually_differentiableAt] with z h1 h2 h3 h4
  rw [crossInChart_add_smul h3 h4]
  exact add_nonneg h1 (mul_nonneg ht h2)

/-- Adding a form with non-negative cross term keeps a positive one. -/
theorem HasPositiveCrossAt.add_smul {x : M} (h₁ : HasPositiveCrossAt o α β₁ x)
    (h₂ : HasNonnegCrossAt o α β₂ x) (hl₁ : IsLipschitzAt β₁ x) (hl₂ : IsLipschitzAt β₂ x) {t : ℝ}
    (ht : 0 ≤ t) : HasPositiveCrossAt o α (β₁ + t • β₂) x := by
  intro b hb
  obtain ⟨δ, hδ, h₁⟩ := h₁ b hb
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h₁, h₂ b hb, hl₁.eventually_differentiableAt,
    hl₂.eventually_differentiableAt] with z h1 h2 h3 h4
  rw [crossInChart_add_smul h3 h4]
  exact h1.trans (le_add_of_nonneg_right (mul_nonneg ht h2))

/-- A large multiple of a form with positive cross term makes up for every other form. -/
theorem HasPositiveCrossAt.exists_nhds_eventually {x : M} (h : HasPositiveCrossAt o α β₂ x)
    (hα : ∀ y, IsLipschitzAt α y) (h₁ : ∀ y, IsLipschitzAt β₁ y) (h₂ : ∀ y, IsLipschitzAt β₂ y) :
    ∃ V ∈ 𝓝 x, ∀ᶠ t : ℝ in atTop, ∀ y ∈ V, HasNonnegCrossAt o α (β₁ + t • β₂) y := by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  obtain ⟨δ, hδ, h⟩ := h b hb
  obtain ⟨C, hC⟩ := exists_eventually_wedge_le (hα x) (h₁ x) (frame b)
  obtain ⟨C', hC'⟩ := exists_eventually_wedge_le (h₁ x) (hα x) (frame b)
  have h3 := eventually_eventually_inf_ae (h.and (((hC.and hC').filter_mono inf_le_left).and
    ((h₁ x).eventually_differentiableAt.and (h₂ x).eventually_differentiableAt)))
  refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) x)
    (inter_mem (eventually_preservesAt_extChartAt o x)
      ((continuousAt_extChartAt (I := 𝓡 3) x).eventually h3)), ?_⟩
  filter_upwards [eventually_ge_atTop ((C + C') / δ), eventually_ge_atTop 0]
    with t ht ht0 y ⟨hy1, hy2, hy3⟩
  rw [mem_ofPred_eq] at hy3
  refine hasNonnegCrossAt_of_chart hy1 hy2 (hα y) ((h₁ y).add ((h₂ y).const_smul t)) hb
    (hy3.mono fun z ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ?_)
  rw [crossInChart_add_smul h4 h5]
  have h6 := (div_le_iff₀ hδ).1 ht
  have h7 := mul_le_mul_of_nonneg_left h1 ht0
  have h8 := (abs_le.1 h2).1
  have h9 := (abs_le.1 h3).1
  have h10 : -(C + C') ≤ crossInChart x α β₁ z (frame b) := by
    rw [neg_add]
    exact add_le_add h8 h9
  change 0 ≤ crossInChart x α β₁ z (frame b) + t * crossInChart x α β₂ z (frame b)
  linarith

/-- Where the contact volume is positive, or non-negative and the cross term positive, small
perturbations have positive contact volume. -/
theorem HasNonnegVolumeAt.exists_nhds_eventually {x : M} (hn : HasNonnegVolumeAt o α x)
    (h : HasPositiveVolumeAt o α x ∨ HasPositiveCrossAt o α β x)
    (hα : ∀ y, IsLipschitzAt α y) (hβ : ∀ y, IsLipschitzAt β y) :
    ∃ V ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ V, HasPositiveVolumeAt o (α + t • β) y := by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  obtain ⟨C, hC⟩ := exists_eventually_wedge_le (hα x) (hβ x) (frame b)
  obtain ⟨C', hC'⟩ := exists_eventually_wedge_le (hβ x) (hα x) (frame b)
  obtain ⟨D, hD⟩ := exists_eventually_wedge_le (hβ x) (hβ x) (frame b)
  have h0 : ∃ δ > 0, ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume,
      0 ≤ volumeInChart x α z (frame b) ∧ (δ ≤ volumeInChart x α z (frame b) ∨
        δ ≤ crossInChart x α β z (frame b)) := by
    rcases h with h | h
    · obtain ⟨δ, hδ, h⟩ := h b hb
      exact ⟨δ, hδ, (hn b hb).and (h.mono fun _ => Or.inl)⟩
    · obtain ⟨δ, hδ, h⟩ := h b hb
      exact ⟨δ, hδ, (hn b hb).and (h.mono fun _ => Or.inr)⟩
  obtain ⟨δ, hδ, h0⟩ := h0
  have h3 := eventually_eventually_inf_ae (h0.and
    (((hC.and (hC'.and hD)).filter_mono inf_le_left).and
      ((hα x).eventually_differentiableAt.and (hβ x).eventually_differentiableAt)))
  refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) x)
    (inter_mem (eventually_preservesAt_extChartAt o x)
      ((continuousAt_extChartAt (I := 𝓡 3) x).eventually h3)), ?_⟩
  have ht : ∀ {c d : ℝ}, 0 < d → ∀ᶠ t in 𝓝[>] (0 : ℝ), t * c ≤ d := fun {c d} hd => by
    have : Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds
    exact this.eventually (ge_mem_nhds hd)
  filter_upwards [eventually_mem_nhdsWithin, ht (c := C + C' + D) (half_pos hδ),
    ht (c := D) (half_pos hδ), ht (c := 1) one_pos] with t ht0 ht1 ht2 ht3 y ⟨hy1, hy2, hy3⟩
  rw [mem_ofPred_eq] at hy3
  have ht0 : 0 < t := ht0
  have hl := (hα y).add ((hβ y).const_smul t)
  refine (hasPositiveVolumeAt_chartForm hy1 hy2 (hl.exists_lipschitzOnWith hy1) hb
    (mul_pos ht0 (half_pos hδ)) (hy3.mono fun z ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩ => ?_)).congr ?_
  · change t * (δ / 2) ≤ volumeInChart x (α + t • β) z (frame b)
    rw [volumeInChart_add_smul h6 h7]
    change t * (δ / 2) ≤ volumeInChart x α z (frame b) + t * crossInChart x α β z (frame b) +
      t ^ 2 * volumeInChart x β z (frame b)
    have h8 := (abs_le.1 h3).1
    have h9 := (abs_le.1 h4).1
    have h10 : -D ≤ volumeInChart x β z (frame b) := (abs_le.1 h5).1
    have h11 : -(C + C') ≤ crossInChart x α β z (frame b) := by
      rw [neg_add]
      exact add_le_add h8 h9
    have hD0 : 0 ≤ D := (abs_nonneg _).trans h5
    generalize volumeInChart x α z (frame b) = v at *
    generalize crossInChart x α β z (frame b) = u at *
    generalize volumeInChart x β z (frame b) = w at *
    have h12 := mul_le_mul_of_nonneg_left h10 (sq_nonneg t)
    rcases h2 with h2 | h2
    · have h13 := mul_le_mul_of_nonneg_left h11 ht0.le
      have h14 : t ^ 2 * D ≤ t * D := mul_le_mul_of_nonneg_right (by nlinarith) hD0
      nlinarith
    · have h13 := mul_le_mul_of_nonneg_left h2 ht0.le
      have h14 := mul_le_mul_of_nonneg_left ht2 ht0.le
      nlinarith
  · filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) x).mem_nhds hy1] with z hz
    exact (Manifold.LocalCohomology.chartForm_formInChartB x _ hz).symm

end FurtherProofs.TautFoliation
