/-
Pull-back of differential forms on manifolds along smooth maps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.DifferentialForm.ChartIndependence

/-!
# Pull-back of differential forms

For a map `f : M → N` between manifolds and a differential form `η` on `N`, the pull-back
`f^* η` is the form on `M` whose value at `x` is the value of `η` at `f x` on the images of the
tangent vectors under the differential of `f`.

## Main definitions

* `Manifold.pullback I I' f η`: the pull-back of the form `η` along `f`.

## Main results

* `Manifold.IsSmoothForm.pullback`: the pull-back of a smooth form along a smooth map is smooth.
* `Manifold.pullback_wedgeOne`: the pull-back commutes with the wedge product.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The alternatization of continuous multilinear maps, as a continuous linear map. -/
theorem exists_alternatizationCLM (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    ∃ Alt : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →L[ℝ] E [⋀^Fin k]→L[ℝ] V,
      ∀ f v, Alt f v = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →ₗ[ℝ] E [⋀^Fin k]→L[ℝ] V :=
    { toFun := ContinuousMultilinearMap.alternatization
      map_add' := map_add _
      map_smul' := fun c f => by
        ext v
        simp only [ContinuousMultilinearMap.alternatization_apply_apply,
          ContinuousAlternatingMap.smul_apply, _root_.smul_apply,
          RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _ }
  have hL : ∀ f v, L f v = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ) :=
    fun f v => ContinuousMultilinearMap.alternatization_apply_apply f v
  refine ⟨L.mkContinuous (k.factorial) fun f => ?_, fun f v => hL f v⟩
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [hL]
  calc ‖∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ)‖
      ≤ ∑ σ : Equiv.Perm (Fin k), ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ‖f‖ * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ = ‖f (v ∘ σ)‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1]
        refine (f.le_opNorm _).trans_eq ?_
        congr 1
        exact Equiv.prod_comp σ fun i => ‖v i‖
    _ = k.factorial * ‖f‖ * ∏ i, ‖v i‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, mul_assoc]

/-- The composition of an alternating map with a linear map is smooth as a function of both. -/
theorem contDiff_alternating_compContinuousLinearMap :
    ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
      p.1.compContinuousLinearMap p.2) := by
  obtain ⟨Alt, hAlt⟩ := exists_alternatizationCLM E' V k
  have h1 : ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
      (p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k => p.2)) := by
    have h2 : ContDiff ℝ ∞ (fun q : ((i : Fin k) → E' →L[ℝ] E) ×
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V => q.2.compContinuousLinearMap q.1) :=
      contDiff_iff_contDiffAt.2 fun q =>
        ContinuousMultilinearMap.cpolynomialAt_uncurry_compContinuousLinearMap.contDiffAt
    have h3 : ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
        ((fun _ : Fin k => p.2, p.1.toContinuousMultilinearMap) : ((i : Fin k) → E' →L[ℝ] E) ×
          ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V)) := by
      refine ContDiff.prodMk (contDiff_pi.2 fun _ => contDiff_snd) ?_
      exact (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
        (ι := Fin k)).contDiff.comp contDiff_fst
    exact h2.comp h3
  have h4 : (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) => p.1.compContinuousLinearMap p.2) =
      fun p => ((k.factorial : ℝ)⁻¹) • Alt
        ((p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k => p.2)) := by
    funext p
    ext v
    have h5 : ∀ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        p.1 (fun i => p.2 ((v ∘ σ) i)) = p.1 (⇑p.2 ∘ v) := by
      intro σ
      have := p.1.toAlternatingMap.map_perm (⇑p.2 ∘ v) σ
      have h6 : p.1 (fun i => p.2 ((v ∘ σ) i)) = Equiv.Perm.sign σ • p.1 (⇑p.2 ∘ v) := this
      rw [h6, smul_smul, Int.units_mul_self, one_smul]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, hAlt,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap, h5, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h4]
  exact (Alt.contDiff.comp h1).const_smul _

end Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- A form is smooth as soon as, for every point `x`, the form read in the chart at `x` is
smooth near the coordinates of `x`. -/
theorem isSmoothForm_of_forall_contDiffWithinAt
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : ∀ x : M, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)) :
    IsSmoothForm I η := by
  intro x₀ z hz
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  suffices hs : ContDiffWithinAt ℝ ∞ (formInChartB I x₀ η) (range I) z from
    hs.mono (extChartAt_target_subset_range x₀)
  have heq := formInChart_eventuallyEq_pullback η x₀ hz
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I ((extChartAt I x₀).symm z)).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source _⟩
  have hφ : ContDiffWithinAt ℝ ∞
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z :=
    contDiffWithinAt_ext_coord_change _ x₀ hsrc
  have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I ((extChartAt I x₀).symm z) η
      ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')) (range I) z :=
    ContDiffWithinAt.comp (g := formInChartB I ((extChartAt I x₀).symm z) η) (t := range I) z
      (h ((extChartAt I x₀).symm z)) hφ fun _ _ => mem_range_self _
  have h2 : ContDiffWithinAt ℝ ∞ (fun z' => fderivWithin ℝ
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z')
      (range I) z := hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- A smooth form read in the chart at `x` is smooth near the coordinates of `x`. -/
theorem IsSmoothForm.contDiffWithinAt {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (x : M) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) :=
  (h x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)

/-! ### The pull-back -/

variable (I I') in
/-- The pull-back `f^* η` of a differential form `η` on `N` along a map `f : M → N`: its value at
`x` on tangent vectors `v₁, …, vₖ` is the value of `η` at `f x` on their images under the
differential of `f`. -/
def pullback (f : M → N) (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V := fun x =>
  (η (f x)).compContinuousLinearMap (mfderiv I I' f x)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The value of a pull-back on tangent vectors. -/
theorem pullback_apply (f : M → N) (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) (x : M)
    (v : Fin k → TangentSpace I x) :
    pullback I I' f η x v = η (f x) fun i => mfderiv I I' f x (v i) :=
  rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The pull-back commutes with multiplication by a real number. -/
theorem pullback_smul (f : M → N) (c : ℝ) (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    pullback I I' f (c • η) = c • pullback I I' f η := by
  funext x
  ext v
  rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The pull-back commutes with the wedge product of a one-form and a form. -/
theorem pullback_wedgeOne (f : M → N) (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (y : N) → TangentSpace I' y [⋀^Fin 1]→L[ℝ] V₁)
    (β : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V₂) :
    pullback I I' f (wedgeOne I' B α β) =
      wedgeOne I B (pullback I I' f α) (pullback I I' f β) := by
  funext x
  ext v
  rw [pullback_apply, wedgeOne_apply, wedgeOne_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : pullback I I' f α x ![v i] = α (f x) ![mfderiv I I' f x (v i)] := by
    rw [pullback_apply]
    congr 1
    funext j
    fin_cases j
    rfl
  have h2 : pullback I I' f β x (i.removeNth v) =
      β (f x) (i.removeNth fun j => mfderiv I I' f x (v j)) := rfl
  rw [h1, h2]

/-! ### Pull-backs in charts -/

/-- The derivative of the extended chart at `x₀` is the change of coordinates of tangent
vectors. -/
theorem mfderiv_extChartAt_eq_tangentCoordChange {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x = tangentCoordChange I x x₀ x := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]

/-- The derivative of the inverse of the extended chart at `x₀` is the change of coordinates of
tangent vectors. -/
theorem mfderivWithin_extChartAt_symm_eq_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x) =
      tangentCoordChange I x₀ x x := by
  rw [← TangentBundle.symmL_trivializationAt hx, TangentBundle.symmL_trivializationAt_eq_core hx]

/-- The derivative of a map read in the charts at `x₀` and `f x₀`, at a point `z` of the image of
the chart at `x₀` whose image by `f` lies in the domain of the chart at `f x₀`: it is the
differential of `f` between the changes of coordinates of tangent vectors. -/
theorem fderivWithin_writtenInExtChartAt {f : M → N} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hfz : f ((extChartAt I x₀).symm z) ∈ (extChartAt I' (f x₀)).source)
    (hf : MDifferentiableAt I I' f ((extChartAt I x₀).symm z)) :
    fderivWithin ℝ (writtenInExtChartAt I I' x₀ f) (range I) z =
      ((tangentCoordChange I' (f ((extChartAt I x₀).symm z)) (f x₀)
          (f ((extChartAt I x₀).symm z))).comp
        (show E →L[ℝ] E' from mfderiv I I' f ((extChartAt I x₀).symm z))).comp
          (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z)) := by
  set p : M := (extChartAt I x₀).symm z with hp
  have hps : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hpc : p ∈ (chartAt H x₀).source := by rwa [← extChartAt_source (I := I)]
  have hfc : f p ∈ (chartAt H' (f x₀)).source := by rwa [← extChartAt_source (I := I')]
  have hzp : extChartAt I x₀ p = z := (extChartAt I x₀).right_inv hz
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z := I.uniqueMDiffOn z hzr
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z :=
    hf.comp_mdifferentiableWithinAt z h1
  have h3 : MDifferentiableAt I' 𝓘(ℝ, E') (extChartAt I' (f x₀)) (f p) :=
    mdifferentiableAt_extChartAt hfc
  have e1 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (writtenInExtChartAt I I' x₀ f) (range I) z =
      (mfderiv I' 𝓘(ℝ, E') (extChartAt I' (f x₀)) (f p)).comp
        (mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z) :=
    mfderiv_comp_mfderivWithin z h3 h2 hU
  have e2 : mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z =
      (mfderiv I I' f p).comp (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z) :=
    mfderiv_comp_mfderivWithin z hf h1 hU
  have e3 : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z =
      tangentCoordChange I x₀ p p := by
    have := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hpc
    rwa [hzp] at this
  rw [← mfderivWithin_eq_fderivWithin, e1, e2, e3, mfderiv_extChartAt_eq_tangentCoordChange hfc]
  rfl

/-- Near the coordinates of `x₀`, the pull-back `f^* η` read in the chart at `x₀` is the
pull-back, along `f` read in the charts at `x₀` and `f x₀`, of `η` read in the chart at
`f x₀`. -/
theorem formInChart_pullback_eventuallyEq {f : M → N} {x₀ : M}
    (hf : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I I' f x)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (pullback I I' f η) =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)] fun z =>
      (formInChartB I' (f x₀) η (writtenInExtChartAt I I' x₀ f z)).compContinuousLinearMap
        (fderivWithin ℝ (writtenInExtChartAt I I' x₀ f) (range I) z) := by
  have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] (extChartAt I x₀ x₀) :=
    extChartAt_target_mem_nhdsWithin x₀
  have hsymm : Tendsto (extChartAt I x₀).symm (𝓝[range I] (extChartAt I x₀ x₀)) (𝓝 x₀) := by
    have := (continuousAt_extChartAt_symm (I := I) x₀).tendsto
    rw [extChartAt_to_inv] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ z in 𝓝[range I] (extChartAt I x₀ x₀),
      f ((extChartAt I x₀).symm z) ∈ (extChartAt I' (f x₀)).source := by
    have hc : Tendsto (f ∘ (extChartAt I x₀).symm) (𝓝[range I] (extChartAt I x₀ x₀))
        (𝓝 (f x₀)) := hf.self_of_nhds.continuousAt.tendsto.comp hsymm
    exact hc.eventually
      ((isOpen_extChartAt_source (f x₀)).mem_nhds (mem_extChartAt_source (f x₀)))
  have h3 : ∀ᶠ z in 𝓝[range I] (extChartAt I x₀ x₀),
      MDifferentiableAt I I' f ((extChartAt I x₀).symm z) := hsymm.eventually hf
  filter_upwards [h1, h2, h3] with z hz hfs hd
  set p : M := (extChartAt I x₀).symm z with hp
  have e1 : (extChartAt I' (f x₀)).symm (writtenInExtChartAt I I' x₀ f z) = f p :=
    (extChartAt I' (f x₀)).left_inv hfs
  have e2 := fderivWithin_writtenInExtChartAt (I := I) (I' := I') hz hfs hd
  have key : ∀ u : E', tangentCoordChange I' (f x₀) (f p) (f p)
      (tangentCoordChange I' (f p) (f x₀) (f p) u) = u := fun u =>
    (tangentCoordChange_comp (I := I') ⟨⟨mem_extChartAt_source (f p), hfs⟩,
      mem_extChartAt_source (f p)⟩).trans
        (tangentCoordChange_self (I := I') (mem_extChartAt_source (f p)))
  ext v
  simp only [formInChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [e1, e2]
  refine (pullback_apply f η p _).trans
    (congrArg (fun w : Fin k → TangentSpace I' (f p) => η (f p) w) (funext fun i => ?_))
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  exact (key _).symm

/-- The pull-back of a form along a map which is smooth near `x` is smooth near the coordinates
of `x` when read in the chart at `x`, if the form is smooth near the coordinates of `f x` when
read in the chart at `f x`. -/
theorem contDiffWithinAt_formInChart_pullback {f : M → N} {x : M}
    (hf : ∀ᶠ x' in 𝓝 x, ContMDiffAt I I' ∞ f x')
    {η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I' (f x) η) (range I')
      (extChartAt I' (f x) (f x))) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (pullback I I' f η)) (range I) (extChartAt I x x) := by
  have heq := formInChart_pullback_eventuallyEq
    (hf.mono fun x' hx' => hx'.mdifferentiableAt (by simp)) η
  have hzr : extChartAt I x x ∈ range I := mem_range_self _
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hF : ContDiffWithinAt ℝ ∞ (writtenInExtChartAt I I' x f) (range I) (extChartAt I x x) :=
    (contMDiffAt_iff.1 hf.self_of_nhds).2
  have hFx : writtenInExtChartAt I I' x f (extChartAt I x x) = extChartAt I' (f x) (f x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [← hFx] at hη
  have h1 : ContDiffWithinAt ℝ ∞
      (fun z => formInChartB I' (f x) η (writtenInExtChartAt I I' x f z)) (range I)
      (extChartAt I x x) :=
    ContDiffWithinAt.comp (g := formInChartB I' (f x) η) (t := range I') _ hη hF
      fun _ _ => mem_range_self _
  have h2 : ContDiffWithinAt ℝ ∞
      (fun z => fderivWithin ℝ (writtenInExtChartAt I I' x f) (range I) z) (range I)
      (extChartAt I x x) := hF.fderivWithin_right I.uniqueDiffOn (by simp) hzr
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- The pull-back of a smooth form along a smooth map is smooth. -/
theorem IsSmoothForm.pullback {η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I' η) {f : M → N} (hf : ContMDiff I I' ∞ f) :
    IsSmoothForm I (Manifold.pullback I I' f η) :=
  isSmoothForm_of_forall_contDiffWithinAt fun x =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun x' => hf x')
      (hη.contDiffWithinAt (f x))

end FurtherProofs.RationalSurgery.Manifold
