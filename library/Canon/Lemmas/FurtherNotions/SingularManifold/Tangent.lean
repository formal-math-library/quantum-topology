import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Convergence of tangent vectors

Tangent vectors of a manifold converge when their points do and their images under an immersion in a
vector space do, or their images under a map of vector bundles that is injective on the fibres.
-/

open Bundle Set Function Filter Topology

open scoped Manifold ContDiff

namespace CobordismSingularities

/-- Vectors converge when their images under a convergent family of linear maps do and the limit of
the maps is injective. -/
theorem tendsto_of_tendsto_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {α : Type*} {l : Filter α} {L : α → E →L[ℝ] V} {L₀ : E →L[ℝ] V} (hL : Tendsto L l (𝓝 L₀))
    (hinj : Injective L₀) {u : α → E} {u₀ : E} (h : Tendsto (fun q => L q (u q)) l (𝓝 (L₀ u₀))) :
    Tendsto u l (𝓝 u₀) := by
  obtain ⟨ρl, hρl⟩ := L₀.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let ρ : V →L[ℝ] E := LinearMap.toContinuousLinearMap ρl
  have hρ : ρ.comp L₀ = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun w => LinearMap.congr_fun hρl w
  have hρL : Tendsto (fun q => ρ.comp (L q)) l (𝓝 (ρ.comp L₀)) :=
    ((ContinuousLinearMap.compL ℝ E V E ρ).continuous.tendsto _).comp hL
  have hA : ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) = ρ.comp L₀ := hρ.symm
  have hinv : ContinuousAt ContinuousLinearMap.inverse (ρ.comp L₀) :=
    hA ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (ContinuousLinearEquiv.refl ℝ E)).continuousAt
  have hev : ∀ᶠ q in l, (ρ.comp (L q)).inverse (ρ (L q (u q))) = u q := by
    filter_upwards [hρL.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hA⟩)] with q hq
    exact (show (ρ.comp (L q)).IsInvertible from hq).inverse_apply_self (u q)
  have hlim := (hinv.tendsto.comp hρL).prodMk_nhds ((ρ.continuous.tendsto _).comp h)
  have happ : Continuous fun z : (E →L[ℝ] E) × E => z.1 z.2 :=
    isBoundedBilinearMap_apply.continuous
  refine (((happ.tendsto _).comp hlim).congr' hev).trans_eq ?_
  exact congrArg 𝓝 ((show (ρ.comp L₀).IsInvertible from
    hA ▸ ContinuousLinearMap.isInvertible_equiv).inverse_apply_self u₀)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Tangent vectors converge when their points and their images under an immersion do. -/
theorem tendsto_of_tendsto_mfderiv {Φ : S → V} (hc : ContMDiff I 𝓘(ℝ, V) 1 Φ)
    {v : TangentBundle I S} (hinj : Injective (mfderiv I 𝓘(ℝ, V) Φ v.1)) {α : Type*} {l : Filter α}
    {u : α → TangentBundle I S} (h1 : Tendsto (fun q => (u q).1) l (𝓝 v.1))
    (h2 : Tendsto (fun q => (mfderiv I 𝓘(ℝ, V) Φ (u q).1 (u q).2 : V)) l
      (𝓝 (mfderiv I 𝓘(ℝ, V) Φ v.1 v.2 : V))) : Tendsto u l (𝓝 v) := by
  refine ((trivializationAt E (TangentSpace I) v.1).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := v))).2 ⟨h1, ?_⟩
  let L : S → E →L[ℝ] V := inTangentCoordinates I 𝓘(ℝ, V) id Φ (mfderiv I 𝓘(ℝ, V) Φ) v.1
  have hL : ContinuousAt L v.1 := ((hc v.1).mfderiv_const (m := 0) (by simp)).continuousAt
  have hV : ∀ (x y z : V) (w : V), tangentCoordChange 𝓘(ℝ, V) x y z w = w := by
    intro x y z w
    rw [tangentCoordChange_def]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      id_comp, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
    rfl
  have hval : ∀ q : TangentBundle I S, q.1 ∈ (chartAt H v.1).source →
      L q.1 ((trivializationAt E (TangentSpace I) v.1) q).2 =
        (mfderiv I 𝓘(ℝ, V) Φ q.1 q.2 : V) := by
    intro q hq
    show inTangentCoordinates I 𝓘(ℝ, V) id Φ (mfderiv I 𝓘(ℝ, V) Φ) v.1 q.1 _ = _
    rw [inTangentCoordinates_eq id Φ (fun x => mfderiv I 𝓘(ℝ, V) Φ x) hq (mem_univ _)]
    show tangentCoordChange 𝓘(ℝ, V) (Φ q.1) (Φ v.1) (Φ q.1) (mfderiv I 𝓘(ℝ, V) Φ q.1
      (tangentCoordChange I v.1 q.1 q.1 (tangentCoordChange I q.1 v.1 q.1 q.2))) = _
    refine (hV _ _ _ _).trans (congrArg (fun a : E => (mfderiv I 𝓘(ℝ, V) Φ q.1 a : V)) ?_)
    refine (tangentCoordChange_comp (z := q.1) ⟨⟨mem_extChartAt_source _, ?_⟩,
      mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))
    rw [extChartAt_source]
    exact hq
  have hinjL : Injective (L v.1) := by
    have hs : ∀ w : E, ((trivializationAt E (TangentSpace I) v.1) ⟨v.1, w⟩).2 = w := fun w =>
      tangentCoordChange_self (mem_extChartAt_source (I := I) v.1)
    intro w w' hw
    refine hinj ?_
    have e1 := hval ⟨v.1, w⟩ (mem_chart_source H v.1)
    have e2 := hval ⟨v.1, w'⟩ (mem_chart_source H v.1)
    rw [hs] at e1 e2
    exact e1.symm.trans (hw.trans e2)
  refine tendsto_of_tendsto_apply (hL.tendsto.comp h1) hinjL ?_
  rw [hval v (mem_chart_source H v.1)]
  refine h2.congr' ?_
  filter_upwards [h1.eventually (chart_source_mem_nhds H v.1)] with q hq
  exact (hval _ hq).symm

variable {B₁ B₂ F₁ F₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₁ : B₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁] {E₂ : B₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

/-- Vectors of a bundle converge when their points do and their images under a continuous map of
vector bundles that is injective on the fibres do. -/
theorem tendsto_of_tendsto_fibrewise {Φ : TotalSpace F₁ E₁ → TotalSpace F₂ E₂} (hΦ : Continuous Φ)
    (hlin : ∀ x, ∃ (b : B₂) (e : E₁ x →ₗ[ℝ] E₂ b), Injective e ∧ ∀ v, Φ ⟨x, v⟩ = ⟨b, e v⟩)
    {α : Type*} {l : Filter α} {u : α → TotalSpace F₁ E₁} {v : TotalSpace F₁ E₁}
    (h1 : Tendsto (fun q => (u q).1) l (𝓝 v.1)) (h2 : Tendsto (fun q => Φ (u q)) l (𝓝 (Φ v))) :
    Tendsto u l (𝓝 v) := by
  let e₁ := trivializationAt F₁ E₁ v.1
  let e₂ := trivializationAt F₂ E₂ (Φ v).1
  have hv₁ : v.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' v.1
  have hv₂ : (Φ v).1 ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let c := Module.finBasis ℝ F₁
  let g : F₁ → B₁ → F₂ := fun w x => (e₂ (Φ ⟨x, e₁.symm x w⟩)).2
  let L : B₁ → F₁ →L[ℝ] F₂ := fun x =>
    ∑ i, (LinearMap.toContinuousLinearMap (c.coord i)).smulRight (g (c i) x)
  have hbase : ∀ x w, (Φ ⟨x, w⟩).1 = (Φ ⟨x, 0⟩).1 := fun x w => by
    obtain ⟨b, e, -, he⟩ := hlin x
    rw [he, he]
  have hg : ∀ w, ContinuousAt (g w) v.1 := by
    intro w
    have h3 : ContinuousAt (fun x => (TotalSpace.mk' F₁ x (e₁.symm x w))) v.1 :=
      (e₁.continuousOn_symm.continuousAt ((e₁.open_baseSet.prod isOpen_univ).mem_nhds
        ⟨hv₁, mem_univ w⟩)).comp (f := fun x => (x, w)) (by fun_prop)
    have h4 : Φ ⟨v.1, e₁.symm v.1 w⟩ ∈ e₂.source := by
      rw [e₂.mem_source, hbase, ← hbase v.1 v.2]
      exact hv₂
    exact continuousAt_snd.comp ((e₂.continuousAt h4).comp
      (f := fun x => Φ (TotalSpace.mk' F₁ x (e₁.symm x w))) (hΦ.continuousAt.comp h3))
  have hL : ContinuousAt L v.1 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ F₁ F₂
      (LinearMap.toContinuousLinearMap (c.coord i))).continuous.tendsto _).comp (hg (c i))
  have hval : ∀ x ∈ e₁.baseSet, (Φ ⟨x, 0⟩).1 ∈ e₂.baseSet → ∀ w : E₁ x,
      L x (e₁ ⟨x, w⟩).2 = (e₂ (Φ ⟨x, w⟩)).2 := by
    intro x hx hx₂ w
    obtain ⟨b, e, -, he⟩ := hlin x
    have hb : b ∈ e₂.baseSet := by rwa [he] at hx₂
    let G : F₁ →ₗ[ℝ] F₂ := (e₂.linear ℝ hb).mk'.comp (e.comp (e₁.symmₗ ℝ x))
    have hG : ∀ ξ, G ξ = g ξ x := fun ξ => by
      show (e₂ ⟨b, e (e₁.symmₗ ℝ x ξ)⟩).2 = (e₂ (Φ ⟨x, e₁.symm x ξ⟩)).2
      rw [he, e₁.coe_symmₗ hx]
    have h3 : L x (e₁ ⟨x, w⟩).2 = G (e₁ ⟨x, w⟩).2 := by
      conv_rhs => rw [← c.sum_repr (e₁ ⟨x, w⟩).2, map_sum]
      simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, map_smul, ← hG]
    rw [h3, hG]
    show (e₂ (Φ ⟨x, e₁.symm x (e₁ ⟨x, w⟩).2⟩)).2 = _
    rw [e₁.symm_apply_apply_mk hx]
  have hv₀ : (Φ ⟨v.1, 0⟩).1 ∈ e₂.baseSet := by
    rw [← hbase v.1 v.2]
    exact hv₂
  refine (e₁.tendsto_nhds_iff (e₁.mem_source.2 hv₁)).2 ⟨h1, ?_⟩
  refine tendsto_of_tendsto_apply (hL.tendsto.comp h1) (fun ξ ξ' h => ?_) ?_
  · obtain ⟨b, e, hinj, he⟩ := hlin v.1
    have hb : b ∈ e₂.baseSet := by rwa [he] at hv₀
    have h3 := hval v.1 hv₁ hv₀ (e₁.symm v.1 ξ)
    have h4 := hval v.1 hv₁ hv₀ (e₁.symm v.1 ξ')
    rw [e₁.apply_mk_symm hv₁] at h3 h4
    have h5 := h3.symm.trans (h.trans h4)
    rw [he, he] at h5
    have h6 : e (e₁.symm v.1 ξ) = e (e₁.symm v.1 ξ') := by
      rw [← e₂.symm_apply_apply_mk hb (e (e₁.symm v.1 ξ)), h5, e₂.symm_apply_apply_mk hb]
    have h7 := congrArg (fun w => (e₁ ⟨v.1, w⟩).2) (hinj h6)
    simpa only [e₁.apply_mk_symm hv₁] using h7
  · have h3 : Tendsto (fun q => (e₂ (Φ (u q))).2) l (𝓝 (e₂ (Φ v)).2) :=
      (continuous_snd.tendsto _).comp ((e₂.continuousAt (e₂.mem_source.2 hv₂)).tendsto.comp h2)
    have h4 := hval v.1 hv₁ hv₀ v.2
    rw [show (⟨v.1, v.2⟩ : TotalSpace F₁ E₁) = v from rfl] at h4
    rw [h4]
    refine h3.congr' ?_
    filter_upwards [h1.eventually (e₁.open_baseSet.mem_nhds hv₁), h2.eventually
      ((e₂.open_baseSet.preimage (FiberBundle.continuous_proj F₂ E₂)).mem_nhds hv₂)] with q hq hq₂
    exact (hval (u q).1 hq (by rw [← hbase _ (u q).2]; exact hq₂) (u q).2).symm

end CobordismSingularities
