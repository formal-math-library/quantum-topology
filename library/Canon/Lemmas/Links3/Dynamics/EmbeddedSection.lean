/-
Embedded hypersurfaces that a vector field crosses are locally zero sets of functions.
-/
import Canon.Published2.VectorField.TransversalSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Embedded sections of a vector field as zero sets

The image of an embedding that is transversal to a vector field is, near each of its points, the
zero set of a smooth function that changes along the field.
-/

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace Published3.Dynamics

variable {E E' S M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace S]
  [ChartedSpace E S] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E' M] {κ : S → M} {v : ∀ x : M, TangentSpace 𝓘(ℝ, E') x}

/-- Near a point of an embedded transversal section the section is the zero set of a smooth function
whose derivative along the field is one at the point. -/
theorem exists_eventually_mem_range_iff [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E') ∞ M]
    (h : Published2.VectorField.IsTransversalSection 𝓘(ℝ, E) 𝓘(ℝ, E') κ v) (he : IsEmbedding κ)
    (s : S) : ∃ g : M → ℝ, ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ g (κ s) ∧
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℝ) g (κ s) (v (κ s)) = (1 : ℝ) ∧
      ∀ᶠ y in 𝓝 (κ s), y ∈ range κ ↔ g y = 0 := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  set c := chartAt E s
  set e := chartAt E' (κ s)
  have hs : s ∈ c.source := mem_chart_source E s
  have hκs : κ s ∈ e.source := mem_chart_source E' (κ s)
  have hκ := h.contMDiff s
  set K : E → E' := fun u => e (κ (c.symm u)) with hK
  have hK' : ContDiffAt ℝ ∞ K (c s) := by
    have h1 := (contMDiffAt_iff.1 hκ).2
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
    exact h1
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') κ s = fderiv ℝ K (c s) := by
    rw [hκ.mdifferentiableAt (by simp) |>.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ]
    rfl
  -- move the section along the field: the parameters and the time are coordinates
  set w : E' := v (κ s)
  set A : E →L[ℝ] E' := fderiv ℝ K (c s) with hA
  set L : E × ℝ →L[ℝ] E' := A.coprod (ContinuousLinearMap.toSpanSingleton ℝ w) with hL
  have hL' : Bijective L := by
    have h1 : Injective A := hd ▸ h.injective_mfderiv s
    have h2 : IsCompl (LinearMap.range A.toLinearMap) (Submodule.span ℝ {w}) := hd ▸ h.isCompl s
    have h3 : w ≠ 0 := h.ne_zero s
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
      have h4 : A p.1 = -(p.2 • w) := eq_neg_of_add_eq_zero_left hp
      have h5 := (Submodule.disjoint_def.1 h2.disjoint) (A p.1) ⟨p.1, rfl⟩
        (h4 ▸ neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
      refine Prod.ext ((injective_iff_map_eq_zero A).1 h1 _ h5) ?_
      exact (smul_eq_zero.1 (neg_eq_zero.1 (h4.symm.trans h5))).resolve_right h3
    · intro y
      obtain ⟨_, ⟨u, rfl⟩, _, h5, rfl⟩ := Submodule.mem_sup.1
        (h2.sup_eq_top ▸ Submodule.mem_top (x := y))
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h5
      exact ⟨(u, t), rfl⟩
  set F : E × ℝ → E' := fun p => K p.1 + p.2 • w with hF
  have hF' : ContDiffAt ℝ ∞ F (c s, 0) :=
    (ContDiffAt.comp (c s, (0 : ℝ)) hK' contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  set L' : (E × ℝ) ≃L[ℝ] E' := (LinearEquiv.ofBijective L.toLinearMap hL').toContinuousLinearEquiv
  have hFL : HasFDerivAt F (L' : E × ℝ →L[ℝ] E') (c s, 0) := by
    refine ((HasFDerivAt.comp (g := K) (c s, (0 : ℝ)) (hK'.differentiableAt (by simp)).hasFDerivAt
      hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const w)).congr_fderiv ?_
    ext p <;> simp [L', hL, hA]
  set G := hF'.localInverse hFL (by simp)
  have hF0 : F (c s, 0) = e (κ s) := by simp [hF, hK, hs]
  have hG : ContDiffAt ℝ ∞ G (e (κ s)) := hF0 ▸ hF'.to_localInverse hFL (by simp)
  have hGL : HasFDerivAt G (L'.symm : E' →L[ℝ] E × ℝ) (e (κ s)) :=
    hF0 ▸ ((hF'.hasStrictFDerivAt' hFL (by simp)).to_localInverse).hasFDerivAt
  have hleft : ∀ᶠ p in 𝓝 (c s, (0 : ℝ)), G (F p) = p :=
    (hF'.hasStrictFDerivAt' hFL (by simp)).eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (e (κ s)), F (G y) = y :=
    hF0 ▸ (hF'.hasStrictFDerivAt' hFL (by simp)).eventually_right_inverse
  have hG0 : G (e (κ s)) = (c s, 0) := hF0 ▸ hleft.self_of_nhds
  refine ⟨fun y => (G (e y)).2, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (g := fun u => (G u).2) (κ s) ?_
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E')))
    exact ContDiffAt.contMDiffAt (contDiffAt_snd.comp _ hG)
  · have h1 : HasFDerivAt (fun u => (G u).2) ((ContinuousLinearMap.snd ℝ E ℝ).comp
        (L'.symm : E' →L[ℝ] E × ℝ)) (e (κ s)) := hasFDerivAt_snd.comp _ hGL
    have h2 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ) (fun y => (G (e y)).2) (κ s)
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (L'.symm : E' →L[ℝ] E × ℝ)) := by
      refine ⟨?_, ?_⟩
      · exact continuousAt_snd.comp (ContinuousAt.comp hG.continuousAt (e.continuousAt hκs))
      · refine (h1.congr_of_eventuallyEq ?_).hasFDerivWithinAt
        filter_upwards [e.open_target.mem_nhds (e.map_source hκs)] with u hu
        exact congrArg (fun z => (G z).2) (e.right_inv hu)
    rw [h2.mfderiv]
    have h3 : L' ((0 : E), (1 : ℝ)) = w := by simp [L', hL]
    exact congrArg Prod.snd (h3 ▸ L'.symm_apply_apply ((0 : E), (1 : ℝ)))
  · have h1 : ∀ᶠ x in 𝓝 s, (G (e (κ x))).2 = 0 := by
      have h2 : ContinuousAt (fun x => (c x, (0 : ℝ))) s :=
        (c.continuousAt hs).prodMk continuousAt_const
      filter_upwards [h2.eventually hleft, c.open_source.mem_nhds hs] with x hx hxs
      simpa [hF, hK, c.left_inv hxs] using congrArg Prod.snd hx
    rw [he.nhds_eq_comap, eventually_comap] at h1
    have h3 : ContinuousAt (fun y => G (e y)) (κ s) :=
      ContinuousAt.comp hG.continuousAt (e.continuousAt hκs)
    have h4 : ∀ᶠ p : E × ℝ in 𝓝 (c s, (0 : ℝ)), κ (c.symm p.1) ∈ e.source := by
      have h5 : ContinuousAt (fun p : E × ℝ => κ (c.symm p.1)) (c s, 0) :=
        h.contMDiff.continuous.continuousAt.comp
          (ContinuousAt.comp (g := c.symm) (c.symm.continuousAt (c.map_source hs)) continuousAt_fst)
      exact h5.eventually_mem (e.open_source.mem_nhds (by simpa [hs] using hκs))
    filter_upwards [h1, (e.continuousAt hκs).eventually hright, e.open_source.mem_nhds hκs,
      h3.eventually (hG0.symm ▸ h4)] with y h5 h6 h7 h8
    refine ⟨fun ⟨x, hx⟩ => hx ▸ h5 x hx, fun h9 => ⟨c.symm (G (e y)).1, ?_⟩⟩
    refine e.injOn h8 h7 ?_
    simpa [hF, hK, h9] using h6

end Published3.Dynamics
