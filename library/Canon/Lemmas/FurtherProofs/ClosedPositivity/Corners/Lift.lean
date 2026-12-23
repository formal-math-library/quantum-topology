/-
Lifts through smooth embeddings with bijective differential are smooth.
-/
import Canon.Lemmas.Manifold.ParametrisationInverse

/-!
# Lifts through embeddings of manifolds with corners

Let `j : M → N` be a smooth topological embedding of manifolds with corners of the same dimension,
and let `f` be a map to `M` such that `j ∘ f` is smooth.  Then `f` is smooth, too, at every point
where the differential of `j` is bijective.  The image of `j` need not be open, so the inverse
function theorem is of no use here: but the inverse of `j` is continuous on the image, and this is
all that is needed (`ContDiffOn.contDiffWithinAt_of_leftInverse`).

## Main results

* `FurtherProofs.ClosedPositivity.contMDiffWithinAt_of_comp_isEmbedding`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.ClosedPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X]

/-- **Lifts through embeddings are smooth**: if `j` is a smooth embedding, `j ∘ f` is smooth and the
differential of `j` is bijective at `f x`, then `f` is smooth at `x`, whatever the models with
corners. -/
theorem contMDiffWithinAt_of_comp_isEmbedding {j : M → N} (hj : ContMDiff I J ∞ j)
    (he : IsEmbedding j) {f : X → M} {s : Set X} {x : X}
    (hd : Bijective (mfderiv I J j (f x))) (hf : ContMDiffWithinAt K J ∞ (j ∘ f) s x) :
    ContMDiffWithinAt K I ∞ f s x := by
  have hfc : ContinuousWithinAt f s x := he.continuousWithinAt_iff.2 hf.continuousWithinAt
  refine contMDiffWithinAt_iff_target.2 ⟨hfc, ?_⟩
  set φ := extChartAt I (f x) with hφ
  set ψ := extChartAt J (j (f x)) with hψ
  -- the domain of `j` in the charts
  set S : Set E := φ.target ∩ φ.symm ⁻¹' (j ⁻¹' ψ.source) with hS
  obtain ⟨O, hO, hOs⟩ : ∃ O : Set E, IsOpen O ∧ S = O ∩ range I := by
    refine ⟨I.symm ⁻¹' ((chartAt H (f x)).target ∩ (chartAt H (f x)).symm ⁻¹' (j ⁻¹' ψ.source)),
      ((chartAt H (f x)).isOpen_inter_preimage_symm ((isOpen_extChartAt_source (j (f x))).preimage
        hj.continuous)).preimage I.continuous_symm, ?_⟩
    rw [hS, hφ, extChartAt_target]
    ext z
    simp only [extChartAt_coe_symm, mem_inter_iff, mem_preimage, comp_apply]
    tauto
  have hs : UniqueDiffOn ℝ S := by
    rw [hOs, inter_comm]
    exact I.uniqueDiffOn.inter hO
  have hcd : ContDiffOn ℝ ∞ (ψ ∘ j ∘ φ.symm) S := (contMDiff_iff.1 hj).2 (f x) (j (f x))
  have hmem : ∀ m ∈ φ.source, j m ∈ ψ.source → φ m ∈ S := fun m hm hjm =>
    ⟨φ.map_source hm, by rwa [mem_preimage, φ.left_inv hm]⟩
  have hx : φ (f x) ∈ S := hmem _ (mem_extChartAt_source _) (mem_extChartAt_source _)
  -- the inverse of `j` on its image
  have : Nonempty M := ⟨f x⟩
  have hinv : LeftInverse (invFun j) j := leftInverse_invFun he.injective
  have hic : ContinuousOn (invFun j) (range j) :=
    he.continuousOn_iff.2 <| continuousOn_id.congr fun y ⟨m, hm⟩ => by
      rw [comp_apply, ← hm, hinv m, id]
  have hT : ∀ z ∈ (ψ ∘ j ∘ φ.symm) '' S, z ∈ ψ.target ∧ ψ.symm z ∈ range j ∧
      invFun j (ψ.symm z) ∈ φ.source ∧ φ (invFun j (ψ.symm z)) ∈ S ∧
      (ψ ∘ j ∘ φ.symm) (φ (invFun j (ψ.symm z))) = z := by
    rintro z ⟨w, hw, rfl⟩
    have h1 : ψ.symm ((ψ ∘ j ∘ φ.symm) w) = j (φ.symm w) := ψ.left_inv hw.2
    refine ⟨ψ.map_source hw.2, h1 ▸ mem_range_self _, ?_⟩
    rw [h1, hinv, φ.right_inv hw.1]
    exact ⟨φ.map_target hw.1, hw, rfl⟩
  have hmain : ContDiffWithinAt ℝ ∞ (φ ∘ invFun j ∘ ψ.symm) ((ψ ∘ j ∘ φ.symm) '' S)
      (ψ (j (f x))) := by
    have hval : φ (invFun j (ψ.symm (ψ (j (f x))))) = φ (f x) := by
      rw [ψ.left_inv (mem_extChartAt_source _), hinv]
    refine hcd.contDiffWithinAt_of_leftInverse (by simp) hs ?_ (fun z hz => (hT z hz).2.2.2.1)
      (fun z hz => (hT z hz).2.2.2.2) ⟨φ (f x), hx, ?_⟩ ?_
    · exact (continuousOn_extChartAt _).comp (hic.comp ((continuousOn_extChartAt_symm _).mono
        fun z hz => (hT z hz).1) fun z hz => (hT z hz).2.1) fun z hz => (hT z hz).2.2.1
    · rw [comp_apply, comp_apply, φ.left_inv (mem_extChartAt_source _)]
    · have hder : fderivWithin ℝ (ψ ∘ j ∘ φ.symm) S (φ (f x)) = mfderiv I J j (f x) := by
        rw [hOs, inter_comm, fderivWithin_inter (hO.mem_nhds (hOs ▸ hx).1),
          (hj.mdifferentiableAt (by simp)).mfderiv]
        simp only [writtenInExtChartAt, hψ, hφ]
      rw [hval, hder]
      exact ⟨ContinuousLinearEquiv.ofBijective (mfderiv I J j (f x))
        (LinearMap.ker_eq_bot_of_injective hd.1) (LinearMap.range_eq_top_of_surjective _ hd.2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  -- `f` in the chart is the composite with `j ∘ f`
  have hnear : ∀ᶠ y in 𝓝[s] x, f y ∈ φ.source ∧ j (f y) ∈ ψ.source :=
    (hfc.eventually_mem (extChartAt_source_mem_nhds _)).and
      (hf.continuousWithinAt.eventually_mem (extChartAt_source_mem_nhds _))
  have h1 : ContMDiffWithinAt K 𝓘(ℝ, E') ∞ (ψ ∘ j ∘ f) s x := (contMDiffWithinAt_iff_target.1 hf).2
  refine ((ContMDiffWithinAt.comp' x hmain.contMDiffWithinAt h1).mono_of_mem_nhdsWithin
    ?_).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with y hy hys
    exact ⟨hys, φ (f y), hmem _ hy.1 hy.2, by rw [comp_apply, comp_apply, φ.left_inv hy.1]; rfl⟩
  · filter_upwards [hnear] with y hy
    simp only [comp_apply, ψ.left_inv hy.2, hinv (f y)]
  · simp only [comp_apply, ψ.left_inv (mem_extChartAt_source _), hinv (f x)]

end FurtherProofs.ClosedPositivity
