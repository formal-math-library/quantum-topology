/-
Circle-valued maps on tori with handles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorus
import Canon.Lemmas.Surface.TypeCompact

/-!
# Maps of tori with handles to the circle

A smooth map of the torus to the circle that is constant near the place of the handles extends by
this constant to the torus with handles.

## Main result

* `InstantonKnot.IsHandledTorus.exists_extend`.
-/

open scoped Manifold ContDiff
open Set Topology Function

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {h : ℕ} {N : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- The image of a compact set outside `N` is closed. -/
theorem IsHandledTorus.isClosed_image (hJ : IsHandledTorus h N J) {K : Set (Circle × Circle)}
    (hK : IsClosed K) (hKN : Disjoint K N) : IsClosed (J '' K) :=
  have := hJ.isOfType.t2Space
  (hK.isCompact.image_of_continuousOn fun x hx =>
    (hJ.isLocalDiffeomorphAt x (disjoint_left.1 hKN hx)).contMDiffAt.continuousAt.continuousWithinAt
    ).isClosed

/-- Maps of the torus to the circle extend over the handles if they are constant there. -/
theorem IsHandledTorus.exists_extend (hJ : IsHandledTorus h N J) {f : Circle × Circle → ℂ}
    (hf : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f) (hn : ∀ x, ‖f x‖ = 1)
    (hN : ∀ᶠ x in 𝓝ˢ N, f x = -1) :
    ∃ e : F → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧ (∀ y, ‖e y‖ = 1) ∧ (∀ x ∉ N, e (J x) = f x) ∧
      ∀ y ∉ J '' Nᶜ, e y = -1 := by
  classical
  let e : F → ℂ := fun y => if y ∈ J '' Nᶜ then f (invFunOn J Nᶜ y) else -1
  have he : ∀ x ∉ N, e (J x) = f x := fun x hx =>
    (if_pos (mem_image_of_mem J hx)).trans (congrArg f (hJ.injOn.leftInvOn_invFunOn hx))
  have he' : ∀ y ∉ J '' Nᶜ, e y = -1 := fun y hy => if_neg hy
  refine ⟨e, fun y => ?_, fun y => ?_, he, he'⟩
  · by_cases hy : y ∈ J '' Nᶜ
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' := hJ.isLocalDiffeomorphAt x hx
      have h1 : hx'.localInverse (J x) = x := hx'.localInverse_left_inv hx'.localInverse_mem_target
      have h2 : ∀ᶠ y in 𝓝 (J x), hx'.localInverse y ∈ Nᶜ :=
        hx'.localInverse_contMDiffAt.continuousAt.eventually_mem
          (hJ.isClosed.isOpen_compl.mem_nhds (by rwa [h1]))
      refine (hf.contMDiffAt.comp (J x) hx'.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [h2, hx'.localInverse_eventuallyEq_right] with y hy hy'
      exact (congrArg e hy').symm.trans (he _ hy)
    · obtain ⟨U, hU, hNU, hUf⟩ := mem_nhdsSet_iff_exists.1 hN
      have hK := hJ.isClosed_image hU.isClosed_compl (disjoint_compl_left_iff_subset.2 hNU)
      refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun hy' =>
        hy (image_mono (compl_subset_compl.2 hNU) hy')] with z hz
      by_cases hz' : z ∈ J '' Nᶜ
      · obtain ⟨x, hx, rfl⟩ := hz'
        exact (he x hx).trans (hUf (by_contra fun h => hz ⟨x, h, rfl⟩))
      · exact he' z hz'
  · by_cases hy : y ∈ J '' Nᶜ
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [he x hx, hn]
    · rw [he' y hy, norm_neg, norm_one]

end FurtherProofs.InstantonKnot
