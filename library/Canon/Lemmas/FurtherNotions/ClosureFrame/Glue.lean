/-
Continuous coframes of manifolds glued along open subsets.
-/
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Pushforward

/-!
# Gluing coframes

Two manifolds are glued along open subsets, and each of them has a continuous field of injective
linear maps on its tangent spaces.  If the two fields agree near the end of the overlap, the glued
manifold has such a field.

## Main result

* `FurtherNotions.ClosureFrame.exists_coframe_glue`
-/

open Set Filter Function
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherNotions.ClosureFrame

open FurtherProofs.SurgeryFrame

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- **Gluing coframes.**  The coframe `A` of the first manifold and the coframe `B` of the second
one agree on the overlap outside the compact subset `C` of the first manifold. -/
theorem exists_coframe_glue (D : Manifold.OpenGluing X Y) (hD : D.IsSmooth I ∞) [T2Space D.Space]
    [IsManifold I ∞ D.Space] {A : X → E →L[ℝ] V} {B : Y → E →L[ℝ] V}
    (hA : ∀ x, Injective (A x)) (hB : ∀ y, Injective (B y))
    (hAc : Continuous fun u : TangentBundle I X => A u.proj u.2)
    (hBc : Continuous fun u : TangentBundle I Y => B u.proj u.2) {C : Set X} (hC : IsCompact C)
    (h : ∀ x ∈ D.U, x ∉ C → ∀ v : E, A x v = B (D.σ x) (mfderiv I I D.σ x v)) :
    ∃ F : D.Space → E →L[ℝ] V, (∀ p, Injective (F p)) ∧
      Continuous fun u : TangentBundle I D.Space => F u.proj u.2 := by
  classical
  have hl := Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD
  have hr := Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD
  obtain ⟨L, hL, hLc⟩ := exists_pushforward (O := univ) (n := ∞) (fun p _ => hl p) (by simp)
    isOpen_univ (fun u _ => hAc.continuousAt) fun p _ q _ hpq v w hvw => by
      obtain rfl := D.inl_injective hpq
      rw [((hl p).mfderivToContinuousLinearEquiv (by simp)).injective hvw]
  obtain ⟨R, hR, hRc⟩ := exists_pushforward (O := univ) (n := ∞) (fun p _ => hr p) (by simp)
    isOpen_univ (fun u _ => hBc.continuousAt) fun p _ q _ hpq v w hvw => by
      obtain rfl := D.inr_injective hpq
      rw [((hr p).mfderivToContinuousLinearEquiv (by simp)).injective hvw]
  let F : D.Space → E →L[ℝ] V := fun p => if p ∈ range D.inl then L p else R p
  have hFl : ∀ p ∈ range D.inl, F p = L p := fun p hp => if_pos hp
  have hFr : ∀ p ∉ range D.inl, F p = R p := fun p hp => if_neg hp
  refine ⟨F, fun p => ?_, continuous_iff_continuousAt.2 fun u => ?_⟩
  · obtain ⟨x | y, hp⟩ := D.surjective_proj p
    · replace hp : D.inl x = p := hp
      subst hp
      rw [hFl _ ⟨x, rfl⟩]
      refine Injective.of_comp_right (fun v w hvw => hA x ?_)
        ((hl x).mfderivToContinuousLinearEquiv (by simp)).surjective
      exact (hL x trivial v).symm.trans (hvw.trans (hL x trivial w))
    · replace hp : D.inr y = p := hp
      subst hp
      by_cases hy : D.inr y ∈ range D.inl
      · obtain ⟨x, hx⟩ := hy
        rw [← hx, hFl _ ⟨x, rfl⟩]
        refine Injective.of_comp_right (fun v w hvw => hA x ?_)
          ((hl x).mfderivToContinuousLinearEquiv (by simp)).surjective
        exact (hL x trivial v).symm.trans (hvw.trans (hL x trivial w))
      · rw [hFr _ hy]
        refine Injective.of_comp_right (fun v w hvw => hB y ?_)
          ((hr y).mfderivToContinuousLinearEquiv (by simp)).surjective
        exact (hR y trivial v).symm.trans (hvw.trans (hR y trivial w))
  · by_cases hu : u.proj ∈ range D.inl
    · refine (hLc u (by rwa [image_univ])).congr ?_
      filter_upwards [(D.isOpenEmbedding_inl.isOpen_range.preimage
        (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hu] with v hv
      rw [hFl _ hv]
    · obtain ⟨x | y, hp⟩ := D.surjective_proj u.proj
      · exact absurd ⟨x, hp⟩ hu
      replace hp : D.inr y = u.proj := hp
      have hCl : IsClosed (D.inl '' C) := (hC.image D.continuous_inl).isClosed
      refine (hRc u (by rw [image_univ]; exact ⟨y, hp⟩)).congr ?_
      filter_upwards [(D.isOpenEmbedding_inr.isOpen_range.preimage
        (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds ⟨y, hp⟩,
        (hCl.isOpen_compl.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds
          fun hu' => hu (image_subset_range _ _ hu')] with v hv hvC
      by_cases hv' : v.proj ∈ range D.inl
      swap
      · rw [hFr _ hv']
      obtain ⟨x, hx⟩ := hv'
      obtain ⟨z, hz⟩ := hv
      obtain ⟨hxU, rfl⟩ := D.inl_eq_inr_iff.1 (hx.trans hz.symm)
      have hxC : x ∉ C := fun hxC => hvC ⟨x, hxC, hx⟩
      rw [hFl _ ⟨x, hx⟩]
      obtain ⟨w, hw⟩ : ∃ w : E, (mfderiv I I D.inl x w : E) = v.2 :=
        ((hl x).mfderivToContinuousLinearEquiv (by simp)).surjective v.2
      have hσ : MDifferentiableAt I I D.σ x :=
        (hD.1 x hxU).mdifferentiableAt (by simp)
      have hchain : (mfderiv I I D.inl x w : E) =
          mfderiv I I D.inr (D.σ x) (mfderiv I I D.σ x w) := by
        have hev : D.inl =ᶠ[𝓝 x] D.inr ∘ D.σ := (D.inr_σ_eventuallyEq hxU).mono fun z hz => hz.symm
        rw [hev.mfderiv_eq, mfderiv_comp x ((hr _).contMDiffAt.mdifferentiableAt (by simp)) hσ]
        rfl
      rw [← hw, ← hx]
      refine Eq.trans ?_ ((hR (D.σ x) trivial _).trans
        ((h x hxU hxC w).symm.trans (hL x trivial w).symm))
      exact congr (congrArg (fun p => ⇑(R p)) (D.inr_σ hxU).symm) hchain

end FurtherNotions.ClosureFrame

end
