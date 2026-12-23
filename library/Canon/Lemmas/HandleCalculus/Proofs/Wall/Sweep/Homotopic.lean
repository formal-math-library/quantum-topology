/-
Homotopic circles in a four-manifold are isotopic.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.LoopIsotopy

/-!
# Homotopic circles are isotopic

In a closed four-manifold a homotopy between two embedded circles is moved, with the ends held,
to an isotopy, which an ambient isotopy follows.  The isotopy has support in any open set which
holds the homotopy.

## Main results

* `HandleCalculus.Wall.exists_ambientIsotopy_of_homotopy`: circles homotopic in an open set are
  ambient isotopic in it point by point.
* `HandleCalculus.Wall.exists_ambientIsotopy_of_homotopic`: homotopic circles are ambient
  isotopic point by point.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour}

/-- **Circles homotopic in an open set are isotopic in it**, point by point. -/
theorem exists_ambientIsotopy_of_homotopy {c₀ c₁ : C(Circle, Z.carrier)}
    (h₀ : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c₀) (h₁ : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c₁)
    (he₀ : IsEmbeddedLoop (𝓡∂ 4) c₀) (he₁ : IsEmbeddedLoop (𝓡∂ 4) c₁) (H : c₀.Homotopy c₁)
    {U : Set Z.carrier} (hU : IsOpen U) (hHU : ∀ x, H x ∈ U) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z U Φ ∧
      ∀ θ, Φ 1 (c₀ θ) = c₁ θ := by
  let e := Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞
  let F : ℝ × Circle → Manifold.OverEuclidean 4 Z.carrier := fun p =>
    e (H (projIcc 0 1 zero_le_one p.1, p.2))
  have hF : Continuous F := e.continuous.comp (H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hlow : ∀ t ≤ (0 : ℝ), ∀ θ, F (t, θ) = e (c₀ θ) := fun t ht θ => by
    show e (H (_, θ)) = _
    rw [projIcc_of_le_left zero_le_one ht]
    exact congrArg e (H.apply_zero θ)
  have hhigh : ∀ t, (1 : ℝ) ≤ t → ∀ θ, F (t, θ) = e (c₁ θ) := fun t ht θ => by
    show e (H (_, θ)) = _
    rw [projIcc_of_right_le zero_le_one ht]
    exact congrArg e (H.apply_one θ)
  have hemb : ∀ {c : C(Circle, Z.carrier)}, ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c →
      IsEmbeddedLoop (𝓡∂ 4) c → IsEmbeddedLoop (𝓡 4) fun θ =>
        (e (c θ) : Manifold.OverEuclidean 4 Z.carrier) := fun hc hce =>
    ⟨fun p q h => hce.1 (e.injective h), fun s => (isRegularAt_overEuclidean_iff hc s).2 (hce.2 s)⟩
  obtain ⟨G, hG, hFG, hGU, hGemb⟩ := exists_isEmbeddedLoop_family_of_continuous
    (by norm_num : 3 < 4) hF (show (-1 : ℝ) < 0 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    (fun p hp => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      rcases not_and_or.1 hp.1 with h | h
      · refine (e.contMDiff.comp (h₀.comp contMDiff_snd)).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually
          (Iio_mem_nhds (not_le.1 h))] with q hq
        exact hlow q.1 hq.le q.2
      · refine (e.contMDiff.comp (h₁.comp contMDiff_snd)).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually
          (Ioi_mem_nhds (not_le.1 h))] with q hq
        exact hhigh q.1 hq.le q.2)
    (fun t ht => by
      rcases not_and_or.1 ht with h | h
      · rw [show (fun θ => F (t, θ)) = fun θ => e (c₀ θ) from funext (hlow t (not_lt.1 h))]
        exact hemb h₀ he₀
      · rw [show (fun θ => F (t, θ)) = fun θ => e (c₁ θ) from funext (hhigh t (not_lt.1 h))]
        exact hemb h₁ he₁)
    (e.toHomeomorph.isOpenMap _ hU) fun p => ⟨_, hHU _, rfl⟩
  let G' : ℝ × Circle → Z.carrier := fun p => e.symm (G (3 * p.1 - 1, p.2))
  have hG' : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡∂ 4) ∞ G' := e.symm.contMDiff.comp (hG.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd))
  have hG'emb : ∀ t, IsEmbeddedLoop (𝓡∂ 4) fun θ => G' (t, θ) := fun t => by
    refine ⟨fun p q h => (hGemb _).1 (e.symm.injective h), fun s => ?_⟩
    rw [← isRegularAt_overEuclidean_iff (c := fun θ => G' (t, θ))
      (hG'.comp (contMDiff_const.prodMk contMDiff_id))]
    have : (fun θ => (e (G' (t, θ)) : Manifold.OverEuclidean 4 Z.carrier)) =
        fun θ => G (3 * t - 1, θ) := funext fun θ => e.apply_symm_apply _
    rw [this]
    exact (hGemb _).2 s
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, -, htrack⟩ := exists_ambientIsotopy_of_family (F := G')
    isOpen_univ hG'.contMDiffOn isCompact_univ Subset.rfl
    (fun t _ => (hG'emb t).1.injOn)
    (fun t _ θ _ => (hG'emb t).injective_mfderiv
      (hG'.comp (contMDiff_const.prodMk contMDiff_id)) θ)
    hU fun t _ θ _ => by
      obtain ⟨z, hz, hze⟩ := hGU (3 * t - 1, θ)
      show e.symm (G _) ∈ U
      rw [← hze]
      exact (e.symm_apply_apply z).symm ▸ hz
  refine ⟨Φ, hΦ, fun θ => ?_⟩
  have h0 : G' (0, θ) = c₀ θ := by
    show e.symm (G (3 * 0 - 1, θ)) = _
    rw [hFG.apply_eq (show (3 * (0 : ℝ) - 1) ∉ Ioo (-1 : ℝ) 2 by norm_num),
      hlow _ (by norm_num), e.symm_apply_apply]
  have h1 : G' (1, θ) = c₁ θ := by
    show e.symm (G (3 * 1 - 1, θ)) = _
    rw [hFG.apply_eq (show (3 * (1 : ℝ) - 1) ∉ Ioo (-1 : ℝ) 2 by norm_num),
      hhigh _ (by norm_num), e.symm_apply_apply]
  rw [← h0, htrack 1 θ trivial, hσ1, h1]

/-- **Homotopic circles are isotopic**, point by point. -/
theorem exists_ambientIsotopy_of_homotopic {c₀ c₁ : C(Circle, Z.carrier)}
    (h₀ : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c₀) (h₁ : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c₁)
    (he₀ : IsEmbeddedLoop (𝓡∂ 4) c₀) (he₁ : IsEmbeddedLoop (𝓡∂ 4) c₁) (hH : c₀.Homotopic c₁) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z univ Φ ∧
      ∀ θ, Φ 1 (c₀ θ) = c₁ θ :=
  hH.elim fun H => exists_ambientIsotopy_of_homotopy h₀ h₁ he₀ he₁ H isOpen_univ fun _ => trivial

end HandleCalculus.Wall
