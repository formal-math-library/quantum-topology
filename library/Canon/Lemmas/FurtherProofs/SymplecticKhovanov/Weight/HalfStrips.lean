/-
The ends of solutions on half strips with values in a compact set.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FloerAnalysis.TRI.HalfStripEnd

/-!
# Ends in a compact set

A solution on a half strip with values in a compact set, bounded derivatives and finite Dirichlet
integral converges at the end to a common point of the two boundary sets.

## Main results

* `SeidelSmith.exists_end_of_mem`: the end.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ K : Set X} {e : X → W}

/-- **The end of a half strip in a compact set.** -/
theorem exists_end_of_mem (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsCompact K)
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → X} (hg : IsStripSolution T₀ T₁ J D g) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {R : ℝ} (hD : Icc (0 : ℝ) 1 ×ˢ halfLine σ R ⊆ D)
    (hgK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, g z ∈ K)
    (hgC : ∀ k : ℕ, ∃ C, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      ‖iteratedFDerivWithin ℝ k (e ∘ g) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C)
    (hfin : dirichletIntegral (e ∘ g) (halfLine σ R) ≠ ⊤) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (g z)) (e q) < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hf : ContDiffOn ℝ ∞ (e ∘ g) (S ∩ D) := hg.contDiffOn_embedding T.contMDiff
  have hmem {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R) : z ∈ S ∩ D :=
    ⟨⟨hz.1, mem_univ _⟩, hD hz⟩
  have hshift {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ (R + 1)) :
      S ∩ closedBall z 1 ⊆ Icc (0 : ℝ) 1 ×ˢ halfLine σ R := fun w hw => by
    have h1 := abs_le.1 ((le_max_right _ _).trans (Prod.dist_eq.symm.trans_le hw.2))
    have h2 : R + 1 ≤ σ * z.2 := hz.2
    refine ⟨hw.1.1, ?_⟩
    change R ≤ σ * w.2
    rcases hσ with rfl | rfl <;> linarith [h1.1, h1.2]
  have hself {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ (R + 1)) :
      z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R :=
    hshift hz ⟨⟨hz.1, mem_univ _⟩, mem_closedBall_self zero_le_one⟩
  have hlt {t : ℝ} (ht : R + 1 < σ * t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R := hself ⟨hs, ht.le⟩
  have hcl (z : ℝ × ℝ) : Convex ℝ (S ∩ closedBall z 1) :=
    ((convex_Icc _ _).prod convex_univ).inter (convex_closedBall _ _)
  obtain ⟨C₁, hC₁⟩ := hgC 1
  obtain ⟨C₂, hC₂⟩ := hgC 2
  have hgrad : DifferentiableOn ℝ (fderivWithin ℝ (e ∘ g) S) (S ∩ D) :=
    (((hf.of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).fderivWithin
      (hu.inter hg.isOpen) (m := 1) (by norm_num)).differentiableOn one_ne_zero).congr
      fun z hz => (fderivWithin_inter (hg.isOpen.mem_nhds hz.2)).symm
  have hlip {z w : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ (R + 1))
      (hw : w ∈ S ∩ closedBall z 1) :
      |‖fderivWithin ℝ (e ∘ g) S w‖ - ‖fderivWithin ℝ (e ∘ g) S z‖| ≤ C₂ * dist w z := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [dist_eq_norm]
    refine (hcl z).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderivWithin ℝ (e ∘ g) S)
      (f' := fderivWithin ℝ (fderivWithin ℝ (e ∘ g) S) S) (fun y hy => ?_) (fun y hy => ?_)
      ⟨⟨hz.1, mem_univ _⟩, mem_closedBall_self zero_le_one⟩ hw
    · have h := hmem (hshift hz hy)
      exact ((differentiableWithinAt_inter (hg.isOpen.mem_nhds h.2)).1
        (hgrad y h)).hasFDerivWithinAt.mono inter_subset_left
    · rw [← norm_iteratedFDerivWithin_one _ (hu y hy.1),
        norm_iteratedFDerivWithin_fderivWithin hu hy.1]
      exact hC₂ y (hshift hz hy)
  have hec := T.isClosedEmbedding.continuous
  have hQ : e '' (T₀ ∩ K) ∩ e '' T₁ ⊆ e '' (T₀ ∩ T₁) := by
    rw [← image_inter T.isClosedEmbedding.injective]
    exact image_mono (inter_subset_inter_left _ inter_subset_left)
  have hdiff : DifferentiableOn ℝ (e ∘ g) (Icc (0 : ℝ) 1 ×ˢ {x | R + 1 < σ * x}) :=
    fun z hz => by
      have hz' := hlt hz.2 hz.1
      refine (hf.differentiableOn (by simp) z (hmem hz')).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset self_mem_nhdsWithin fun p hp => hmem (hlt hp.2 hp.1)
  have hmono : dirichletIntegral (e ∘ g) (halfLine σ (R + 1)) ≠ ⊤ :=
    ((lintegral_mono_set (prod_mono subset_rfl fun t ht =>
      (hself (z := (0, t)) ⟨by simp, ht⟩).2)).trans_lt hfin.lt_top).ne
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_end_of_finite_energy (R := R + 1) (M := C₁) (K := C₂)
    (δ := 1) hσ ((hK.inter_left T.isClosed_zero).image hec)
    (T.isClosedEmbedding.isClosedMap _ T.isClosed_one) ((T.finite_inter.image e).subset hQ)
    hdiff (hgrad.continuousOn.norm.mono fun z hz => hmem (hself hz))
    (fun z hz => by
      rw [← norm_iteratedFDerivWithin_one _ (hu z ⟨hz.1, mem_univ _⟩)]
      exact hC₁ z (hself hz)) one_pos (fun z hz w hw => hlip hz hw) hmono
    (fun t ht => ⟨_, ⟨hg.edge_zero t (hmem (hlt ht (by simp))).2, hgK _ (hlt ht (by simp))⟩, rfl⟩)
    fun t ht => ⟨_, hg.edge_one t (hmem (hlt ht (by simp))).2, rfl⟩
  obtain ⟨q', hq', rfl⟩ := hQ hq
  exact ⟨q', hq', hlim⟩

end SeidelSmith
