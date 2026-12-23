/-
The two faces of a piece of a trisection split the boundary of its model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.FaceMap
import Canon.Manifold3.HeegaardSplitting

/-!
# The splitting of the boundary of the model by the faces of a piece

The map of the model onto a piece of a trisection of genus `g` pulls the two faces of the piece
back to a smooth Heegaard splitting of genus `g` of the boundary of the model.

## Main results

* `HandleCalculus.IsTrisection.isSmoothHeegaardSplitting_faces`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.IsTrisection

open PieceSplitting Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- **The two faces of a piece, read on the boundary of its model, are a smooth Heegaard
splitting.** -/
theorem isSmoothHeegaardSplitting_faces (h : IsTrisection g k T) {c : Fin 3}
    {f : EuclideanSpace ℝ (Fin 4) → M} (hfs : ContinuousOn f (Trisection.model (k c)))
    (hinj : InjOn f (Trisection.model (k c))) (he : f '' Trisection.model (k c) = T c)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)) :
    IsSmoothHeegaardSplitting g ((f ∘ incl (k := k c)) ⁻¹' T (c + 2))
      ((f ∘ incl (k := k c)) ⁻¹' T (c + 1)) := by
  have hmodel : ∀ x : (boundary (k c)).carrier, incl x ∈ Trisection.model (k c) := fun x =>
    (Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self x)
  have hTc : ∀ x : (boundary (k c)).carrier, f (incl x) ∈ T c := fun x => he ▸ ⟨_, hmodel x, rfl⟩
  have hcc : ∀ c : Fin 3, c + 1 + 2 = c ∧ c + 1 ≠ c ∧ c + 2 ≠ c := by decide
  have hfin : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide
  have hsurf : ∀ x : (boundary (k c)).carrier,
      f (incl x) ∈ T (c + 2) ∧ f (incl x) ∈ T (c + 1) ↔ f (incl x) ∈ ⋂ c', T c' := fun x => by
    refine ⟨fun hx => mem_iInter.2 fun d => ?_, fun hx => ⟨mem_iInter.1 hx _, mem_iInter.1 hx _⟩⟩
    rcases hfin c d with rfl | rfl | rfl
    exacts [hTc x, hx.2, hx.1]
  have key : ∀ j, j ≠ c → ∀ (hh : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U → smoothHandlebody g ⊆ U →
      ContMDiffOn (𝓡 3) (𝓡 4) ∞ hh U →
      (∀ x ∈ smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) hh x)) →
      InjOn hh (smoothHandlebody g) → hh '' smoothHandlebody g = T c ∩ T j →
      hh '' frontier (smoothHandlebody g) = ⋂ c', T c' →
      IsSmoothHandlebody g ((f ∘ incl (k := k c)) ⁻¹' T j) ∧
        frontier ((f ∘ incl (k := k c)) ⁻¹' T j) =
          (f ∘ incl (k := k c)) ⁻¹' ⋂ c', T c' := by
    intro j hj hh U hU hHU hh' himm hhinj himg hfr
    obtain ⟨G, hG, hGi, hGf⟩ :=
      h.exists_faceMap hj hfs hinj he hfl hcorner hU hHU hh' himm hhinj himg
    have hsub : ∀ S ⊆ smoothHandlebody g, hh '' S ⊆ T c →
        (f ∘ incl (k := k c)) ⁻¹' (hh '' S) = G '' S := fun S hS hSc => by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨y, hy, incl_injective (hinj (hmodel _) (hmodel x) ?_)⟩
        rw [hGf y (hS hy)]; exact hxy
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (hGf y (hS hy)).symm⟩
    have hj' : (f ∘ incl (k := k c)) ⁻¹' T j = G '' smoothHandlebody g := by
      rw [← hsub _ subset_rfl (himg ▸ inter_subset_left), himg, preimage_inter]
      exact (inter_eq_right.2 fun x _ => hTc x).symm
    refine ⟨⟨G, hG, hGi, hj'.symm⟩, ?_⟩
    rw [hj', IsSmoothHandlebody.frontier_eq hG hGi, ← frontier_smoothHandlebody, ← hfr,
      hsub _ (isClosed_smoothHandlebody g).frontier_subset
        ((image_mono (isClosed_smoothHandlebody g).frontier_subset).trans
          (himg ▸ inter_subset_left))]
  obtain ⟨h₂, U₂, hU₂, hHU₂, hs₂, hm₂, hi₂, himg₂, hfr₂⟩ := h.inter c
  obtain ⟨h₁, U₁, hU₁, hHU₁, hs₁, hm₁, hi₁, himg₁, hfr₁⟩ := h.inter (c + 1)
  obtain ⟨hA, hAf⟩ := key (c + 2) (hcc c).2.2 h₂ U₂ hU₂ hHU₂ hs₂ hm₂ hi₂
    (himg₂.trans (inter_comm _ _)) hfr₂
  obtain ⟨hB, hBf⟩ := key (c + 1) (hcc c).2.1 h₁ U₁ hU₁ hHU₁ hs₁ hm₁ hi₁
    (by rw [himg₁, (hcc c).1]) hfr₁
  refine ⟨hA, hB, eq_univ_of_forall fun x => ?_, ?_, ?_⟩
  · exact ((h.mem_frontier_model_iff hfs hinj he hfl hcorner (hmodel x)).1
      (range_incl ▸ mem_range_self x)).symm
  · rw [hAf]; ext x; exact hsurf x
  · rw [hBf]; ext x; exact hsurf x

end HandleCalculus.IsTrisection

end
