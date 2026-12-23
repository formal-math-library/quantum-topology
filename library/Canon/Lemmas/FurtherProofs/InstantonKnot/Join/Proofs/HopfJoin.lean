/-
Hopf maps which are constant along the collars extend to the join.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Hopf maps on the join

A Hopf map on `Y` which does not change along the collars, and is there the same map without zeros
for both copies of the surface, extends to the join of the cylinder.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_isHopfMap`: the Hopf map of the join.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [TopologicalSpace Z]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- A Hopf map which does not change along the collars extends to the join. -/
theorem IsCylinderJoin.exists_isHopfMap (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) {ψ : Y → ℂ × ℂ} (hψ : Orbifold.IsHopfMap (𝓡 3) ψ)
    {p : S → ℂ × ℂ} (hp : ∀ s x, ψ (u (.inl s, x)) = p s ∧ ψ (u (.inr s, x)) = p s)
    (h0 : ∀ s, (p s).1 ≠ 0 ∧ (p s).2 ≠ 0) :
    ∃ φ : Z → ℂ × ℂ, Orbifold.IsHopfMap (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ∧
      (∀ q ∈ i.source, φ (i q) = ψ q.2) ∧ ∀ s w, w ≠ 0 → φ (r (s, w)) = p s := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.exists_map hΨ hψ.contMDiff fun s x _ => hp s x
  have h3 (s : S) (w : ℂ) (hw : w ≠ 0) : φ (r (s, w)) = p s := by
    rcases lt_trichotomy ‖w‖ 1 with h4 | h4 | h4
    · rw [h.apply_eq_inr s w hw h4, h1 _ (hΨ.mem_source h hw h4.ne)]
      exact (hp s _).2
    · refine h2 s w hw ?_
      rw [((fold_mem_slit_iff hw).2 h4).1, abs_zero]
      exact (Real.exp_pos _).le
    · rw [h.apply_eq_inl s w h4, h1 _ (hΨ.mem_source h hw h4.ne')]
      exact (hp s _).1
  have key (z : Z) : (∃ q ∈ i.source, i q = z) ∨ ∃ s, φ z = p s := by
    by_cases hz : z ∈ i.target
    · exact .inl ⟨_, i.map_target hz, i.right_inv hz⟩
    · obtain ⟨⟨s, w⟩, hw : ‖w‖ = 1, rfl⟩ := h.compl_target.subset hz
      exact .inr ⟨s, h3 s w (norm_pos_iff.1 (hw ▸ one_pos))⟩
  -- simple zeros
  have hs (j : ℂ × ℂ →L[ℝ] ℂ) (hj : ∀ y, j (ψ y) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => j (ψ y)) y)) (hjp : ∀ s, j (p s) ≠ 0) (z : Z)
      (hz : j (φ z) = 0) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun z => j (φ z)) z) := by
    obtain ⟨q, hq, rfl⟩ | ⟨s, hs⟩ := key z
    · have h4 : (fun x => j (φ (i x))) =ᶠ[𝓝 q] fun x => j (ψ x.2) :=
        Filter.eventuallyEq_of_mem (i.open_source.mem_nhds hq) fun x hx => congrArg j (h1 x hx)
      have h5 := mfderiv_comp q ((j.contDiff.contMDiff.comp hφ).mdifferentiableAt (x := i q)
        (by simp)) ((h.contMDiffOn_left.contMDiffAt (i.open_source.mem_nhds hq)).mdifferentiableAt
          (by simp))
      have h6 := mfderiv_comp q ((j.contDiff.contMDiff.comp hψ.contMDiff).mdifferentiableAt
        (x := q.2) (by simp)) (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
      rw [mfderiv_snd] at h6
      intro w
      obtain ⟨t, ht⟩ := hj q.2 (by rwa [← h1 q hq]) w
      refine ⟨mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) i q (0, t), ?_⟩
      exact ((congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q →L[ℝ] ℂ => L (0, t))
        (h5.symm.trans (h4.mfderiv_eq.trans h6)))).trans ht
    · exact (hjp s (hs ▸ hz)).elim
  refine ⟨φ, ⟨hφ, fun z => ?_, fun {z} hz => ?_, fun {z} hz => ?_⟩, h1, h3⟩
  · obtain ⟨q, hq, rfl⟩ | ⟨s, hs⟩ := key z
    · rw [h1 q hq]
      exact hψ.ne_zero _
    · rw [hs]
      exact fun h4 => (h0 s).1 (congrArg Prod.fst h4)
  · exact hs (.fst ℝ ℂ ℂ) (fun y => hψ.surjective_fst) (fun s => (h0 s).1) z hz
  · exact hs (.snd ℝ ℂ ℂ) (fun y => hψ.surjective_snd) (fun s => (h0 s).2) z hz

end FurtherProofs.InstantonKnot.Join
