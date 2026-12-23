/-
Tamed structures and discs over an edge of the cube.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Edge.Sections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Discs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedPath

/-!
# Discs over an edge

The structures over an edge of the cube are tamed, and the discs between points over the edge stay
there.

## Main results

* `SymplecticKhovanov.isTamedStructure_edgePath`: the structures are tamed.
* `SymplecticKhovanov.IsResolved.exists_disc_edge`: the discs.
-/

open Function Set Metric HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × (Fin (n + 1) → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))} {k : Fin (n + 1)}

/-- **The structures over an edge are tamed.** -/
theorem isTamedStructure_edgePath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : M → E} {s : ℝ} (hs : s ≠ 0) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) {C : Set M}
    (hA : IsSheared (fun _ => J) O A)
    (hAt : IsTamedStructure (planesEmbedding s (n + 1) ι) (C ×ˢ univ) A) (ζ : Fin (n + 1) → ℂ) :
    IsTamedStructure (planesEmbedding s 1 ι) (C ×ˢ univ) (edgePath A ζ k) where
  isAlmostComplexPath :=
    (isSheared_edgePath hA ζ (O' := univ) fun _ _ => mem_univ _).isAlmostComplexPath
  pos t ht p v hv := by
    have h1 : ∀ v w, inducedForm (planesEmbedding s (n + 1) ι) (edgeInclusion ζ k p)
        ((edgeSplitting d k).inl v) ((edgeSplitting d k).inl w) =
          inducedForm (planesEmbedding s 1 ι) p v w := fun v w => by
      obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d 1).surjective v
      obtain ⟨⟨b, u⟩, rfl⟩ := (joinEquiv d 1).surjective w
      rw [edgeSplitting_inl, edgeSplitting_inl, inducedForm_planesEmbedding hs hι,
        inducedForm_planesEmbedding hs hι, Fintype.sum_eq_single k fun l hl => by simp [hl]]
      simp [edgeInclusion]
    obtain ⟨-, -, -, h2⟩ := exists_edgePath_eq hA ζ ht p
    have h3 := hAt.pos t ht (edgeInclusion ζ k p) ((edgeSplitting d k).inl v) fun h => hv (by
      rw [← (edgeSplitting d k).fst_inl v, h, map_zero])
    rw [h2] at h3
    exact h3.trans_eq (h1 _ _)
  eq_complexStructure t ht p hp := by
    have h1 := hAt.eq_complexStructure t ht (edgeInclusion ζ k p) fun h => hp ⟨h.1, mem_univ _⟩
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (edgeSplitting d k).fst (DFunLike.congr_fun h1 _)).trans ?_
    exact (congrArg (edgeSplitting d k).fst ((edgeSplitting d k).inl_smul_I v).symm).trans
      ((edgeSplitting d k).fst_inl _)

variable {L₀ : Set M} {L : (Fin (n + 1) → Bool) → Set M} {V : Set (M × (Fin (n + 1) → ℂ))}
  {S : Fin (n + 1) → Bool} {p q : M × (Fin 1 → ℂ)}

/-- **The discs between points over an edge** stay there. -/
theorem IsResolved.exists_disc_edge (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) O A) {u : C(closedBall (0 : ℂ) 1, M × (Fin (n + 1) → ℂ))}
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V) A
      (edgeInclusion (vertex S) k p) (edgeInclusion (vertex S) k q) u) :
    ∃ w, IsDiscBetween (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V S k)
      (edgePath A (vertex S) k) p q w ∧ (edgeInclusion (vertex S) k).comp w = u := by
  have h1 : ∀ l, l ≠ k → ∀ z, (u z).2 l = vertex S l := fun l hl z => by
    have h := (hV.re_sub_im_le hA hu l).2 (by simp [edgeInclusion, hl]) z
    simpa [edgeInclusion, hl] using h
  obtain ⟨w, rfl⟩ : ∃ w : C(closedBall (0 : ℂ) 1, M × (Fin 1 → ℂ)),
      (edgeInclusion (vertex S) k).comp w = u := by
    refine ⟨⟨fun z => edgeProjection k (u z), ?_⟩, ContinuousMap.ext fun z =>
      Prod.ext rfl (funext fun l => ?_)⟩
    · exact (contMDiff_edgeProjection (d := d)).continuous.comp u.continuous
    · by_cases hl : l = k
      · subst hl
        simp [edgeInclusion, edgeProjection]
      · simp [edgeInclusion, hl, h1 l hl]
  have hj : LeftInverse (edgeProjection k) (edgeInclusion (M := M) (vertex S) k) :=
    edgeProjection_edgeInclusion (vertex S)
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · exact ⟨edgeInclusion_mem_lines_iff.1 hu.left_mem.1, edgeInclusion_mem_shift_iff.1 hu.left_mem.2⟩
  · exact ⟨edgeInclusion_mem_lines_iff.1 hu.right_mem.1,
      edgeInclusion_mem_shift_iff.1 hu.right_mem.2⟩
  · have h2 := (isWhitneyDisk_comp_iff hj.injective).1 hu.isWhitneyDisk
    exact ⟨h2.1, h2.2.1, fun z hz hz' => edgeInclusion_mem_lines_iff.1 (h2.2.2.1 z hz hz'),
      fun z hz hz' => edgeInclusion_mem_shift_iff.1 (h2.2.2.2 z hz hz')⟩
  · exact (intertwinesPaths_edge hA _).isHolomorphicDisk_of_comp (contMDiff_edgeInclusion _)
      contMDiff_edgeProjection hj hu.isHolomorphicDisk

end SymplecticKhovanov
