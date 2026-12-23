/-
Parametrised levels with matched tubes give diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Cap.Caps
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Matched
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Steps

/-!
# Rigidity of handle decompositions

Parametrisations of the levels of two field nodes which match the closed tubes extend over the low
parts, the handles of index two and the high parts to a diffeomorphism.  One tube may be matched
only up to an isotopy in the level above the others.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.exists_diffeomorph_of_matched`: all tubes matched.
* `HandleCalculus.Cerf.IsFieldNode.exists_diffeomorph_of_twist`: one tube matched above the others.
* `HandleCalculus.IsCutParam.nonempty`: a parametrisation of the level of a node is not empty.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  {j : Y → M} {j' : Y → M'} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {N : Node M} {f' : M' → ℝ} {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'}
  {N' : Node M'}

/-- A parametrisation of the level of a node of a field of a Morse function is not empty. -/
theorem IsCutParam.nonempty (o : Manifold.Orientation (𝓡 4) M) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N) (hj : IsCutParam X φ N.cut j) :
    Nonempty Y := by
  obtain ⟨k, g, hg, hgi, hgim⟩ := Trisect.exists_model_image_of_isFlowCut o.toOther hf hX
    hN.isLinearZero hN.isFlowCut hN.neg_iff
  obtain ⟨e⟩ := hj.nonempty_homeomorph_frontier hg hgi hgim
  obtain ⟨q, hq⟩ : (frontier (Trisection.model k)).Nonempty :=
    nonempty_frontier_iff.2 ⟨(Model.interior_model_nonempty k).mono interior_subset,
      (Model.isCompact_model k).ne_univ⟩
  exact ⟨e ⟨q, hq⟩⟩

/-- A map below the high parts which continues the map of the levels gives a diffeomorphism. -/
theorem exists_diffeomorph_of_continues (hLP : BoundaryMapsExtend)
    (o : Manifold.Orientation (𝓡 4) M) (o' : Manifold.Orientation (𝓡 4) M')
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N)
    (hf' : IsMorseFunction (𝓡 4) f') (hX' : IsPseudoGradient f' X') (hN' : IsFieldNode X' φ' N')
    (hj : IsCutParam X φ N.cut j) (hj' : IsCutParam X' φ' N'.cut j')
    (H : ∀ F, IsProductMap φ N.cut φ' N'.cut F → (∀ y, F (j y) = j' y) →
      ∃ (b : M → ℝ) (b' : M' → ℝ) (F₁ : M → M'), IsFlowCut X b ∧ IsFlowCut X' b' ∧
        (∀ p k, IsLinearZero X p k → (b p < 0 ↔ k ≤ 2)) ∧
        (∀ p k, IsLinearZero X' p k → (b' p < 0 ↔ k ≤ 2)) ∧
        IsProductMap φ b φ' b' F₁ ∧ ∀ x, N.cut x ≤ 0 → b x < 0 ∧ F₁ x = F x) :
    ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', G '' N.low = N'.low ∧ ∀ y, G (j y) = j' y := by
  obtain ⟨F, hF, hFj⟩ := exists_isProductMap_low hLP o o' hf hX hN hf' hX' hN' hj hj'
  obtain ⟨b, b', F₁, hb, hb', hneg, hneg', hF₁, hFF⟩ := H F hF hFj
  obtain ⟨G, hG⟩ := exists_diffeomorph_of_isProductMap hLP o o' hf hX hN.isFlow hN.isLinearZero hb
    hneg hf' hX' hN'.isFlow hN'.isLinearZero hb' hneg' hF₁
  have hGF : ∀ x, N.cut x ≤ 0 → G x = F x := fun x hx =>
    (hG x (hFF x hx).1.le).trans (hFF x hx).2
  refine ⟨G, Subset.antisymm ?_ fun x' hx' => ?_, fun y => ?_⟩
  · rintro _ ⟨x, hx : N.cut x < 0, rfl⟩
    rw [hGF x hx.le]
    refine lt_of_le_of_ne (show N'.cut (F x) ≤ 0 from
      hF.image_lower.subset (mem_image_of_mem F hx.le)) fun h => ?_
    obtain ⟨z, hz, e⟩ := hF.image_level.symm.subset h
    exact hx.ne (hF.injOn (le_of_eq hz) hx.le e ▸ hz)
  · obtain ⟨x, hx, e⟩ := hF.image_lower.symm.subset (show N'.cut x' ≤ 0 from le_of_lt hx')
    refine ⟨x, (show N.cut x ≤ 0 from hx).lt_of_ne fun h => ?_, (hGF x hx).trans e⟩
    exact (show N'.cut x' < 0 from hx').ne (e ▸ hF.image_level.subset (mem_image_of_mem F h))
  · rw [hGF _ (hj.apply_eq y).le, hFj]

/-- **Matched tubes give a diffeomorphism.** -/
theorem Cerf.IsFieldNode.exists_diffeomorph_of_matched (hLP : BoundaryMapsExtend)
    (o : Manifold.Orientation (𝓡 4) M) (o' : Manifold.Orientation (𝓡 4) M')
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N)
    (hf' : IsMorseFunction (𝓡 4) f') (hX' : IsPseudoGradient f' X') (hN' : IsFieldNode X' φ' N')
    (hj : IsCutParam X φ N.cut j) (hj' : IsCutParam X' φ' N'.cut j')
    (h : AreTubesMatched j j' N N') :
    ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', G '' N.low = N'.low ∧ ∀ y, G (j y) = j' y := by
  obtain ⟨e, he⟩ := h
  refine exists_diffeomorph_of_continues hLP o o' hf hX hN hf' hX' hN' hj hj' fun F hF hFj =>
    hN.exists_productMap_two hf hX hf' hX' hN' hF e fun i => ?_
  obtain ⟨a, ε, σ, hε, hσ, h⟩ := he i
  refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
  obtain ⟨y, hy, hy'⟩ := h s w hw
  rw [← hy, hFj, hy']

/-- **Tubes matched but for one**, and that one matched above the others, give a diffeomorphism. -/
theorem Cerf.IsFieldNode.exists_diffeomorph_of_twist (hLP : BoundaryMapsExtend)
    (o : Manifold.Orientation (𝓡 4) M) (o' : Manifold.Orientation (𝓡 4) M')
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N)
    (hf' : IsMorseFunction (𝓡 4) f') (hX' : IsPseudoGradient f' X') (hN' : IsFieldNode X' φ' N')
    (hj : IsCutParam X φ N.cut j) (hj' : IsCutParam X' φ' N'.cut j')
    (e : Fin N.count ≃ Fin N'.count) (i : Fin N.count)
    (hm : ∀ k, k ≠ i → ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧
      (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → ∃ y, j y = N.tube k (a + ε * s, σ w) ∧ j' y = N'.tube (e k) (s, w))
    {a ε : ℝ} {σ : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1) (hσ : σ = id ∨ σ = starRingEnd ℂ)
    {T : ℝ × ℂ → M} (hT : ∀ p, N.cut (T p) = 0)
    (hjT : ∀ s w, ‖w‖ ≤ 1 → ∃ y, j y = T (s, w) ∧ j' y = N'.tube (e i) (s, w))
    (hiso : ∀ b, IsFlowCut X b → (∀ p k, IsLinearZero X p k → (b p < 0 ↔
        k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p))) →
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
        (∀ p : ℝ × ℂ, N.tube i (a + ε * p.1, σ (shrinkDisc l p.2)) ∈ IsFlowCut.crossed φ b ∧
          T (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b) ∧
        AreIsotopicTubes {x | b x = 0}
          (fun _ : Fin 1 => fun p =>
            crossPoint φ b (N.tube i (a + ε * p.1, σ (shrinkDisc l p.2))))
          (fun _ : Fin 1 => fun p => crossPoint φ b (T (p.1, shrinkDisc l p.2)))) :
    ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', G '' N.low = N'.low ∧ ∀ y, G (j y) = j' y := by
  refine exists_diffeomorph_of_continues hLP o o' hf hX hN hf' hX' hN' hj hj' fun F hF hFj =>
    hN.exists_productMap_twist hf hX hf' hX' hN' hF e i (fun k hk => ?_) hε hσ hT
      (fun s w hw => ?_) hiso
  · obtain ⟨a, ε, σ, hε, hσ, h⟩ := hm k hk
    refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
    obtain ⟨y, hy, hy'⟩ := h s w hw
    rw [← hy, hFj, hy']
  · obtain ⟨y, hy, hy'⟩ := hjT s w hw
    rw [← hy, hFj, hy']

end HandleCalculus

end
