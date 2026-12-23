/-
Flat links over systems of curves which join the same ends are isotopic.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Matched
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.MatchedClasses
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PushedBands

/-!
# Isotopies of flat links at level zero

In a region round the surface of a banded graph two flat links whose centre lines run in the
surface and join the same ends of strands in every cell are isotopic.

## Main results

* `FurtherTheorems.GraphLikeBasis.eqvGen_of_isPaired`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {N : Set (F × ℝ)} {k n m n' m' : ℕ} {ξ : Fin k → ℝ → F × ℝ} {b : Fin n → ℝ × ℝ → F}
  {a : Fin m → ℝ × ℝ → F} {b' : Fin n' → ℝ × ℝ → F} {a' : Fin m' → ℝ × ℝ → F}

/-- The framed points of a link of a region lie in the region. -/
theorem framed_mem (hξ : G.IsPointCable colour ξ)
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ξ i t ∈ N := by
  obtain ⟨-, -, -, -, -, -, hmem, hend, hall⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, hj⟩ := hall i
  obtain ⟨i₀, i₁, hii⟩ := hend j
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases hj with hj | hj
  · obtain rfl : i₀ = i := centre_injective hξ (by
      have h1 := (hii 0 h0).1
      rw [neg_zero] at h1
      exact congrArg Prod.fst (h1.symm.trans hj))
    have h2 := (hii (-t) hn).1
    rw [neg_neg] at h2
    exact h2 ▸ (hmem j (0, -t) ⟨⟨le_rfl, zero_le_one⟩, hn⟩).1
  · obtain rfl : i₁ = i := centre_injective hξ (congrArg Prod.fst ((hii 0 h0).2.symm.trans hj))
    exact (hii t ht).2 ▸ (hmem j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩).1

/-- **A flat link of the thickened surface is one of the region.** -/
theorem IsLevelRegion.isRelLinkParam (hN : IsLevelRegion G N) (hξ : G.IsPointCable colour ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ N) (h : IsFlatParam G ξ b a) :
    IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)) := by
  have hends := flat_arc_ends h hξ
  have hin := fun j => (flat_arc_facts h j).2.2.2
  obtain ⟨hb, hbN, ha, himm, hinj, hba, -, hend, hall⟩ := h
  refine ⟨hb, fun i s t ht => hN.mem _ (mem_interior_of_prod (hbN i s t ht)), ha, himm, hinj, hba,
    fun j p hp => ?_, hend, hall⟩
  by_cases he : p.1 = 0 ∨ p.1 = 1
  · obtain ⟨d, c, y, hc, hy, hd⟩ := hends j p.1 he
    have h3 : a j p = G.strip d (endCoord c 0, y p.2) := by
      rw [show endCoord c 0 = if c then (1 : ℝ) else 0 by cases c <;> simp [endCoord]]
      exact hd p.2 hp.2
    have h4 : (a j p, (0 : ℝ)) ∉ interior N := fun h4 => by
      have h5 := (hN.tip (d, c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩) _
        (hy p.2 hp.2)).self_of_nhds
      rw [← hd p.2 hp.2] at h5
      exact end_notMem_interior hc (hy p.2 hp.2) (h3 ▸ h5 h4)
    have h5 : (a j p, (0 : ℝ)) ∈ N := by
      obtain ⟨i₀, i₁, hii⟩ := hend j
      rcases he with he | he
      · have h6 : (a j p, (0 : ℝ)) = ξ i₀ (-p.2) :=
          (congrArg (fun q => (a j q, (0 : ℝ))) (show p = (0, p.2) from Prod.ext he rfl)).trans
            (hii p.2 hp.2).1
        exact h6 ▸ hξN i₀ _ ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
      · have h6 : (a j p, (0 : ℝ)) = ξ i₁ p.2 :=
          (congrArg (fun q => (a j q, (0 : ℝ))) (show p = (1, p.2) from Prod.ext he rfl)).trans
            (hii p.2 hp.2).2
        exact h6 ▸ hξN i₁ _ hp.2
    exact ⟨h5, iff_of_true (.inl ⟨subset_closure h5, h4⟩) he⟩
  · obtain ⟨hne0, hne1⟩ := not_or.1 he
    obtain ⟨h1, h2⟩ := mem_diff_regionBoundary_iff (I := (𝓡 2).prod 𝓘(ℝ, ℝ)).2
      ⟨hN.mem _ (mem_interior_of_prod (hin j p.1
        ⟨hp.1.1.lt_of_ne (Ne.symm hne0), hp.1.2.lt_of_ne hne1⟩ p.2 hp.2)),
        BoundarylessManifold.isInteriorPoint⟩
    exact ⟨h1, iff_of_false h2 he⟩

/-- **Flat links over systems of curves which join the same ends are isotopic.** -/
theorem eqvGen_of_isPaired (o : Manifold.Orientation (𝓡 2) F) {U : Set ℂ} (e : F ≃ₜ U)
    (hN : IsLevelRegion G N) (hξ : G.IsPointCable colour ξ)
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))
    (h' : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b' i q, 0))
      (fun j q => (a' j q, 0)))
    (hP : coreSet b a ⊆ G.pointSurface) (hP' : coreSet b' a' ⊆ G.pointSurface)
    (hC : IsPaired G colour (coreSet b a) (coreSet b' a')) :
    Relation.EqvGen (Directed.RelBandIsotopic ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ)
      (bandSet (fun i q => (b i q, (0 : ℝ))) ∪ arcSet fun j q => (a j q, (0 : ℝ)))
      (bandSet (fun i q => (b' i q, (0 : ℝ))) ∪ arcSet fun j q => (a' j q, (0 : ℝ))) := by
  obtain ⟨b₁, a₁, f₁, i₁, p₁⟩ := exists_pushed e hN hξ h hP hC.left
  obtain ⟨b₂, a₂, f₂, i₂, p₂⟩ := exists_pushed e hN hξ h' hP' hC.right
  obtain ⟨β₁, β₂, α₂, g₁, e₁, g₂, e₂, e₃, hends, harc, hloop⟩ :=
    exists_matched_walks hξ f₁ f₂ (p₂ _ (p₁ _ hC).symm).symm
  obtain ⟨σ, β, α, hσ, hS, hβ0, hβ1, hα0, hα1⟩ := exists_shadowFamily_of_matched o hξ g₁ g₂
    (fun j => ⟨hends j, harc j⟩) fun i => by
      obtain ⟨M, t, cell, -, k₁, k₂, k₃, k₄, k₅⟩ := hloop i
      exact ⟨M, t, cell, k₁, k₂, k₃, k₄, k₅⟩
  have hξN := fun i t ht => framed_mem hξ h (i := i) (t := t) ht
  obtain ⟨q₀, s₀⟩ := isRelLinkParam_flip g₁ (σ := fun _ => 1) (fun _ => .inl rfl)
    (α := fun j q => (α 0 j q, (0 : ℝ))) fun j p hp => by simp only [hα0 j p hp]
  obtain ⟨q₁, s₁⟩ := isRelLinkParam_flip g₂ hσ (α := fun j q => (α 1 j q, (0 : ℝ)))
    fun j p hp => by simp only [hα1 j p hp]
  simp only [one_mul, Prod.mk.eta] at q₀ s₀
  have q₀' : IsFlatParam G ξ (β 0) (α 0) := by simpa only [IsFlatParam, hβ0] using q₀
  have q₁' : IsFlatParam G ξ (β 1) (α 1) := by simpa only [IsFlatParam, hβ1] using q₁
  have key := eqvGen_of_shadowFamily hS q₀' hN.mem (hN.isRelLinkParam hξ hξN q₀')
    (hN.isRelLinkParam hξ hξN q₁')
  simp only [hβ0, hβ1] at key
  rw [s₀, s₁, e₁, e₂, e₃] at key
  exact ((Relation.EqvGen.rel _ _ i₁).trans _ _ _ key).trans _ _ _ (Relation.EqvGen.rel _ _ i₂).symm

end FurtherTheorems.GraphLikeBasis
