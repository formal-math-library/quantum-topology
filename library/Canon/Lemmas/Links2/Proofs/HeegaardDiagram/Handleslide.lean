import Canon.Bridge.Proofs.Heegaard.PantsMap
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmoothPants
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Other.Proofs.Floer.Heegaard.Moves

/-!
# Handleslides

In a handleslide one circle of a family on a surface is replaced by a circle that bounds, together
with it and with another circle of the family, a pair of pants. The proofs allow every subset that
is homeomorphic to a disc with two holes; the official handleslides ask for a smooth pair of pants,
the image of a disc with two holes under a smooth embedding of a neighbourhood.

## Main results

* `Published2.Links.HeegaardDiagram.isSmoothHandleslide_iff`: on a compact connected Riemann surface
  the two notions agree for families of smoothly embedded circles, up to the numbering.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardDiagram

/-- The boundary of the standard disc with two holes consists of three circles. -/
private theorem image_manifoldBoundary_discWithHoles :
    Subtype.val '' Canon.manifoldBoundary 2 (Manifold3.discWithHoles 2) =
      sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4) := by
  rw [Canon.image_manifoldBoundary_eq_frontier (n := 2) Complex.finrank_real_complex
    (Manifold3.isClosed_discWithHoles 2), Manifold3.frontier_discWithHoles]
  ext z
  have h1 := norm_sub_norm_le z 1
  have h2 := norm_sub_norm_le 1 z
  rw [norm_sub_rev 1 z] at h2
  simp only [norm_one] at h1 h2
  simp only [FloerAnalysis.mem_discWithHoles_two, mem_ofPred_eq, mem_union,
    mem_sphere_iff_norm, sub_zero, Nat.cast_ofNat]
  constructor
  · rintro ⟨-, h | ⟨k, hk, h⟩⟩
    · exact Or.inl (Or.inl (by linarith))
    · interval_cases k
      · exact Or.inl (Or.inr (by simpa using h))
      · exact Or.inr (by simpa using h)
  · rintro ((h | h) | h)
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inl (by linarith)⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr ⟨0, by norm_num, by simpa using h⟩⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr ⟨1, by norm_num, by simpa using h⟩⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] {m k : ℕ}

/-- **Handleslides.** On a compact connected Riemann surface let `γ` and `γ'` be families of
smoothly embedded circles. The second comes from the first by a handleslide over a smooth pair of
pants that avoids the points `w` exactly if, in some numbering of the second family, it comes from
the first by a handleslide over a topological pair of pants that avoids them. -/
theorem isSmoothHandleslide_iff (w : Fin k → X) {γ γ' : Fin m → Circle → X}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hγ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i)) :
    FloerAnalysis.IsSmoothHandleslide (range w) γ γ' ↔
      ∃ σ : Equiv.Perm (Fin m), Canon.Floer.Heegaard.CurveSystem.IsCircleSlide w
        (fun i => range (γ i)) fun i => range (γ' (σ i)) := by
  have hcon : ∀ {c : Circle → X}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsConnected (range c) := fun hc => isConnected_range hc.isEmbedding.continuous
  constructor
  · rintro ⟨σ, i, j, hij, hσ, U, P, hU, hUP, hP, hPs, -, hw, hother, hset⟩
    have : CompactSpace (Manifold3.discWithHoles 2) :=
      isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
    let ψ : Manifold3.discWithHoles 2 ≃ₜ P '' Manifold3.discWithHoles 2 :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn P _ (hP.mono hUP))
        ((hPs.continuousOn.mono hUP).domRestrict.subtype_mk _)
    refine ⟨σ, i, j, hij, hσ, P '' Manifold3.discWithHoles 2, ?_, ?_, hw, hother, hcon (hγ i),
      hcon (hγ j), hcon (hγ' _)⟩
    · obtain ⟨F, hF⟩ := Bridge.exists_planeHomeomorph_discWithHoles 2
      exact ⟨ψ.symm.trans (F.subtype fun z => (hF z).symm)⟩
    · have h := congrArg sUnion hset
      simp only [sUnion_insert, sUnion_singleton, ← union_assoc] at h
      rw [← h, ← image_union, ← image_union, ← image_manifoldBoundary_discWithHoles,
        ← Canon.image_manifoldBoundary (n := 2) ψ, image_image, image_image]
      rfl
  · rintro ⟨σ, i, j, hij, hσ, P, ⟨φ⟩, hbd, hw, hother, hi, hj, hj'⟩
    obtain ⟨Q, hQ, hQr, hset⟩ := Bridge.exists_pantsMap IsEmbedding.id φ hbd hi hj hj'
    simp only [image_id] at hQr hset
    have hex : ∀ s ∈ ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set X)),
        ∃ c : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ s = range c := by
      rintro s (rfl | rfl | rfl)
      exacts [⟨_, hγ i, rfl⟩, ⟨_, hγ j, rfl⟩, ⟨_, hγ' _, rfl⟩]
    obtain ⟨c₀, hc₀, h₀⟩ := hex _ (hset ▸ mem_insert _ _)
    obtain ⟨c₁, hc₁, h₁⟩ := hex _ (hset ▸ mem_insert_of_mem _ (mem_insert _ _))
    obtain ⟨c₂, hc₂, h₂⟩ :=
      hex _ (hset ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType X
    obtain ⟨U, R, hU, hUR, hR, hRs, hRd, e₀, e₁, e₂, hRQ⟩ :=
      FloerAnalysis.MOV.exists_smoothPants hg hQ (c := ![c₀, c₁, c₂])
        (by intro l; fin_cases l <;> assumption) h₀ h₁ h₂
    refine ⟨σ, i, j, hij, hσ, U, R, hU, hUR, hR, hRs, hRd, hw.mono_left (hQr ▸ hRQ),
      fun l hl hl' => (hother l hl hl').mono_left (hQr ▸ hRQ), ?_⟩
    rw [e₀, e₁, e₂, ← hset, h₀, h₁, h₂]
    rfl

end Published2.Links.HeegaardDiagram
