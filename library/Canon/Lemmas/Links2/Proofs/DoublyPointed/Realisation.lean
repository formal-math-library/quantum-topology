/-
Two systems of circles on a closed surface are a Heegaard diagram of some three-manifold.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Surface.TypeOrientable
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Realisation

/-!
# Heegaard diagrams on abstract surfaces are realised by three-manifolds

On a closed oriented surface of genus `g` let two systems of `g` disjoint smooth circles have
connected complements.  Some closed oriented three-manifold has a Heegaard splitting with this
surface, on which the two systems are the attaching circles of the two handlebodies.

## Main statements

* `Published2.Links.DoublyPointed.exists_isHeegaardDiagram`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DoublyPointed

/-- The circles of a maximal cut system of an embedded surface, which bound a system of product
discs in a piece of a splitting, are attaching circles of this piece. -/
theorem isAttachingCircles_of_boundsDiscSystem {g : ℕ} {F : Canon.ClosedOrientedManifold 2}
    (a : Canon.CutVertex g F.carrier) {M : Type*} [TopologicalSpace M] {H H' : Set M}
    {j : F.carrier → M} (hj : IsEmbedding j) (hjr : range j = H ∩ H')
    (hd : Canon.Floer.Heegaard.BoundsDiscSystem H (H ∩ H') fun i => j '' (a.curve i).range)
    {α : Fin g → Circle → F.carrier} (hα : ∀ i, IsEmbedding (α i))
    (hαr : ∀ i, range (α i) = (a.curve i).range) :
    Manifold3.IsAttachingCircles H H' fun i => j ∘ α i := by
  have hr : ∀ i, range (j ∘ α i) = j '' (a.curve i).range := fun i => by
    rw [range_comp, hαr]
  refine ⟨fun i => hj.comp (hα i), fun i => ?_, fun i i' h => ?_, fun i => ?_, ?_⟩
  · rw [hr, ← hjr]
    exact image_subset_range _ _
  · show Disjoint (range (j ∘ α i)) (range (j ∘ α i'))
    rw [hr, hr]
    exact disjoint_image_of_injective hj.injective (a.isCutSystem.1 h)
  · obtain ⟨D, hD, hDH, hDF, hDb⟩ :=
      Manifold3.exists_disc_of_boundsDiscSystem hd i (hj.comp (hα i)) (hr i)
    exact ⟨D, hD, hDH, fun z => Iff.trans
      ⟨fun h => ⟨hDH (mem_range_self z), h⟩, fun h => h.2⟩ (hDF z), hDb⟩
  · simp only [hr]
    rw [← image_iUnion, ← hjr, ← image_compl_eq_range_sdiff_image hj.injective]
    exact a.isCutSystem.2.image j hj.continuous.continuousOn

/-- The two systems of a pair of maximal cut systems of a surface are the attaching circles of a
Heegaard splitting along an embedded copy of the surface. -/
theorem exists_isHeegaardDiagram_of_cutVertex {g : ℕ} {F : Canon.ClosedOrientedManifold 2}
    [ConnectedSpace F.carrier] (a b : Canon.CutVertex g F.carrier) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier) (j : F.carrier → M.carrier),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧ ∀ α β : Fin g → Circle → F.carrier,
        (∀ i, IsEmbedding (α i)) → (∀ i, IsEmbedding (β i)) →
        (∀ i, range (α i) = (a.curve i).range) → (∀ i, range (β i) = (b.curve i).range) →
        Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ α i) (fun i => j ∘ β i) := by
  obtain ⟨M, ⟨H, m⟩, φ, -, rfl, ⟨e, he⟩, ⟨e', he'⟩⟩ := a.exists_splittingNode b
  have hs := m.isHeegaardSplitting 0
  have hr := m.sideBelow_inter_reverse 0
  have hlow := m.boundsDiscSystem_sideBelow e
  have hhigh := m.boundsDiscSystem_sideBelow_reverse e'
  rw [neg_zero] at hs hr
  let j : F.carrier → M.carrier := fun p => m.collar (φ p, 0)
  have hj : IsEmbedding j := (Continuous.isClosedEmbedding
    (m.isLocalDiffeomorph.contMDiff.continuous.comp (φ.continuous.prodMk continuous_const))
    fun p q h => φ.injective (congrArg Prod.fst (m.injective h))).isEmbedding
  have hjr : range j = m.sideBelow 0 ∩ m.reverse.sideBelow 0 := by
    rw [hr, prod_singleton, image_image, ← φ.surjective.range_eq, ← range_comp]
    rfl
  simp only [he, he', image_image] at hlow hhigh
  exact ⟨M, m.sideBelow 0, m.reverse.sideBelow 0, j, hj, hjr, fun α β hα hβ hαr hβr =>
    Manifold3.isHeegaardDiagram_iff.2 ⟨Bridge.isHeegaardSplitting_ofOther hs,
      isAttachingCircles_of_boundsDiscSystem a hj hjr hlow hα hαr,
      isAttachingCircles_of_boundsDiscSystem b hj (hjr.trans (inter_comm _ _))
        (inter_comm (m.sideBelow 0) _ ▸ hhigh) hβ hβr⟩⟩

/-- A diffeomorphism carries smooth circles to smooth circles, also when the charts of the two
surfaces have different models. -/
theorem isSmoothEmbedding_diffeomorph_comp {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace S'] [T2Space S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S') {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ ∘ c) := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (Φ.contMDiff.comp hc.contMDiff)
    (Φ.injective.comp hc.isEmbedding.injective) fun x => ?_
  rw [mfderiv_comp x (Φ.mdifferentiable (by simp) _) (hc.contMDiff.mdifferentiable (by simp) _),
    ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
    (hc.isImmersion.injective_mfderiv (by simp) _)

/-- **Realisation of Heegaard diagrams.**  On a closed orientable surface `S` of genus `g` let `α`
and `β` be two systems of `g` disjoint smoothly embedded circles, each with connected complement.
There are a closed oriented three-manifold, a Heegaard splitting of it and an embedding of `S` onto
the Heegaard surface which carries `α` and `β` to a Heegaard diagram. -/
theorem exists_isHeegaardDiagram {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) {α β : Fin g → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαc : IsConnected (⋃ i, range (α i))ᶜ)
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β i))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hβc : IsConnected (⋃ i, range (β i))ᶜ) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier) (ι : S → M.carrier),
      IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => ι ∘ α i) (fun i => ι ∘ β i) := by
  obtain ⟨S', _, _, _, ⟨Φ⟩⟩ :=
    Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ) (n := 2) (by simp) (∞ : WithTop ℕ∞) S
  have hS' : Surface.IsOfType S' g 0 0 := hS.of_homeomorph Φ.toHomeomorph
  have : T2Space S' := hS'.t2Space
  -- an orientation of the surface
  have : IsManifold (𝓡 2) 1 S' := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (Surface.standard g) := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id hS'
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡 2) (I' := 𝓡 2)
    (f := fun x => (e x : Surface.standard g)) (continuous_subtype_val.comp e.continuous)
    (fun x y h => e.injective (Subtype.ext h)) ⟨Surface.standardOrientation g⟩
  -- the circles as maximal cut systems
  obtain ⟨T, Ψ, -, hT⟩ := (Surface.ClosedOriented.mk o hS').exists_model_other
  have : ConnectedSpace S' := hS'.connectedSpace
  have : ConnectedSpace T.carrier := Ψ.surjective.connectedSpace Ψ.continuous
  have hd : ∀ {γ : Fin g → Circle → S},
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Pairwise fun i j => Disjoint (range (Φ ∘ γ i)) (range (Φ ∘ γ j)) := fun h i j hij => by
    show Disjoint (range (Φ ∘ _)) (range (Φ ∘ _))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective Φ.injective (h hij)
  have hc : ∀ {γ : Fin g → Circle → S}, IsConnected (⋃ i, range (γ i))ᶜ →
      IsConnected (⋃ i, range (Φ ∘ γ i))ᶜ := fun h => by
    simp only [range_comp, ← image_iUnion]
    exact image_compl_eq (f := Φ) Φ.bijective ▸ h.image Φ Φ.continuous.continuousOn
  obtain ⟨a, ha⟩ := Surface.exists_cutVertex_of_circles hT Ψ
    (fun i => isSmoothEmbedding_diffeomorph_comp Φ (hα i)) (hd hαd) (hc hαc)
  obtain ⟨b, hb⟩ := Surface.exists_cutVertex_of_circles hT Ψ
    (fun i => isSmoothEmbedding_diffeomorph_comp Φ (hβ i)) (hd hβd) (hc hβc)
  obtain ⟨M, H₁, H₂, j, hj, hjr, hM⟩ := exists_isHeegaardDiagram_of_cutVertex a b
  have hΨ : IsEmbedding (Ψ ∘ Φ) := Ψ.toHomeomorph.isEmbedding.comp Φ.toHomeomorph.isEmbedding
  refine ⟨M, H₁, H₂, j ∘ Ψ ∘ Φ, hj.comp hΨ, ?_, hM (fun i => Ψ ∘ Φ ∘ α i) (fun i => Ψ ∘ Φ ∘ β i)
    (fun i => hΨ.comp (hα i).isEmbedding) (fun i => hΨ.comp (hβ i).isEmbedding)
    (fun i => ?_) fun i => ?_⟩
  · rw [← hjr]
    exact (Ψ.surjective.comp Φ.surjective).range_comp j
  · rw [range_comp, ha]
  · rw [range_comp, hb]

end Published2.Links.DoublyPointed

end
