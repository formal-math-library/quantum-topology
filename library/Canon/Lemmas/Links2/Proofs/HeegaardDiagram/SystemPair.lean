import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageSystems

/-!
# Pairs of systems on a placed surface

The proofs place the surface of a pointed diagram in a closed oriented three-manifold, as the
boundary of one side of a Heegaard splitting, and put new systems of circles on it. Two such systems
are the circles of a diagram of the manifold exactly when they form a pointed Heegaard diagram.

## Main results

* `Published2.Links.HeegaardDiagram.isSystemPair_iff`: the pairs of systems.
-/

open Set Topology
open scoped Manifold ContDiff
open FloerAnalysis

namespace Published2.Links.HeegaardDiagram

/-- Let every component of a set contain one of finitely many points, of which there is one. Then
the set is connected. -/
theorem isPreconnected_of_existsUnique {X : Type*} [TopologicalSpace X] {F : Set X} {k : ℕ}
    (hk : k = 1) {w : Fin k → X} (h : ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x) :
    IsPreconnected F := by
  subst hk
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨i, hi, -⟩ := h x hx
  obtain ⟨j, hj, -⟩ := h y hy
  obtain rfl := Subsingleton.elim i j
  refine ⟨connectedComponentIn F x, connectedComponentIn_subset F x,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
  exact mem_connectedComponentIn hy

variable {M : Canon.ClosedOrientedManifold 3} {A : MOV.Stage M}

/-- Circles on a placed surface which are disjoint in the manifold and have one basepoint in every
component of the complement are a system. -/
theorem isSystem_of_component {n : ℕ} {c : Fin n → Circle → A.diagram.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (A.map ∘ c i)) (range (A.map ∘ c j)))
    (hw : ∀ m, A.map (A.diagram.w m) ∉ Manifold3.circleSet fun i => A.map ∘ c i)
    (h : ∀ x ∈ (closure A.side ∩ A.sideᶜ) \ Manifold3.circleSet fun i => A.map ∘ c i,
      ∃! m, (A.map ∘ A.diagram.w) m ∈ connectedComponentIn
        ((closure A.side ∩ A.sideᶜ) \ Manifold3.circleSet fun i => A.map ∘ c i) x) :
    MOV.IsSystem (range A.diagram.w) c := by
  have hmap := A.placed.isEmbedding
  have hS : (closure A.side ∩ A.sideᶜ) \ Manifold3.circleSet (fun i => A.map ∘ c i) =
      A.map '' (⋃ i, range (c i))ᶜ := by
    have : closure A.side ∩ A.sideᶜ = range A.map := by
      rw [A.placed.range_eq, A.isOpen_side.frontier_eq]
      rfl
    rw [this, image_compl_eq_range_sdiff_image hmap.injective, image_iUnion, Manifold3.circleSet]
    simp only [range_comp]
  refine ⟨hc, fun i j hij => ?_, fun i => ?_, ?_⟩
  · have h' : Disjoint (range (A.map ∘ c i)) (range (A.map ∘ c j)) := hd hij
    rw [range_comp, range_comp] at h'
    exact (disjoint_image_iff hmap.injective).1 h'
  · rw [disjoint_right]
    rintro _ ⟨m, rfl⟩ ⟨u, hu⟩
    exact hw m (mem_iUnion.2 ⟨i, u, congrArg A.map hu⟩)
  · rw [← hmap.isInducing.isPreconnected_image, ← hS]
    exact isPreconnected_of_existsUnique A.k_eq_one h

/-- Let the surface of a pointed diagram be placed in a closed oriented three-manifold as a Heegaard
surface. Two families of circles on it are a pair of systems exactly when they are smooth, cross
transversally and form, with the basepoint, a pointed Heegaard diagram on the splitting. -/
theorem isSystemPair_iff (hA : MOV.IsSide A.side)
    {a b : Fin (A.diagram.genus + A.diagram.k - 1) → Circle → A.diagram.Surface} :
    A.IsSystemPair a b ↔
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) ∧
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) ∧
          HeegaardFloer.CurveFamily.Crosses a b ∧
            Manifold3.IsPointedHeegaardDiagram A.diagram.genus A.diagram.k (closure A.side) A.sideᶜ
              (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) (A.map ∘ A.diagram.w) := by
  refine ⟨fun h => ⟨h.lower.isSmoothEmbedding, h.upper.isSmoothEmbedding, h.crosses,
    (h.stage.isComplexHeegaardDiagram hA).isPointed⟩, ?_⟩
  rintro ⟨ha, hb, hab, h⟩
  refine ⟨A.diagram.genus_add_k_sub_one,
    isSystem_of_component ha h.lower_disjoint (fun m hm => (h.basepoint_mem m).2 (.inl hm))
      h.lower_component,
    isSystem_of_component hb h.upper_disjoint (fun m hm => (h.basepoint_mem m).2 (.inr hm))
      h.upper_component, hab, fun i => ?_, fun i => ?_⟩
  · obtain ⟨F, hF, hF₁, -, hFe⟩ := h.lower_bounds i
    exact .of_disc (h.lower_isEmbedding i) (range_comp _ _) hF.continuous
      (fun z => hF₁ (mem_range_self z)) hFe
  · obtain ⟨F, hF, hF₂, -, hFe⟩ := h.upper_bounds i
    exact .of_disc (h.upper_isEmbedding i) (range_comp _ _) hF.continuous
      (fun z => hF₂ (mem_range_self z)) hFe

end Published2.Links.HeegaardDiagram
