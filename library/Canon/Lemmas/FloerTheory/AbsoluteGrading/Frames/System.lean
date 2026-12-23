/-
The pointed systems of circles of a diagram with analytic data.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Surface.TypeCompact

/-!
# Pointed systems of circles

A pointed system on a Riemann surface of genus `d` consists of `d` disjoint smooth circles, off a
marked point, that together do not separate.  Each of the two families of a diagram with analytic
data is one.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsPointedSystem z a`: the circles `a` form a system pointed at `z`.

## Main results

* `FloerTheory.AbsoluteGrading.isPointedSystem_lower`, `isPointedSystem_upper`: the two families.
-/

open Set Function Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The circles `a` form a system of attaching circles of a surface of genus `d`, pointed at `z`:
they are smoothly embedded, disjoint and off `z`, and their complement is connected. -/
structure IsPointedSystem {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (z : S) {d : ℕ}
    (a : Fin d → Circle → S) : Prop where
  /-- The surface is closed, connected and of genus `d`. -/
  isOfType : Surface.IsOfType S d 0 0
  /-- Each circle is smoothly embedded. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)
  /-- The circles are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (a i)) (range (a j))
  /-- The point is off the circles. -/
  notMem : ∀ i, z ∉ range (a i)
  /-- The circles do not separate. -/
  isConnected_compl : IsConnected (⋃ i, range (a i))ᶜ

namespace IsPointedSystem

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {z : S} {d : ℕ}
  {a : Fin d → Circle → S}

/-- A renumbered system is a system. -/
theorem comp_perm (h : IsPointedSystem z a) (σ : Equiv.Perm (Fin d)) :
    IsPointedSystem z (a ∘ σ) where
  isOfType := h.isOfType
  isSmoothEmbedding i := h.isSmoothEmbedding (σ i)
  disjoint := fun _ _ hij => h.disjoint (σ.injective.ne hij)
  notMem i := h.notMem (σ i)
  isConnected_compl := by
    rw [show (⋃ i, range ((a ∘ σ) i)) = ⋃ i, range (a i) from
      σ.surjective.iUnion_comp fun i => range (a i)]
    exact h.isConnected_compl

/-- The union of the circles is closed. -/
theorem isClosed_iUnion [T2Space S] (h : IsPointedSystem z a) : IsClosed (⋃ i, range (a i)) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed

end IsPointedSystem

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The surface of a diagram has the genus of the splitting. -/
theorem isOfType_surface : Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 := by
  have hC := D.isDiagram.complexStructure
  obtain ⟨eS⟩ := hC.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  simpa using Surface.isOfType_of_homeomorph_standard
    ((hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).trans eS)

/-- Circles of the diagram with one basepoint in each component of their complement form a
system. -/
private theorem isPointedSystem_of_component {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c i))
    (hd : Pairwise fun i j => Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j)))
    (hz : D.inclusion D.basepoint ∉ Manifold3.circleSet fun i => D.inclusion ∘ c i)
    (hcomp : ∀ x ∈ (D.lowerBody ∩ D.upperBody) \
        Manifold3.circleSet fun i => D.inclusion ∘ c i,
      ∃! _i : Fin 1, D.inclusion D.basepoint ∈ connectedComponentIn
        ((D.lowerBody ∩ D.upperBody) \ Manifold3.circleSet fun i => D.inclusion ∘ c i) x) :
    IsPointedSystem D.basepoint c := by
  have hC := D.isDiagram.complexStructure
  have himg := FloerAnalysis.PointedDiagram.image_compl_lifts hC (c := c)
    (γ := fun i => D.inclusion ∘ c i) fun _ _ => rfl
  have hbase : D.inclusion D.basepoint ∈ (D.lowerBody ∩ D.upperBody) \
      Manifold3.circleSet fun i => D.inclusion ∘ c i :=
    ⟨hC.range_eq ▸ mem_range_self _, hz⟩
  refine ⟨isOfType_surface D, fun i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hC
    (c := c i) (fun _ => rfl) (hs i), fun i j hij => ?_, fun i hi => ?_, ?_, ?_⟩
  · have := hd hij
    simp only [range_comp D.inclusion] at this
    exact (disjoint_image_iff hC.isEmbedding.injective).1 this
  · obtain ⟨u, hu⟩ := hi
    exact hz (mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩)
  · rw [← himg] at hbase
    exact (nonempty_of_mem hbase).of_image
  · refine hC.isEmbedding.isInducing.isPreconnected_image.1 ?_
    rw [himg]
    exact (Manifold3.isConnected_of_forall_mem_connectedComponentIn hbase fun x hx =>
      (hcomp x hx).exists.choose_spec).isPreconnected

/-- The lower circles form a system pointed at the basepoint. -/
theorem isPointedSystem_lower : IsPointedSystem D.basepoint D.lower :=
  isPointedSystem_of_component D D.isDiagram.lower_isSmoothEmbedding
    D.isDiagram.isPointed.lower_disjoint
    (fun h => (D.isDiagram.isPointed.basepoint_mem 0).2 (Or.inl h))
    D.isDiagram.isPointed.lower_component

/-- The upper circles form a system pointed at the basepoint. -/
theorem isPointedSystem_upper : IsPointedSystem D.basepoint D.upper :=
  isPointedSystem_of_component D D.isDiagram.upper_isSmoothEmbedding
    D.isDiagram.isPointed.upper_disjoint
    (fun h => (D.isDiagram.isPointed.basepoint_mem 0).2 (Or.inr h))
    D.isDiagram.isPointed.upper_component

end Diagram

end FloerTheory.AbsoluteGrading
