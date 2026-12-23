/-
Diagrams placed away from a dual knot are placed in the manifold of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic

/-!
# Placed diagrams seen in the manifold of the knot

Off the knot and its dual the surgered manifold is that of the knot.  So a surface which bounds a
set away from the tube of the dual knot bounds one in both manifolds, and only the discs of the
upper circles have to be found in the other one.

## Main results

* `FurtherProofs.ContactClass.closure_image_toBase`: closures of sets off the tube.
* `FurtherProofs.ContactClass.isPlaced_toBase`: diagrams placed in the manifold of the knot.
-/

open Set Filter Function Topology HeegaardFloer FloerAnalysis Canon
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {V : Set X₀.carrier}

/-- A point off the closed tube is off the dual knot. -/
theorem notMem_range_of_notMem_closedTube {y : X₀.carrier} (hy : y ∉ E.tube.closedTube) :
    y ∉ range (E.knot 0) := by
  rintro ⟨t, rfl⟩
  exact hy (E.tube.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, E.tube.core 0 t⟩)

/-- The identification keeps the closures of sets away from the tube of the dual knot. -/
theorem closure_image_toBase (hV : Disjoint E.tube.closedTube (closure V)) :
    closure (E.toBase '' V) = E.toBase '' closure V := by
  have hoff : ∀ y ∈ closure V, y ∉ range (E.knot 0) := fun y hy =>
    notMem_range_of_notMem_closedTube fun h => disjoint_left.1 hV h hy
  have hcont : ContinuousOn E.toBase (closure V) := fun y hy =>
    (E.isLocalDiffeomorphAt_toBase (hoff y hy)).contMDiffAt.continuousAt.continuousWithinAt
  refine subset_antisymm (closure_minimal (image_mono subset_closure) ?_) hcont.image_closure
  exact (isClosed_closure.isCompact.image_of_continuousOn hcont).isClosed

/-- The identification keeps the frontiers of sets away from the tube of the dual knot. -/
theorem frontier_image_toBase (hV : Disjoint E.tube.closedTube (closure V)) :
    frontier (E.toBase '' V) = E.toBase '' frontier V := by
  have hoff : ∀ y ∈ closure V, y ∉ range (E.knot 0) := fun y hy =>
    notMem_range_of_notMem_closedTube fun h => disjoint_left.1 hV h hy
  rw [frontier, frontier, closure_image_toBase hV, image_sdiff E.toBase.injective]
  congr 1
  ext z
  obtain ⟨y, rfl⟩ := E.toBase.surjective z
  rw [E.toBase.injective.mem_set_image, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  constructor <;> intro h
  · have hy := subset_closure (E.toBase.injective.mem_set_image.1 (mem_of_mem_nhds h))
    rwa [← (E.isLocalDiffeomorphAt_toBase (hoff y hy)).map_nhds_eq', mem_map,
      preimage_image_eq _ E.toBase.injective] at h
  · have hy := subset_closure (mem_of_mem_nhds h)
    rwa [← (E.isLocalDiffeomorphAt_toBase (hoff y hy)).map_nhds_eq', mem_map,
      preimage_image_eq _ E.toBase.injective]

/-- **Diagrams placed away from the dual knot are placed in the manifold of the knot**, when the
third family bounds discs there. -/
theorem isPlaced_toBase {D : MultiDiagram 3} {e : D.Surface → X₀.carrier}
    (h : MOV.IsPlaced (M := (reversed X₀).toClosed) (D.pair 0 1 (by decide)) ∅ V e)
    (hV : Disjoint E.tube.closedTube (closure V))
    (h2 : ∀ i, MOV.BoundsDiscIn (E.toBase '' V)ᶜ (E.toBase ∘ e ∘ D.curve 2 i)) :
    MOV.IsPlaced (M := (reversed X).toClosed) (D.pair 0 2 (by decide)) ∅ (E.toBase '' V)
      (E.toBase ∘ e) := by
  have hoff : ∀ y ∈ closure V, y ∉ range (E.knot 0) := fun y hy =>
    notMem_range_of_notMem_closedTube fun h => disjoint_left.1 hV h hy
  have hmem : ∀ x, e x ∈ closure V := fun x =>
    frontier_subset_closure (h.range_eq.subset (mem_range_self x))
  have hE : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E.toBase (e x) := fun x =>
    E.isLocalDiffeomorphAt_toBase (hoff _ (hmem x))
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) E.toBase (e x) := fun x =>
    (hE x).contMDiffAt.mdifferentiableAt (by simp)
  have he : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) e x := fun x =>
    h.contMDiff.mdifferentiable (by simp) x
  have hbij : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) E.toBase (e x)) := fun x =>
    bijective_differential (hE x) (by simp)
  have hde : ∀ x (v : ℂ), differential 𝓘(ℝ, ℂ) (𝓡 3) (E.toBase ∘ e) x v =
      differential (𝓡 3) (𝓡 3) E.toBase (e x) (differential 𝓘(ℝ, ℂ) (𝓡 3) e x v) := fun x v => by
    rw [differential_comp (hd _) (he x)]; rfl
  have hcont : Continuous (E.toBase ∘ e) := continuous_iff_continuousAt.2 fun x =>
    (hE x).contMDiffAt.continuousAt.comp h.isEmbedding.continuous.continuousAt
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  refine ⟨(hcont.isClosedEmbedding
      (E.toBase.injective.comp h.isEmbedding.injective)).isEmbedding,
    fun x => (hE x).contMDiffAt.comp x (h.contMDiff x), fun x => ?_, ?_, ?_, fun i => ?_,
    fun i => ?_⟩
  · rw [mfderiv_comp x (hd _) (he x)]
    exact (hbij x).1.comp (h.injective_mfderiv x)
  · rw [range_comp, h.range_eq, frontier_image_toBase hV]
  · rintro x v ⟨g, hg, hside, hpos⟩
    obtain ⟨v₀, rfl⟩ := (hbij x).2 v
    have hcomp := differential_comp (f := E.toBase) (g := g) (x := e x) hg (hd x)
    have hframe := h.oriented x v₀ ⟨g ∘ E.toBase, hg.comp (e x) (hd x), ?_, ?_⟩
    · obtain ⟨hfin, hpres'⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
        (E.preservesAt_toBase (e x) (hoff _ (hmem x))).neg_neg
      have := (hpres' _).1 hframe
      refine (Eq.mp (congrArg (IsPositiveFrame _) ?_) this)
      funext i
      simp only [frameMap, hde, Fin.cast_cast]
      generalize (Fin.cast finrank_euclideanSpace_fin i : Fin 3) = j
      fin_cases j <;> rfl
    · filter_upwards [(hE x).contMDiffAt.continuousAt.eventually hside] with y hy
      rw [E.toBase.injective.mem_set_image] at hy
      exact hy
    · rw [hcomp]
      exact hpos
  · obtain ⟨F, hF, hFc⟩ := h.lower_null i
    have hF' : ∀ ζ, F ζ ∈ closure V := fun ζ => (hF (mem_range_self ζ)).1
    refine ⟨⟨E.toBase ∘ F, continuous_iff_continuousAt.2 fun ζ =>
      (E.isLocalDiffeomorphAt_toBase (hoff _ (hF' ζ))).contMDiffAt.continuousAt.comp
        F.continuous.continuousAt⟩, ?_, fun ζ u hu => congrArg E.toBase (hFc ζ u hu)⟩
    rw [sdiff_empty, closure_image_toBase hV]
    exact range_subset_iff.2 fun ζ => mem_image_of_mem _ (hF' ζ)
  · obtain ⟨F, hF, hFc⟩ := h2 i
    exact ⟨F, by rwa [sdiff_empty], hFc⟩

end FurtherProofs.ContactClass

end
