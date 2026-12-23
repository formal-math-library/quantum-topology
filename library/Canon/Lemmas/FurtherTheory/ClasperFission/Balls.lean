/-
The balls in which fission cuts the edges of a graph clasper.
-/
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.FurtherTheory.ClasperFission.Arms

/-!
# The balls of the edges

The edge at a slot of a node runs through a ball, the image of `ℝ³` in the chart of the node.

## Main definitions and results

* `FurtherTheory.ClasperFission.slotBall`: the ball at a slot.
* `FurtherTheory.ClasperFission.slotBall_spec`: it is an oriented embedding.
-/

open Set Filter Topology Clasper FiniteTypeFoundations FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {M : Type*} {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The ball around the edge at a slot of a node. -/
def slotBall (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nn × Fin 3) (p : Space) : M :=
  slotBox ends twist χ x (edgeBall (modelToEuclidean.symm p))

theorem edgeBall_mem_stdOverlap (p : ℝ × ℂ) : edgeBall p ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := edgeBall_mem p
  exact ⟨h1, by linarith, by linarith, h4⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}

section

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The ball is an oriented embedding of the space. -/
theorem slotBall_spec (x : Fin nn × Fin 3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (slotBall ends twist χ x) ∧
      Function.Injective (slotBall ends twist χ x) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (slotBall ends twist χ x) := by
  have hpos : ∀ p, PosAt o (slotBox ends twist χ x ∘ edgeBall) p := fun p =>
    (posAt_slotBox h (edgeBall_mem_stdOverlap p)).comp (smoothPosAt_edgeBall p)
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ (slotBall ends twist χ x) := fun q =>
    (hpos _).1.comp q modelToEuclidean.symm.contDiff.contMDiff.contMDiffAt
  have hpres : (Manifold.Orientation.euclidean 3).Preserves o (slotBall ends twist χ x) := by
    intro q
    obtain ⟨p, rfl⟩ := modelToEuclidean.surjective q
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (preserves_modelToEuclidean p) ?_ ((hc _).mdifferentiableAt (by simp))
      (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    have e : slotBall ends twist χ x ∘ modelToEuclidean = slotBox ends twist χ x ∘ edgeBall := by
      funext x
      simp [slotBall]
    rw [e]
    exact (hpos p).2
  refine ⟨fun q => ?_, fun p q e => ?_, hpres⟩
  · obtain ⟨A, hA, -⟩ := hpres q
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hc y) ?_
    have : ⇑(mfderiv (𝓡 3) (𝓡 3) (slotBall ends twist χ x) q) = A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  · rcases eq_or_of_slotBox_eq_slotBox h (edgeBall_mem_stdOverlap _) (edgeBall_mem_stdOverlap _) e
      with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact (modelToEuclidean.symm.injective (injective_edgeBall h1)).symm
    · exact absurd h1 (partner_ne x)

/-- The balls of different edges are disjoint. -/
theorem disjoint_range_slotBall {x y : Fin nn × Fin 3}
    (hxy : (ends (.inr (.inr x))).1 ≠ (ends (.inr (.inr y))).1) :
    Disjoint (range (slotBall ends twist χ x)) (range (slotBall ends twist χ y)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, e⟩
  rcases eq_or_of_slotBox_eq_slotBox h (edgeBall_mem_stdOverlap _) (edgeBall_mem_stdOverlap _)
    e.symm with ⟨rfl, -⟩ | ⟨h1, -⟩
  · exact hxy rfl
  · exact hxy (by rw [← h1, ends_partner])

/-- The ball meets no node. -/
theorem slotBall_notMem_node {x : Fin nn × Fin 3} (p : Space) (v : Fin nn) {q : ℝ × ℂ}
    (hq : q ∈ stdDisc) : slotBall ends twist χ x p ≠ χ (.inr (.inr v)) q := fun e => by
  obtain ⟨-, h1, h2, -⟩ := edgeBall_mem (modelToEuclidean.symm p)
  rcases eq_or_of_slotBox_eq_node h (edgeBall_mem_stdOverlap _) hq e with ⟨-, -, h3⟩ | h3 <;>
    linarith

/-- In the ball the band `fissionBand` is that of the edge. -/
theorem slotBall_mem_edge (x : Fin nn × Fin 3) {p : Space} (hp : p ∈ fissionBand) :
    slotBall ends twist χ x p ∈ edge (ends (.inr (.inr x))).1 := by
  rw [h.2.2.2.2.2.1]
  refine ⟨_, ⟨_, turn_mem_stdBand _ ((edgeBall_mem_stdBand_iff _).2 ?_), rfl⟩, rfl⟩
  rwa [ContinuousLinearEquiv.apply_symm_apply]

variable {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y))
include hy

/-- The ball of an edge between nodes meets no leaf. -/
theorem slotBall_notMem_leaf (p : Space) (l : Fin nl) {q : ℝ × ℂ} (hq : q ∈ leafDomain) :
    slotBall ends twist χ x p ≠ χ (.inl l) q := fun e =>
  Sum.inr_ne_inl (hy.symm.trans (partner_eq_of_slotBox_eq h (edgeBall_mem_stdOverlap _) hq e))

/-- The ball of an edge between nodes meets the clasper in the band `fissionBand`. -/
theorem slotBall_mem_carrier_iff [IsEmpty (Fin nd)] (p : Space) :
    slotBall ends twist χ x p ∈ (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e ↔
      p ∈ fissionBand := by
  constructor
  · have hp : edgeBall (modelToEuclidean.symm p) ∈ stdBand ↔ p ∈ fissionBand := by
      rw [edgeBall_mem_stdBand_iff, ContinuousLinearEquiv.apply_symm_apply]
    rw [← hp]
    rintro (((hm | hm) | hm) | hm)
    · obtain ⟨l, hm⟩ := mem_iUnion.1 hm
      rw [h.2.2.1] at hm
      obtain ⟨q, hq, e⟩ := hm
      exact absurd e.symm (slotBall_notMem_leaf h hy p l (stdAnnulus_subset_leafDomain hq))
    · obtain ⟨d, -⟩ := mem_iUnion.1 hm
      exact isEmptyElim d
    · obtain ⟨v, hm⟩ := mem_iUnion.1 hm
      rw [h.2.2.2.2.1] at hm
      obtain ⟨q, hq, e⟩ := hm
      exact absurd e.symm (slotBall_notMem_node h p v hq)
    · obtain ⟨e, hm⟩ := mem_iUnion.1 hm
      obtain ⟨z, rfl⟩ : ∃ z, (ends z).1 = e := ⟨ends.symm (e, false), by simp⟩
      rw [h.2.2.2.2.2.1] at hm
      obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hm
      have hq' := stdBand_subset_stdOverlap hq
      have hb := turn_mem_stdOverlap (slotTwist ends twist x)
        (edgeBall_mem_stdOverlap (modelToEuclidean.symm p))
      rw [← turn_turn (slotTwist ends twist x) (edgeBall _)]
      refine turn_mem_stdBand _ ?_
      rcases eq_or_of_slotBox_eq h (edgeBall_mem_stdOverlap _) (c := endConstituent z)
        (slotRot_image_stdBand_subset_chartDomain z ⟨q, hq, rfl⟩) e.symm with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [slot_eq_of_slotRot_eq hq' hb h2] at h2
        rwa [← slotRot_injective _ h2]
      · rw [slot_eq_of_slotRot_eq hq' (stdOverlap_stdFlip_mem _ hb) h2] at h2
        rw [← stdFlip_stdFlip _ (turn _ _), ← slotRot_injective _ h2]
        exact stdFlip_mem_stdBand _ hq
  · exact fun hb => .inr (mem_iUnion.2 ⟨_, slotBall_mem_edge h x hb⟩)

/-- The ball of an edge between nodes meets the new leaves at its ends only. -/
theorem eq_or_of_slotBall_eq [IsEmpty (Fin nd)] (p : Space) {z : Fin nn × Fin 3} {q : ℝ × ℂ}
    (hq : q ∈ stdAnnulus ∪ stdBand) (e : slotBall ends twist χ x p = fissionArm ends twist χ z q) :
    (z = x ∧ edgeBall (modelToEuclidean.symm p) = leafChart (ends (.inr (.inr x))).2 q) ∨
      z = y ∧ stdFlip false (edgeBall (modelToEuclidean.symm p)) =
        leafChart (ends (.inr (.inr y))).2 q := by
  rcases partner_cases (ends := ends) z with ⟨l, hz⟩ | ⟨w, hz⟩
  · rw [fissionArm_of_leaf hz] at e
    refine absurd e (slotBall_notMem_leaf h hy p l ?_)
    exact union_subset stdAnnulus_subset_leafDomain
      (stdBand_subset_stdOverlap.trans stdOverlap_subset_leafDomain) hq
  · rw [fissionArm_of_partner hz] at e
    rcases eq_or_of_slotBox_eq_slotBox h (edgeBall_mem_stdOverlap _)
      (leafPlace_subset (leafChart_mem_leafPlace _ hq)).1 e with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨rfl, h2.symm⟩
    · obtain rfl : z = y := Sum.inr_injective (Sum.inr_injective (h1.symm.trans hy))
      exact .inr ⟨rfl, h2.symm⟩

end

end FurtherTheory.ClasperFission

end
