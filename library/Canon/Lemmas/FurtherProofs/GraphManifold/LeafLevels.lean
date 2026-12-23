/-
Leaf planes along a short transversal, and chains of near points in them.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLocal

/-!
# Levels

The leaves near a point of a foliated three-manifold meet a short transversal through this point.  A
leaf plane is determined by its base point, and a chain of near points in it by the first point and
by the images of the others up to a small error.

## Main results

* `IsCoorientation.exists_levels`: a short transversal.
* `IsLeafPlane.exists_map`: two universal covers of the same leaf.
* `isNear_of_chain`: two chains with close images are near if they are so at the beginning.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-- Near points are mapped to near points. -/
theorem IsNear.map {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z] [PseudoMetricSpace Y]
    {p : X → Y} {q : Z → Y} {r : ℝ} {a b : X} (h : IsNear p r a b) {e : X → Z} (he : Continuous e)
    (hq : ∀ z, q (e z) = p z) : IsNear q r (e a) (e b) :=
  let ⟨δ, hδ⟩ := h
  ⟨δ.map he, fun s t => by simpa [hq] using hδ s t⟩

/-- Two chains of near points with close images are near if they are so at the beginning. -/
theorem isNear_of_chain {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {p : X → Y}
    {s ω : ℝ} (hω : ∀ a b, IsNear p (3 * s) a b → dist (p a) (p b) < ω → IsNear p s a b) {m : ℕ}
    {x y : ℕ → X} (hx : ∀ i < m, IsNear p s (x i) (x (i + 1)))
    (hy : ∀ i < m, IsNear p s (y i) (y (i + 1))) (hxy : ∀ i ≤ m, dist (p (x i)) (p (y i)) < ω)
    (h : IsNear p s (x 0) (y 0)) : ∀ i ≤ m, IsNear p s (x i) (y i)
  | 0, _ => h
  | i + 1, hi => hω _ _ ((((hx i hi).symm.trans
      (isNear_of_chain hω hx hy hxy h i (Nat.le_of_succ_le hi))).trans (hy i hi)).mono
        (by linarith)) (hxy _ hi)

section

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y} {p q : ℂ → Y}

/-- Two universal covers of the same leaf. -/
theorem IsLeafPlane.exists_map (hp : IsLeafPlane F p) (hq : IsLeafPlane F q) {a b : ℂ}
    (h : q b = p a) : ∃ e : C(ℂ, ℂ), e a = b ∧ ∀ z, q (e z) = p z := by
  obtain ⟨e, ⟨he, h⟩, -⟩ := IsCoveringMap.existsUnique_continuousMap_lifts hq
    ⟨fun z => Leafwise.of F (p z), hp.continuous_of⟩ a b (congrArg (Leafwise.of F) h)
  exact ⟨e, he, fun z => (Leafwise.of F).injective (congrFun h z)⟩

end

/-- **Levels.**  Through every point passes a short transversal that meets the leaves nearby. -/
theorem IsCoorientation.exists_levels {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y}
    {S : Set (HeightChart Y)} (hS : IsCoorientation F S) (y : Y) :
    ∃ κ : ℝ → Y, Continuous κ ∧ κ 0 = y ∧
      ∀ θ > 0, ∀ᶠ z in 𝓝 y, ∃ h, |h| < θ ∧ IsLeafNear F θ z (κ h) := by
  obtain ⟨β, hβ, ⟨⟨v, c⟩, rfl⟩, -⟩ := hS.exists_isBox y univ_mem
  refine ⟨fun h => β (v, c + h), hβ.isOpenEmbedding.continuous.comp (by fun_prop), by simp,
    fun θ hθ => ?_⟩
  obtain ⟨κ, hκ, hκβ⟩ := Metric.mem_nhds_iff.1
    (hβ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (β (v, c)) (half_pos hθ)))
  filter_upwards [hβ.isOpenEmbedding.isOpenMap.image_mem_nhds
    (Metric.ball_mem_nhds (v, c) (lt_min hκ hθ))] with z ⟨⟨w, a⟩, hw, hz⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hw
  refine ⟨a - c, hw.2.2, ?_⟩
  rw [add_sub_cancel, ← hz]
  have hP : Continuous fun x => Leafwise.of F (β (x, a)) := Leafwise.continuous_of_comp_iff.2
    ⟨hβ.isOpenEmbedding.continuous.comp (by fun_prop),
      (hβ.isLeafMap_iff hS (by fun_prop)).2 fun _ => .of_forall fun _ => rfl⟩
  refine ⟨(Path.segment w v).map hP, fun s t => ?_⟩
  have key : ∀ t : I, dist (β (Path.segment w v t, a)) (β (v, c)) < θ / 2 := fun t => by
    refine hκβ ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(convex_ball v κ).lineMap_mem hw.1.1 (Metric.mem_ball_self hκ) t.2, hw.2.1⟩
  have := dist_triangle_right (β (Path.segment w v s, a)) (β (Path.segment w v t, a)) (β (v, c))
  exact this.trans_lt (by linarith [key s, key t])

end FurtherProofs.GraphManifold
