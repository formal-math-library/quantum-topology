/-
The surfaces between the smoothings of a link.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing

/-!
# The surfaces between the smoothings of a link

Let a link have charts at its crossings, and let the pictures in some of the balls go down by one
while the others stay.  The surface between the two smoothings is a saddle in each of the balls in
which the picture changes, and a product elsewhere.

## Main definitions and results

* `FurtherProofs.SingularCube.edgeSurface`: the surface, over all times.
* `FurtherProofs.SingularCube.IsChartSystem.mem_edgeSurface_iff`: the surface in a chart.
* `FurtherProofs.SingularCube.IsChartSystem.mem_edgeSurface_of_le`,
  `FurtherProofs.SingularCube.IsChartSystem.mem_edgeSurface_of_ge`: it is a product near the ends.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- Up to the time `1/8` the equation of a saddle does not depend on the time. -/
theorem turnEquation_of_le (j : ZMod 3) {t : ℝ} (ht : t ≤ 1 / 8) (q : EuclideanSpace ℝ (Fin 3)) :
    turnEquation j (t, q) = turnEquation j (0, q) :=
  ballEquation_of_le ht _

/-- From the time `7/8` on the saddle is the next picture. -/
theorem turnEquation_of_ge (j : ZMod 3) {t : ℝ} (ht : 7 / 8 ≤ t) (q : EuclideanSpace ℝ (Fin 3)) :
    turnEquation j (t, q) = 0 ↔ turnEquation (j - 1) (0, q) = 0 := by
  have e : Knot.thirdTurn.symm ((Knot.saddleTurn j).symm q) = (Knot.saddleTurn (j - 1)).symm q := by
    apply (Knot.saddleTurn (j - 1)).injective
    rw [← saddleTurn_thirdTurn]
    simp
  refine (ballEquation_of_ge ht _).trans ?_
  rw [e]
  rfl

/-- Outside the ball the saddle consists of the rays. -/
theorem turnEquation_eq_zero_iff_of_one_le (j : ZMod 3) (t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 1 ≤ ‖q‖) : turnEquation j (t, q) = 0 ↔ IsRayPoint q :=
  turnEquation_eq_zero_iff_ray j (x := (t, q)) (by
    show (7 : ℝ) / 8 ≤ ‖q‖ ^ 2
    nlinarith)

variable {n : ℕ} {ι : Type*}

/-- The surface between two smoothings of the link `K`, over all times: in the ball of the chart
`φ i` it is the saddle from the picture `v i` if the picture changes, and the product of that
picture otherwise. -/
def edgeSurface (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (v u : ι → ZMod 3) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (K.carrier \ ⋃ i, φ i '' ball 0 1) ×ˢ univ ∪ ⋃ i, Prod.map (φ i) id ''
    {x | ‖x.1‖ ≤ 1 ∧ turnEquation (v i) (if v i = u i then 0 else x.2, x.1) = 0}

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A smoothing in a chart, by the equation of the saddle at the time `0`. -/
theorem IsChartSystem.mem_smoothing_iff_turnEquation (hφ : IsChartSystem K φ) (v : ι → ZMod 3)
    (i : ι) (q : EuclideanSpace ℝ (Fin 3)) :
    φ i q ∈ smoothing K φ v ↔ turnEquation (v i) (0, q) = 0 :=
  hφ.mem_smoothing_iff v i q

/-- Outside all charts the surface is the product of the link. -/
theorem mem_edgeSurface_iff_of_forall_ne {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i q, φ i q ≠ x)
    (v u : ι → ZMod 3) (t : ℝ) : (x, t) ∈ edgeSurface K φ v u ↔ x ∈ K.carrier := by
  constructor
  · rintro (h | h)
    · exact h.1.1
    · obtain ⟨i, y, -, hy⟩ := mem_iUnion.1 h
      exact absurd (congrArg Prod.fst hy) (hx i y.1)
  · refine fun h => Or.inl ⟨⟨h, fun h1 => ?_⟩, trivial⟩
    obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h1
    exact hx i q hq

/-- Outside all charts a smoothing is the link. -/
theorem mem_smoothing_iff_of_forall_ne {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i q, φ i q ≠ x)
    (v : ι → ZMod 3) : x ∈ smoothing K φ v ↔ x ∈ K.carrier :=
  mem_smoothing_iff_of_notMem v fun h => by
    obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h
    exact hx i q hq

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- **The surface in a chart.** -/
theorem mem_edgeSurface_iff (v u : ι → ZMod 3) (i : ι) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (φ i q, t) ∈ edgeSurface K φ v u ↔
      turnEquation (v i) (if v i = u i then 0 else t, q) = 0 := by
  have hray : 1 ≤ ‖q‖ → (φ i q ∈ K.carrier ↔
      turnEquation (v i) (if v i = u i then 0 else t, q) = 0) := fun hq => by
    rw [(hφ.isCrossingChart i).mem_iff, turnEquation_eq_zero_iff_of_one_le _ _ hq]
    exact turnEquation_eq_zero_iff_of_one_le 2 0 hq
  constructor
  · rintro (⟨⟨h1, h2⟩, -⟩ | h)
    · refine (hray ?_).1 h1
      by_contra h
      exact h2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 (not_le.1 h))⟩)
    · obtain ⟨j, ⟨p, s⟩, hp, hpq⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hφ.eq_of_apply_eq (congrArg Prod.fst hpq)
      obtain rfl : s = t := congrArg Prod.snd hpq
      exact hp.2
  · intro h
    rcases le_or_gt ‖q‖ 1 with hq | hq
    · exact Or.inr (mem_iUnion.2 ⟨i, (q, t), ⟨hq, h⟩, rfl⟩)
    · refine Or.inl ⟨⟨(hray hq.le).2 h, fun h1 => ?_⟩, trivial⟩
      obtain ⟨j, p, hp, hpq⟩ := mem_iUnion.1 h1
      obtain ⟨rfl, rfl⟩ := hφ.eq_of_apply_eq hpq
      exact hq.not_gt (mem_ball_zero_iff.1 hp)

/-- Up to the time `1/8` the surface is the product of the first smoothing. -/
theorem mem_edgeSurface_of_le (v u : ι → ZMod 3) {t : ℝ} (ht : t ≤ 1 / 8)
    (x : EuclideanSpace ℝ (Fin 3)) : (x, t) ∈ edgeSurface K φ v u ↔ x ∈ smoothing K φ v := by
  by_cases hx : ∃ i q, φ i q = x
  · obtain ⟨i, q, rfl⟩ := hx
    rw [hφ.mem_edgeSurface_iff, hφ.mem_smoothing_iff_turnEquation]
    split
    · rfl
    · rw [turnEquation_of_le _ ht]
  · push Not at hx
    rw [mem_edgeSurface_iff_of_forall_ne hx, mem_smoothing_iff_of_forall_ne hx]

/-- From the time `7/8` on the surface is the product of the second smoothing. -/
theorem mem_edgeSurface_of_ge {v u : ι → ZMod 3} (hvu : ∀ i, v i = u i ∨ v i = u i + 1) {t : ℝ}
    (ht : 7 / 8 ≤ t) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, t) ∈ edgeSurface K φ v u ↔ x ∈ smoothing K φ u := by
  by_cases hx : ∃ i q, φ i q = x
  · obtain ⟨i, q, rfl⟩ := hx
    rw [hφ.mem_edgeSurface_iff, hφ.mem_smoothing_iff_turnEquation]
    split
    · rename_i h
      rw [h]
    · rename_i h
      rw [turnEquation_of_ge _ ht, (hvu i).resolve_left h, add_sub_cancel_right]
  · push Not at hx
    rw [mem_edgeSurface_iff_of_forall_ne hx, mem_smoothing_iff_of_forall_ne hx]

/-- Outside the balls in which the picture changes the surface is the product of the first
smoothing. -/
theorem mem_edgeSurface_iff_of_notMem {v u : ι → ZMod 3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, v i ≠ u i → x ∉ φ i '' ball 0 1) (t : ℝ) :
    (x, t) ∈ edgeSurface K φ v u ↔ x ∈ smoothing K φ v := by
  by_cases hx' : ∃ i q, φ i q = x
  · obtain ⟨i, q, rfl⟩ := hx'
    rw [hφ.mem_edgeSurface_iff, hφ.mem_smoothing_iff_turnEquation]
    split
    · rfl
    · rename_i h
      have h1 : 1 ≤ ‖q‖ := not_lt.1 fun h1 => hx i h (mem_image_of_mem _ (mem_ball_zero_iff.2 h1))
      rw [turnEquation_eq_zero_iff_of_one_le _ _ h1, turnEquation_eq_zero_iff_of_one_le _ _ h1]
  · push Not at hx'
    rw [mem_edgeSurface_iff_of_forall_ne hx', mem_smoothing_iff_of_forall_ne hx']

/-- The part of the surface over the unit interval is compact. -/
theorem isCompact_edgeSurface [Finite ι] (v u : ι → ZMod 3) :
    IsCompact (edgeSurface K φ v u ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  have e : edgeSurface K φ v u ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
      (K.carrier \ ⋃ i, φ i '' ball 0 1) ×ˢ Icc 0 1 ∪ ⋃ i, Prod.map (φ i) id ''
        (closedBall 0 1 ×ˢ Icc 0 1 ∩
          {x | turnEquation (v i) (if v i = u i then 0 else x.2, x.1) = 0}) := by
    rw [edgeSurface, union_inter_distrib_right, iUnion_inter]
    congr 1
    · ext x
      simp [and_assoc]
    · refine iUnion_congr fun i => ?_
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, ht⟩
        exact ⟨y, ⟨⟨mem_closedBall_zero_iff.2 hy.1, ht⟩, hy.2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, ⟨mem_closedBall_zero_iff.1 hy.1.1, hy.2⟩, rfl⟩, hy.1.2⟩
  rw [e]
  refine ((K.isCompact_carrier.diff (isOpen_iUnion fun i =>
    (hφ.isCrossingChart i).isOpenMap _ isOpen_ball)).prod isCompact_Icc).union
      (isCompact_iUnion fun i => IsCompact.image ?_ ?_)
  · refine ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (isClosed_eq ((contDiff_turnEquation _).continuous.comp ?_) continuous_const)
    split <;> fun_prop
  · exact (hφ.isCrossingChart i).isOrientedBall.1.continuous.prodMap continuous_id

end IsChartSystem

end FurtherProofs.SingularCube
