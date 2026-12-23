/-
The tuples of the tori of the model of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.OuterRegion

/-!
# Tuples on the edges

A tuple of a torus of the model has one point on a circle of the punctured torus and its other
points are old points outside the coordinate disc.  So it has no point in the neck, one point on
the side of the torus of every circle of the neck, and its sum is the point of the torus.

## Main definitions

* `FurtherProofs.NeckTriangles.IsEdgeTuple`: such a tuple.

## Main results

* `FurtherProofs.NeckTriangles.isEdgeTuple_of_mem_torus`: the tuples of a torus.
* `FurtherProofs.NeckTriangles.IsEdgeTuple.torusSum_mem`: the sum.
* `FurtherProofs.NeckTriangles.IsEdgeTuple.notMem_neckBand`,
  `FurtherProofs.NeckTriangles.IsEdgeTuple.countP_innerSide`: the points.
* `FurtherProofs.NeckTriangles.IsEdgeTuple.isOuterNeckTuple`: it is an outer tuple.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}

/-- A tuple of the model with one point in the part `E` of the punctured torus and old points
outside the coordinate disc. -/
def IsEdgeTuple (c c₀ : BoundaryCoordinates X 1) (E : Set AngleTorus)
    (y : SymmetricProductSpace (ModelSurface c) (d + 1)) : Prop :=
  ∃ e ∈ E, e ∈ (newMap c).source ∧ ∃ s : Multiset X,
    (∀ a ∈ s, a ∈ (oldMap c).source ∧ a ∉ (c₀.coord 0).source) ∧
    points y = newMap c e ::ₘ s.map (oldMap c)

variable {c₀ c : BoundaryCoordinates X 1} {E : Set AngleTorus}

/-- The tuples of a torus of the model. -/
theorem isEdgeTuple_of_mem_torus {a : Fin (d + 1) → Set (ModelSurface c)}
    (hnew : a (Fin.last d) ⊆ newMap c '' (E ∩ (newMap c).source))
    (hold : ∀ i : Fin d, a i.castSucc ⊆ oldMap c '' ((oldMap c).source \ (c₀.coord 0).source))
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} (hy : y ∈ torus a) :
    IsEdgeTuple c c₀ E y := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨e, he, hpe⟩ := hnew (hp (Fin.last d))
  choose b hb hpb using fun i : Fin d => hold i (hp i.castSucc)
  refine ⟨e, he.1, he.2, Finset.univ.val.map b, fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨(hb i).1, (hb i).2⟩
  · rw [points_mk, ← Fin.univ_val_map, Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons,
      hpe, Finset.map_val, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun i _ => (hpb i).symm

variable {B t : ℝ} {β : ℂ → ℝ} {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
  (h : IsEdgeTuple c c₀ E y) (hC : IsNeckCoordinate c₀ B t c β)
include h hC

/-- **No point is in the neck.** -/
theorem IsEdgeTuple.notMem_neckBand {a b : ℝ} (ha : 4 * t ^ 20 ≤ a) {p : ModelSurface c}
    (hp : p ∈ points y) : p ∉ neckBand c c₀ a b := by
  obtain ⟨e, -, he, s, hs, hy⟩ := h
  rintro ⟨x, ⟨hx, hx₀, hlo, -⟩, rfl⟩
  rw [hy, Multiset.mem_cons, Multiset.mem_map] at hp
  rcases hp with hp | ⟨q, hq, hqx⟩
  · have := (hC.shrunk.norm_lt_of_mem_newMap_target hx (hp ▸ (newMap c).map_source he)).2
    exact ha.not_gt (hlo.trans_le this.le)
  · exact (hs q hq).2 ((oldMap c).injOn (hs q hq).1 hx hqx ▸ hx₀)

/-- **One point is inside** every circle of the neck. -/
theorem IsEdgeTuple.countP_innerSide {ρ : ℝ} (hρ : 4 * t ^ 20 ≤ ρ)
    [DecidablePred (· ∈ innerSide c c₀ ρ)] :
    (points y).countP (· ∈ innerSide c c₀ ρ) = 1 := by
  obtain ⟨e, -, he, s, hs, hy⟩ := h
  have hin : newMap c e ∈ innerSide c c₀ ρ := Or.inl ((newMap c).map_source he)
  rw [hy, Multiset.countP_cons_of_pos _ hin, Nat.add_eq_right, Multiset.countP_eq_zero]
  intro p hp hpi
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
  exact (hs x hx).2 ((hC.shrunk.oldMap_mem_innerSide_iff hρ (hs x hx).1).1 hpi).1

/-- **The sum** is the point of the torus. -/
theorem IsEdgeTuple.torusSum_mem :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ E := by
  obtain ⟨e, heE, he, s, hs, hy⟩ := h
  set π := pinchMap c (neckFunction c₀ β (t ^ 20)) with hπ
  have hval : ∀ g : AngleTorus → Circle,
      g torusCenter * ((points y).map fun p => g (π p) / g torusCenter).prod = g e := by
    intro g
    rw [hy, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_eq_one fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      rw [hπ, hC.shrunk.pinchMap_eq_center hC.cutoff hC.four_mul_le (hs x hx).1
        fun h => absurd h (hs x hx).2, div_self'], mul_one, mul_div_cancel, hπ,
      pinchMap_newMap c _ he]
  have hsum : torusSum π y = e := Prod.ext (hval fun q => q.1) (hval fun q => q.2)
  rwa [hsum]

/-- It is an outer tuple when the part of the torus is near the cross. -/
theorem IsEdgeTuple.isOuterNeckTuple [CompactSpace X] [Nonempty X] (hE : E ⊆ crossNbhd (1 / 2))
    {r : ℝ} : IsOuterNeckTuple c c₀ β t r y := by
  classical
  refine ⟨(mem_splitChart_target_iff _ _ _).2 ⟨fun p hp => ?_, ?_⟩, hE (h.torusSum_mem hC),
    fun p hp => h.notMem_neckBand hC ?_ hp⟩
  · obtain ⟨e, -, he, s, hs, hy⟩ := h
    rw [hy, Multiset.mem_cons, Multiset.mem_map] at hp
    rcases hp with rfl | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl ((newMap c).map_source he))
    · refine Or.inl ((outerPiece c c₀ (t ^ 3)).map_source
        ((hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube ?_).2 fun h => (hs x hx).2 h.1))
      exact hC.radii.2.2.2.2.trans_le (by norm_num)
  · convert h.countP_innerSide hC hC.four_mul_le_cube
  · linarith [hC.four_mul_le, hC.radii.2.2.1, pow_pos hC.pos 5]

end FurtherProofs.NeckTriangles

end
