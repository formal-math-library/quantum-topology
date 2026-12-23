/-
Joined vertices of decorated spheres.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Attach
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Vertices

/-!
# Joined vertices

When some vertices of a decorated sphere are joined to one hub, the edges between them remain as
pairs of ends at this hub, and the walls act on it.

## Main results

* `FurtherNotions.RTDefect.mem_ends_of_joinSteps`: the ends at the hub of some joined vertices.
* `FurtherNotions.RTDefect.isActed_of_isVertexHub`: the walls act on it.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- The two ends of an edge have opposite signs. -/
theorem endSign_swap {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {x : ℕ × ℕ} (h : x.1 ≠ x.2) :
    endSign S x.swap = -endSign S x := by
  rw [endSign, endSign, Prod.fst_swap, Prod.snd_swap, Finset.pair_comm,
    shuffleSign_singleton_swap h, mul_neg]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}
  [LeftRigidCategory (regionProduct E I).carrier]

/-- The ends at the hub of a vertex in their order. -/
theorem IsVertexHub.exists_star {v : ℕ} {F : WallHub P E I} (h : IsVertexHub S I v F) :
    ∃ star, IsStar S v star ∧ (F.ends : Cycle (ℕ × ℕ)) = (star.map fun u => (v, u) : List _) := by
  have key {F G : WallHub P E I} (h : F.IsTurned (regionProduct E I).twist G) :
      (F.ends : Cycle (ℕ × ℕ)) = G.ends :=
    congrArg Hub.cycle (Quotient.sound (s := Hub.turnedSetoid _ _ _) h)
  cases h with
  | region h hs hF => exact ⟨_, hs, key hF⟩
  | positive h hs hF => exact ⟨_, hs, key hF⟩
  | negative h hs hF => exact ⟨_, hs, (key hF).trans (by simp [Hub.dual, actionHub])⟩

/-- The ends at the hub of a vertex are those of its edges. -/
theorem IsVertexHub.mem_ends {v : ℕ} {F : WallHub P E I} (h : IsVertexHub S I v F) :
    F.ends.Nodup ∧ ∀ x, x ∈ F.ends ↔ v = x.1 ∧ x.1 ≠ x.2 ∧ {x.1, x.2} ∈ S.faces := by
  obtain ⟨star, hs, h⟩ := h.exists_star
  have hr := Cycle.coe_eq_coe.1 h
  exact ⟨hr.nodup_iff.2 (hs.1.map (Prod.mk_right_injective v)), fun x =>
    hr.mem_iff.trans hs.mem_map⟩

variable {U : Finset ℕ} {F : ℕ → WallHub P E I} (hF : ∀ v ∈ U, IsVertexHub S I v (F v))
  {H : WallHub P E I} (hH : Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
    (U.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H})
include hF hH

/-- The ends at the hub of some joined vertices are those of their edges. -/
theorem mem_ends_of_joinSteps :
    H.ends.Nodup ∧ ∀ x, x ∈ H.ends ↔ x.1 ∈ U ∧ x.1 ≠ x.2 ∧ {x.1, x.2} ∈ S.faces := by
  have h := Hub.bind_cycle_eq hH
  rw [Multiset.bind_map, Multiset.singleton_bind] at h
  have h : U.val.bind (fun v => ((F v).ends : Multiset (ℕ × ℕ))) = H.ends := h
  refine ⟨?_, fun x => ?_⟩
  · rw [← Multiset.coe_nodup, ← h, Multiset.nodup_bind]
    exact ⟨fun v hv => (hF v hv).mem_ends.1, U.nodup.pairwise fun v hv w hw hvw =>
      Multiset.disjoint_left.2 fun hx hx' => hvw
        ((((hF v hv).mem_ends.2 _).1 hx).1.trans (((hF w hw).mem_ends.2 _).1 hx').1.symm)⟩
  · rw [← Multiset.mem_coe, ← h, Multiset.mem_bind]
    constructor
    · rintro ⟨v, hv, hx⟩
      obtain ⟨rfl, h⟩ := ((hF v hv).mem_ends.2 x).1 hx
      exact ⟨hv, h⟩
    · exact fun hx => ⟨x.1, hx.1, ((hF _ hx.1).mem_ends.2 x).2 ⟨rfl, hx.2⟩⟩

/-- The walls act on the hub of some joined vertices. -/
theorem isActed_of_isVertexHub (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) :
    letI : ∀ w : WallAmong P I, MonObj (w.mon E).X := fun w => (w.mon E).mon
    H.IsActed (endSign S) fun x w => S.label {x.1, x.2} = some ⟨2, w.1⟩ := by
  let : ∀ w : WallAmong P I, MonObj (w.mon E).X := fun w => (w.mon E).mon
  refine Hub.isActed_of_joinSteps (regionProduct E I).isTwist ?_ (fun G hG => ?_) hH
    (Multiset.mem_singleton_self _)
  · rw [Hub.bind_cycle_eq hH, Multiset.singleton_bind]
    exact (mem_ends_of_joinSteps hF hH).1
  · obtain ⟨v, hv, h⟩ := Multiset.mem_map.1 hG
    exact ((hF v hv).isActed hS).of_isTurned (regionProduct E I).isTwist (Quotient.exact h)

end FurtherNotions.RTDefect

end
