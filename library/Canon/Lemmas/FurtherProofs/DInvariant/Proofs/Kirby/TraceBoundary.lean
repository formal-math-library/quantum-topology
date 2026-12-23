import Canon.Lemmas.Kirby.Trace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The pieces of the trace and of its boundary

Further properties of `Kirby.Trace` and `Kirby.Trace.surgeredSphere`:

* `FurtherProofs.DInvariant.Kirby.Trace.connectedSpace`: the trace is connected.
* `FurtherProofs.DInvariant.isPreconnected_of_finite_closed_cover`: a general lemma: if a
  preconnected space is covered by a closed set `E` and finitely many pairwise disjoint closed sets,
  each meeting `E` in a nonempty preconnected set, then `E` is preconnected.
* `FurtherProofs.DInvariant.Kirby.Trace.isPreconnected_exterior`,
  `FurtherProofs.DInvariant.Kirby.Trace.connectedSpace_boundary`: for continuous, jointly
  injective attaching maps with closed exterior, the exterior and the boundary of the trace are
  connected. -/

open Metric Set Topology

namespace FurtherProofs.DInvariant

/-- In a preconnected space covered by a closed set `E` and finitely many pairwise disjoint closed
sets `C i`, each of which meets `E` in a nonempty preconnected set, the set `E` is preconnected. -/
theorem isPreconnected_of_finite_closed_cover {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {ι : Type*} [Finite ι] {E : Set X} {C : ι → Set X} (hE : IsClosed E)
    (hC : ∀ i, IsClosed (C i)) (hcov : ∀ x, x ∈ E ∨ ∃ i, x ∈ C i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hEC : ∀ i, IsPreconnected (E ∩ C i))
    (hne : ∀ i, (E ∩ C i).Nonempty) : IsPreconnected E := by
  classical
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  choose p hp using hne
  let F : X → Bool := fun z =>
    if z ∈ E then f z else if h : ∃ i, z ∈ C i then f (p h.choose) else true
  have hFE : ∀ z ∈ E, F z = f z := fun z hz => if_pos hz
  have hFC : ∀ i, ∀ z ∈ C i, F z = f (p i) := by
    intro i z hz
    by_cases hzE : z ∈ E
    · rw [hFE z hzE]
      exact (hEC i).constant (hf.mono inter_subset_left) ⟨hzE, hz⟩ (hp i)
    · have h : ∃ i, z ∈ C i := ⟨i, hz⟩
      have hi : h.choose = i := by
        by_contra hne
        exact (Set.disjoint_left.1 (hdisj _ _ hne) h.choose_spec) hz
      simp only [F, if_neg hzE, dif_pos h, hi]
  have hcont : Continuous F := by
    refine (locallyFinite_of_finite (fun o : Option ι => o.elim E C)).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun z => ?_
      rcases hcov z with hz | ⟨i, hz⟩
      · exact mem_iUnion.2 ⟨none, hz⟩
      · exact mem_iUnion.2 ⟨some i, hz⟩
    · rintro (_ | i)
      · exact hE
      · exact hC i
    · rintro (_ | i)
      · exact hf.congr hFE
      · exact continuousOn_const.congr (hFC i)
  have h := PreconnectedSpace.constant ‹PreconnectedSpace X› hcont (x := x) (y := y)
  rwa [hFE x hx, hFE y hy] at h

end FurtherProofs.DInvariant

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

namespace Trace

open _root_.Kirby.Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The trace is connected: the ball is connected, and every handle is connected and meets the
ball. -/
instance connectedSpace : ConnectedSpace (Trace t) := by
  have hB : IsPreconnected (range (Trace.ball t)) := by
    have h1 : IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (convex_closedBall 0 1).isPreconnected
    have h2 : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 h1
    exact isPreconnected_range (continuous_ball t)
  have hD : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  have hH : ∀ i, IsPreconnected (range (handle t i)) := fun i =>
    isPreconnected_range (continuous_handle t i)
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_self zero_le_one
  have hD0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine { isPreconnected_univ := ?_, toNonempty := ⟨Trace.ball t ⟨0, h0⟩⟩ }
  refine isPreconnected_of_forall (Trace.ball t ⟨0, h0⟩) fun p _ => ?_
  rcases exists_ball_or_handle t p with ⟨x, rfl⟩ | ⟨i, q, rfl⟩
  · exact ⟨range (Trace.ball t), subset_univ _, ⟨_, rfl⟩, ⟨_, rfl⟩, hB⟩
  · refine ⟨range (Trace.ball t) ∪ range (handle t i), subset_univ _, Or.inl ⟨_, rfl⟩,
      Or.inr ⟨_, rfl⟩, ?_⟩
    exact hB.union (Trace.ball t ⟨t i (1, ⟨0, hD0⟩), sphere_subset_closedBall
        (t i (1, ⟨0, hD0⟩)).2⟩)
      ⟨_, rfl⟩ ⟨_, (ball_tube t i 1 ⟨0, hD0⟩).symm⟩ (hH i)

/-- Every point of the sphere lies in the exterior or in one of the solid tori. -/
theorem mem_exterior_or_mem_range (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ exterior t ∨ ∃ i, x ∈ range (t i) := by
  by_cases hx : x ∈ exterior t
  · exact Or.inl hx
  · right
    by_contra hno
    exact hx fun i a b _ h => hno ⟨i, (a, b), h⟩

/-- For jointly injective attaching maps, the exterior meets the `i`-th solid torus in its boundary
torus `t i (S¹ × ∂D²)`. -/
theorem exterior_inter_range (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) (i : Fin m) :
    exterior t ∩ range (t i) =
      range fun q : Circle × Circle =>
        t i (q.1, ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨a, b⟩, rfl⟩
    have hb : ‖(b : ℂ)‖ = 1 := by
      by_contra hne
      exact hx i a b (lt_of_le_of_ne (mem_closedBall_zero_iff.1 b.2) hne) rfl
    exact ⟨(a, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨tube_mem_exterior t hinj i a b.norm_coe, ⟨_, rfl⟩⟩

/-- For jointly injective attaching maps, the exterior is not empty. -/
theorem exterior_nonempty (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    (exterior t).Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
      simp only [Fintype.card_fin]
      exact_mod_cast (by norm_num : 1 < 4)
    obtain ⟨x, hx⟩ := (isConnected_sphere h (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one).nonempty
    exact ⟨⟨x, hx⟩, fun i => i.elim0⟩
  · exact ⟨_, tube_mem_exterior t hinj ⟨0, hm⟩ 1
      (b := ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (1 : Circle).norm_coe.le⟩)
      (1 : Circle).norm_coe⟩

/-- For continuous, jointly injective attaching maps with closed exterior, the exterior of the open
solid tori is connected: the sphere is connected, and every solid torus is closed and meets the
exterior in a torus, which is connected. -/
theorem isPreconnected_exterior (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) : IsPreconnected (exterior t) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 4)
  have hS : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (isConnected_sphere h (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one).isPreconnected
  have hcont : ∀ i, Continuous fun q : Circle × Circle =>
      t i (q.1, ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) := fun i =>
    (ht i).comp (continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))
  refine isPreconnected_of_finite_closed_cover (C := fun i => range (t i)) hE
    (fun i => (isCompact_range (ht i)).isClosed) (mem_exterior_or_mem_range t) ?_ ?_ ?_
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hinj _ _ _ _ hq.symm).1
  · intro i
    rw [exterior_inter_range t hinj i]
    exact isPreconnected_range (hcont i)
  · intro i
    rw [exterior_inter_range t hinj i]
    exact range_nonempty _

/-- For continuous, jointly injective attaching maps with closed exterior, the boundary of the
trace is connected. -/
theorem connectedSpace_boundary (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    ConnectedSpace ↥(surgeredSphere t) := by
  have hEpre : PreconnectedSpace ↥(exterior t) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_exterior t ht hE hinj)
  have hD : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  obtain ⟨x₀, hx₀⟩ := exterior_nonempty t hinj
  have hJ : IsPreconnected (range fun x : ↥(exterior t) => boundaryMk t (Sum.inl x)) :=
    isPreconnected_range ((continuous_boundaryMk t).comp continuous_inl)
  have hG : ∀ i, IsPreconnected
      (range fun q : closedBall (0 : ℂ) 1 × Circle => boundaryMk t (Sum.inr (i, q))) := fun i =>
    isPreconnected_range ((continuous_boundaryMk t).comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  refine { isPreconnected_univ := ?_, toNonempty := ⟨boundaryMk t (Sum.inl ⟨x₀, hx₀⟩)⟩ }
  refine isPreconnected_of_forall (boundaryMk t (Sum.inl ⟨x₀, hx₀⟩)) fun z _ => ?_
  obtain ⟨x | ⟨i, q⟩, rfl⟩ := surjective_boundaryMk t z
  · exact ⟨range fun x : ↥(exterior t) => boundaryMk t (Sum.inl x), subset_univ _,
      ⟨⟨x₀, hx₀⟩, rfl⟩, ⟨x, rfl⟩, hJ⟩
  · have hx := tube_mem_exterior t hinj i 1
      (b := ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (1 : Circle).norm_coe.le⟩)
      (1 : Circle).norm_coe
    have hcommon : boundaryMk t (Sum.inl ⟨_, hx⟩) = boundaryMk t (Sum.inr (i,
        ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (1 : Circle).norm_coe.le⟩, 1)) :=
      (boundaryMk_inl_eq_inr_iff t).2 ⟨(1 : Circle).norm_coe, rfl⟩
    exact ⟨(range fun x : ↥(exterior t) => boundaryMk t (Sum.inl x)) ∪
        range fun q : closedBall (0 : ℂ) 1 × Circle => boundaryMk t (Sum.inr (i, q)),
      subset_univ _, Or.inl ⟨⟨x₀, hx₀⟩, rfl⟩, Or.inr ⟨q, rfl⟩,
      hJ.union _ ⟨⟨_, hx⟩, rfl⟩ ⟨_, hcommon.symm⟩ (hG i)⟩

end Trace

end FurtherProofs.DInvariant.Kirby
