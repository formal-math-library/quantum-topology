/-
Connectedness of the trace of surgery, which points of the ball and of the handles lie in its
boundary, and the trace without handles.
-/
import Canon.Lemmas.Kirby.Trace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyFinite

/-!
# The pieces of the trace and of its boundary

Further properties of `Kirby.Trace` and `Kirby.Trace.surgeredSphere`:

* `Kirby.Trace.ball_eq_handle_iff_exists`, `Kirby.Trace.handle_injective`: the ball and the
  handles meet exactly along the attaching regions, and for jointly injective attaching maps the
  handles are embedded and disjoint.
* `Kirby.Trace.connectedSpace`: the trace is connected.
* `Kirby.Trace.ball_mem_boundary_iff`, `Kirby.Trace.handle_mem_boundary_iff`: the points of the
  ball and of the handles that lie in the boundary of the trace.
* `Kirby.Trace.isClosed_boundary`: the boundary is closed.
* `isPreconnected_of_finite_closed_cover`: a general lemma: if a preconnected space is covered by
  a closed set `E` and finitely many pairwise disjoint closed sets, each meeting `E` in a nonempty
  preconnected set, then `E` is preconnected.
* `Kirby.Trace.isPreconnected_exterior`, `Kirby.Trace.connectedSpace_boundary`: for continuous,
  jointly injective attaching maps with closed exterior, the exterior and the boundary of the trace
  are connected.
* `Kirby.Trace.emptyHomeomorph`, `Kirby.Trace.boundaryEmptyHomeomorph`: with no handles, the trace
  is the closed 4-ball and its boundary is the 3-sphere.
-/

open Metric Set Topology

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

namespace Kirby

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A point of the ball and a point of a handle have the same class exactly if the point of the
handle lies in the attaching region `∂D² × D²` and the attaching map sends it to the point of the
ball. -/
theorem ball_eq_handle_iff_exists {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} {i : Fin m}
    {p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} :
    ball t x = handle t i p ↔ ∃ h : ‖(p.1 : ℂ)‖ = 1,
      (x : EuclideanSpace ℝ (Fin 4)) = t i (⟨p.1, mem_sphere_zero_iff_norm.2 h⟩, p.2) := by
  rw [ball_eq_handle_iff]
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨h, ?_⟩
    rw [attach_of_norm_eq_one t (q := (i, p)) h] at hx
    exact congrArg Subtype.val hx
  · rintro ⟨h, hx⟩
    refine ⟨h, ?_⟩
    rw [attach_of_norm_eq_one t (q := (i, p)) h]
    exact Subtype.ext hx

/-- For jointly injective attaching maps, two points of the handles have the same class only if
they are the same point of the same handle. -/
theorem handle_injective (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {i j : Fin m}
    {p q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (h : handle t i p = handle t j q) :
    i = j ∧ p = q := by
  rcases (handle_eq_handle_iff t).1 h with h1 | ⟨hp, hq, h2⟩
  · exact h1
  · rw [attach_of_norm_eq_one t (q := (i, p)) hp, attach_of_norm_eq_one t (q := (j, q)) hq] at h2
    have h3 : ((t i (⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        t j (⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, q.2) := Subtype.mk.inj h2
    obtain ⟨hij, hpq⟩ := hinj _ _ _ _ (Subtype.ext h3)
    have h4 : (p.1 : ℂ) = q.1 := Subtype.mk.inj (Prod.mk.inj hpq).1
    exact ⟨hij, Prod.ext (Subtype.ext h4) (Prod.mk.inj hpq).2⟩

/-- The trace is connected: the ball is connected, and every handle is connected and meets the
ball. -/
instance connectedSpace : ConnectedSpace (Trace t) := by
  have hB : IsPreconnected (range (ball t)) := by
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
  refine { isPreconnected_univ := ?_, toNonempty := ⟨ball t ⟨0, h0⟩⟩ }
  refine isPreconnected_of_forall (ball t ⟨0, h0⟩) fun p _ => ?_
  rcases exists_ball_or_handle t p with ⟨x, rfl⟩ | ⟨i, q, rfl⟩
  · exact ⟨range (ball t), subset_univ _, ⟨_, rfl⟩, ⟨_, rfl⟩, hB⟩
  · refine ⟨range (ball t) ∪ range (handle t i), subset_univ _, Or.inl ⟨_, rfl⟩,
      Or.inr ⟨_, rfl⟩, ?_⟩
    exact hB.union (ball t ⟨t i (1, ⟨0, hD0⟩), sphere_subset_closedBall (t i (1, ⟨0, hD0⟩)).2⟩)
      ⟨_, rfl⟩ ⟨_, (ball_tube t i 1 ⟨0, hD0⟩).symm⟩ (hH i)

/-- The points of the open ball do not lie in the boundary of the trace. -/
theorem ball_notMem_boundary_of_norm_lt {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ < 1) : ball t x ∉ surgeredSphere t := by
  rintro (⟨y, -, hy⟩ | h)
  · have h1 := ball_injective t hy
    have h2 : ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = x :=
      congrArg Subtype.val h1
    rw [← h2, mem_sphere_zero_iff_norm.1 y.2] at hx
    exact lt_irrefl _ hx
  · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2⟩ := (ball_eq_handle_iff_exists t).1 hp.symm
    rw [h2, mem_sphere_zero_iff_norm.1 (t i _).2] at hx
    exact lt_irrefl _ hx

/-- For jointly injective attaching maps, a point of the sphere lies in the boundary of the trace
exactly if it lies in the exterior of the open solid tori. -/
theorem ball_mem_boundary_iff (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ball t ⟨x, sphere_subset_closedBall x.2⟩ ∈ surgeredSphere t ↔ x ∈ exterior t := by
  constructor
  · rintro (⟨y, hy, hyx⟩ | h)
    · have h1 := ball_injective t hyx
      have h2 : ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = x :=
        Subtype.mk.inj h1
      rwa [← Subtype.ext h2]
    · obtain ⟨i, p, hp2, hp⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := (ball_eq_handle_iff_exists t).1 hp.symm
      have h3 : x = t i (⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩, p.2) := Subtype.ext h2
      rw [h3]
      exact tube_mem_exterior t hinj i _ hp2
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

/-- For jointly injective attaching maps, a point of a handle lies in the boundary of the trace
exactly if it lies in the part `D² × ∂D²` of the handle. -/
theorem handle_mem_boundary_iff (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {i : Fin m}
    {p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} :
    handle t i p ∈ surgeredSphere t ↔ ‖(p.2 : ℂ)‖ = 1 := by
  constructor
  · rintro (⟨y, hy, hyp⟩ | h)
    · obtain ⟨h1, h2⟩ := (ball_eq_handle_iff_exists t).1 hyp
      by_contra hne
      have hlt : ‖(p.2 : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) hne
      exact hy i ⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩ p.2 hlt (Subtype.ext h2.symm)
    · obtain ⟨j, q, hq2, hq⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := handle_injective t hinj hq
      exact hq2
  · intro hp
    exact Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩)

/-- For continuous attaching maps with closed exterior, the boundary of the trace is a closed
subset. -/
theorem isClosed_boundary (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t)) :
    IsClosed (surgeredSphere t) := by
  have := t2Space t ht
  have := compactSpace_boundary t hE
  exact (isCompact_iff_compactSpace.2 this).isClosed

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

/-! ### No handles -/

section Empty

variable (t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- With no handles, every point of the sphere lies in the exterior. -/
theorem mem_exterior_of_fin_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ exterior t :=
  fun i => i.elim0

/-- With no handles, the trace is the 4-ball. -/
noncomputable def emptyHomeomorph : Trace t ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (isQuotientMap_mk t).homeomorphOfKerEq
    (g := Sum.elim id fun q : Fin 0 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => q.1.elim0)
    (IsQuotientMap.of_compact_t2 (continuous_sum_dom.2 ⟨continuous_id,
      continuous_iff_continuousAt.2 fun q => q.1.elim0⟩) fun x => ⟨Sum.inl x, rfl⟩) (by
    rintro (x | q) (y | q')
    · rw [mk_inl, mk_inl, (ball_injective t).eq_iff]
      rfl
    · exact q'.1.elim0
    · exact q.1.elim0
    · exact q.1.elim0)

/-- With no handles, the homeomorphism of the trace onto the 4-ball undoes the canonical map of
the ball. -/
theorem emptyHomeomorph_ball (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    emptyHomeomorph t (ball t x) = x := by
  unfold emptyHomeomorph
  exact IsQuotientMap.homeomorphOfKerEq_apply (isQuotientMap_mk t) _ _ (Sum.inl x)

/-- With no handles, the boundary of the trace is the 3-sphere. -/
noncomputable def boundaryEmptyHomeomorph :
    ↥(surgeredSphere t) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  boundaryHomeomorph t (fun i => i.elim0)
    (by
      have h : exterior t = univ := eq_univ_of_forall (mem_exterior_of_fin_zero t)
      rw [h]
      exact isClosed_univ)
    (fun i => i.elim0)
    (Sum.elim (fun x => x.1) fun q => q.1.elim0)
    (continuous_sum_dom.2 ⟨continuous_subtype_val,
      continuous_iff_continuousAt.2 fun q => q.1.elim0⟩)
    (fun x => ⟨Sum.inl ⟨x, mem_exterior_of_fin_zero t x⟩, rfl⟩)
    (fun _ _ h => Subtype.ext h) (fun i => i.elim0) (fun _ i => i.elim0) (fun p => p.1.elim0)

end Empty

end Trace

end Kirby
