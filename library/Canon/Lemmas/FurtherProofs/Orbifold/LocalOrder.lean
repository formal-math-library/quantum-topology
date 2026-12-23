/-
The strata of an orbifold, by the orders of the local groups.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# The orders of the local groups and the strata

The points of an orbifold whose local groups have a given order form a manifold.  Its components are
open and closed in the strata.

## Main definition

* `FurtherProofs.Orbifold.localOrder I x`: the order of the local group at `x`.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.localOrder_eq_iff`: near a point these orders are the same
  at the points which all moves keep.
* `FurtherProofs.Orbifold.MetricFrame.isClopenOnStrata_localOrder`: the components.
-/

open scoped Manifold Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Near the point `y` of the manifold at most `n` points are over the same point. -/
private def HasFibres (n : ℕ) (y : Cover I X) : Prop :=
  ∃ W ∈ 𝓝 y, ∀ u ∈ W, (W ∩ proj ⁻¹' {proj u}).encard ≤ n

/-- Moves keep these numbers. -/
private theorem HasFibres.of_apply {e : OpenPartialHomeomorph (Cover I X) (Cover I X)}
    (he : ∀ u ∈ e.source, proj (e u) = proj u) {n : ℕ} {u : Cover I X} (hu : u ∈ e.source)
    (h : HasFibres n (e u)) : HasFibres n u := by
  obtain ⟨W, hW, h1⟩ := h
  refine ⟨e.source ∩ e ⁻¹' W, inter_mem (e.open_source.mem_nhds hu) (e.continuousAt hu hW),
    fun v hv => le_trans (encard_le_encard_of_injOn (f := e) ?_ (e.injOn.mono fun w hw => hw.1.1))
      (h1 (e v) hv.2)⟩
  intro w hw
  exact ⟨hw.1.2, (he w hw.1.1).trans (hw.2.trans (he v hv.1).symm)⟩

variable (I) in
/-- The order of the local group at the point `x`: near a point over `x` this is the largest number
of points of the manifold over the same point. -/
def localOrder (x : X) : ℕ := sInf {n | HasFibres n (lift x : Cover I X)}

/-- The order may be read at each point over the given one. -/
private theorem localOrder_proj (y : Cover I X) :
    localOrder I (proj y) = sInf {n | HasFibres n y} := by
  have h1 := (move (base y)).map_source (lift_mem_source y)
  have h2 := (move (base y)).left_inv (lift_mem_source y)
  have h3 := move_base y
  refine congrArg sInf (Set.ext fun n => ⟨fun h => ?_, fun h => ?_⟩)
  · rw [h3] at h1 h2
    refine HasFibres.of_apply (e := (move (base y)).symm) (fun u hu => ?_) h1 (by rwa [h2])
    rw [← proj_move (base y) ((move (base y)).map_target hu), (move (base y)).right_inv hu]
  · exact HasFibres.of_apply (fun u => proj_move (base y)) (lift_mem_source y) (by rwa [h3])

private theorem hasFibres_sInf (y : Cover I X) : HasFibres (sInf {n | HasFibres n y}) y := by
  obtain ⟨W, s, hy, hW⟩ := exists_isUniformized y
  refine Nat.sInf_mem (s := {n | HasFibres n y}) ⟨s.card, W, hW.isOpen.mem_nhds hy, fun u hu => ?_⟩
  rw [← encard_coe_eq_coe_finsetCard]
  exact (encard_le_encard (hW.surjOn hu)).trans (encard_image_le _ _)

variable (I) in
/-- **Near a point** the orders of the local groups are not larger. -/
theorem eventually_localOrder_le (x : X) : ∀ᶠ y in 𝓝 x, localOrder I y ≤ localOrder I x := by
  obtain ⟨W, hW, h⟩ := hasFibres_sInf (lift x : Cover I X)
  rw [← proj_lift (I := I) x]
  filter_upwards [isOpenMap_proj.image_mem_nhds (interior_mem_nhds.2 hW)]
  rintro _ ⟨u, hu, rfl⟩
  rw [localOrder_proj, proj_lift]
  exact Nat.sInf_le ⟨W, mem_interior_iff_mem_nhds.1 hu, h⟩

variable (I) in
theorem localOrder_pos (x : X) : 0 < localOrder I x := by
  obtain ⟨W, hW, h⟩ := hasFibres_sInf (lift x : Cover I X)
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 := h _ (mem_of_mem_nhds hW)
  rw [show sInf _ = 0 from h0] at h1
  have h2 : (lift x : Cover I X) ∈ (∅ : Set (Cover I X)) :=
    encard_eq_zero.1 (nonpos_iff_eq_zero.1 h1) ▸ ⟨mem_of_mem_nhds hW, rfl⟩
  exact h2

namespace IsLinearChart

variable {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
  (h : IsLinearChart T k p r R θ s L) {z : EuclideanSpace ℝ (Fin n)}
include h

/-- The chart is injective. -/
theorem eq_of_val_eq {z' : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (hz' : z' ∈ ball 0 R)
    (e : (p z : Cover I X) = p z') : z = z' := by
  rw [← h.left_inv z hz, Subtype.ext e, h.left_inv z' hz']

/-- **The order of the local group** at a point of a chart is the number of the moves if and only if
all of them keep the point. -/
theorem localOrder_eq_iff [I.Boundaryless] (hz : z ∈ ball 0 R) :
    localOrder I (proj (p z : Cover I X)) = s.card ↔ ∀ m ∈ s, L m z = z := by
  classical
  have hW := h.isUniformized
  have hzW : (p z : Cover I X) ∈ (fun z => (p z : Cover I X)) '' ball 0 R := ⟨z, hz, rfl⟩
  have hc {m : Move I X} (hm : m ∈ s) : ContinuousAt (move m) (p z : Cover I X) :=
    (move m).continuousAt (hW.subset_source hm hzW)
  have hL {m : Move I X} : L m z ∈ ball 0 R := by simpa using hz
  rw [localOrder_proj]
  constructor
  · contrapose!
    rintro ⟨m, hm, hmz⟩
    have h1 : move m (p z : Cover I X) ≠ p z := fun e =>
      hmz (h.eq_of_val_eq hL hz ((h.apply_isometry hm hz).trans e))
    obtain ⟨A, B, hA, hB, hzA, hzB, hAB⟩ := t2_separation h1
    refine ne_of_lt (lt_of_le_of_lt (Nat.sInf_le (m := (s.erase m).card) ⟨_, inter_mem
      (hW.isOpen.mem_nhds hzW) (inter_mem (hB.mem_nhds hzB) (hc hm (hA.mem_nhds hzA))),
        fun u hu => ?_⟩) (Finset.card_erase_lt_of_mem hm))
    rw [← encard_coe_eq_coe_finsetCard]
    refine le_trans (encard_le_encard fun v hv => ?_)
      (encard_image_le (fun m => move m u) (s.erase m : Finset (Move I X)))
    obtain ⟨m', hm', rfl⟩ := hW.surjOn hu.1 ⟨hv.1.1, hv.2⟩
    refine ⟨m', Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, hm'⟩), rfl⟩
    rintro rfl
    exact disjoint_left.1 hAB hu.2.2 hv.1.2.1
  · intro hs
    refine le_antisymm (Nat.sInf_le ⟨_, hW.isOpen.mem_nhds hzW, fun u hu => ?_⟩) ?_
    · rw [← encard_coe_eq_coe_finsetCard]
      exact (encard_le_encard (hW.surjOn hu)).trans (encard_image_le _ _)
    · obtain ⟨V, hV, h1⟩ := hasFibres_sInf (p z : Cover I X)
      have h2 : ∀ᶠ u in 𝓝 (p z : Cover I X), ∀ m ∈ s, move m u ∈ V :=
        (eventually_all_finset s).2 fun m hm => (hc hm).eventually
          (by rwa [← h.apply_isometry hm hz, hs m hm])
      obtain ⟨u, hur, hu, huV, huW⟩ := dense_regular.inter_nhds_nonempty
        (h2.and ((eventually_mem_set.2 hV).and (hW.isOpen.eventually_mem hzW)))
      have h3 := (h1 u huV).trans' (encard_le_encard (s := (fun m => move m u) '' s) (by
        rintro _ ⟨m, hm, rfl⟩
        exact ⟨hu m hm, proj_move m (hW.subset_source hm huW)⟩))
      rw [(hW.injOn huW hur).encard_image, encard_coe_eq_coe_finsetCard] at h3
      exact_mod_cast h3

end IsLinearChart

/-- **The components** of the set of all points whose local groups have a given order are open and
closed in the strata. -/
theorem MetricFrame.isClopenOnStrata_localOrder [I.Boundaryless] {n : ℕ} (T : MetricFrame I X n)
    (x : X) : IsClopenOnStrata I
      (connectedComponentIn {y | localOrder I y = localOrder I x} x) := by
  intro z
  obtain ⟨k, hk⟩ : ∃ k, lift z ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, -⟩ := T.exists_isLinearChart hk Filter.univ_mem one_pos
  have h0 : proj (p 0 : Cover I X) = z := by rw [hp0, proj_lift]
  refine ⟨(fun a => (p a : Cover I X)) '' ball 0 R, s, ⟨0, mem_ball_self hp.pos, hp0⟩,
    hp.isUniformized, fun m hm => ?_, ?_⟩
  · rw [← hp0, ← hp.apply_isometry hm (mem_ball_self hp.pos), map_zero]
  · rintro _ ⟨a, ha, rfl⟩ hm
    have hL (m) (h : m ∈ s) : L m a = a := hp.eq_of_val_eq (by simpa using ha) ha
      ((hp.apply_isometry h ha).trans (hm m h))
    -- the segment from `z` to the point
    set C := (fun t : ℝ => proj (p (t • a) : Cover I X)) '' Icc 0 1
    have hb {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • a ∈ ball 0 R :=
      Gauge.RadialGauge.smul_mem_ball ha ht
    have hC : IsPreconnected C := isPreconnected_Icc.image _ fun t ht =>
      ((continuous_proj.continuousAt.comp (hp.contMDiffAt_val (hb ht)).continuousAt).comp
        (f := fun t : ℝ => t • a) (by fun_prop)).continuousWithinAt
    have hzC : z ∈ C := ⟨0, by simp, by simpa using h0⟩
    have haC : proj (p a : Cover I X) ∈ C := ⟨1, by simp, by simp⟩
    have hCS {y} (hy : y ∈ C) : localOrder I y = s.card := by
      obtain ⟨t, ht, rfl⟩ := hy
      exact (hp.localOrder_eq_iff (hb ht)).2 fun m hm => by rw [map_smul, hL m hm]
    have key {y w} (hy : y ∈ C) (hw : w ∈ C)
        (hyU : y ∈ connectedComponentIn {y | localOrder I y = localOrder I x} x) :
        w ∈ connectedComponentIn {y | localOrder I y = localOrder I x} x := by
      have h1 := connectedComponentIn_subset _ _ hyU
      rw [connectedComponentIn_eq hyU]
      exact hC.subset_connectedComponentIn hy (fun v hv => (hCS hv).trans ((hCS hy).symm.trans h1))
        hw
    exact ⟨key haC hzC, key hzC haC⟩

end FurtherProofs.Orbifold
