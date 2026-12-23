/-
The maps of the changes of a cube are those of surfaces between two times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Graphs
import Canon.Lemmas.FurtherProofs.SingularCube.GraphTimes
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleSurface
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationEdges

/-!
# The maps of the changes of a cube

The surface of all changes of a cube, between the graphs of two links which differ by one change, is
a saddle in one ball and a product elsewhere.  Its map is the one of this surface between two times.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.linkSlice R v`: the link `v` with its closed
  three-orbifold.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsEdge.isMap`
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsEdge.exists_isSurface`
-/

open Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample InstantonKnot.Join Orbifold

/-- The times at which a ball shows a picture are an interval. -/
private theorem ordConnected_restTimes {N m : ℕ} (i : Fin N) (a : Fin (m + 1)) :
    (restTimes i a).OrdConnected :=
  ⟨fun _ hs _ ht _ hr j => ⟨fun hj => ((hs j).1 hj).trans_le hr.1,
    fun hj => hr.2.trans_lt ((ht j).2 hj)⟩⟩

variable {N m : ℕ} {X : SaddleCube N}

namespace SaddleCube.Realization

/-- The links of the cube with their closed three-orbifolds. -/
def linkSlice (R : X.Realization m) (v : Fin N → Fin 3) : R.ground.LinkSlice FloerSlice where
  link := R.equations.cone v
  subset_agreeSet := R.subset_agreeSet v
  slice := R.slice v
  point := R.homeo v
  isSlice := R.isSlice v

variable {R : X.Realization m} {v w : Fin N → Fin (m + 1)} {i : Fin N} {j : Fin m}

/-- **The surface of one change** between two graphs is the one between two times. -/
theorem IsEdge.isMap {g : (R.slice (pictures v)).homology →+ (R.slice (pictures w)).homology}
    (hg : R.IsEdge v w g) (hv : v i = j.succ) (hw : w i = j.castSucc) (hvw : ∀ k ≠ i, v k = w k)
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    (hS : IsSurface U L₀ D a b (X.link (pictures v)).link.carrier
      (X.link (pictures w)).link.carrier)
    (hD : ∀ t ∈ Icc a b, ∀ y ∉ X.ball i '' closedBall 0 1,
      (t, y) ∈ D ↔ y ∈ (X.link (pictures w)).link.carrier)
    (hD' : ∀ t ∈ Icc a b, ∀ q, ‖q‖ ≤ 1 →
      ((t, X.ball i q) ∈ D ↔ turnEquation (j + 1 : ℕ) (t, q) = 0)) :
    (R.linkSlice (pictures v)).IsMap (R.linkSlice (pictures w)) D a b g := by
  have hX := X.isSaddleCube
  have hball (r : ℝ) : IsCompact (X.ball i '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image (hX.isLocalDiffeomorph i).contMDiff.continuous
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by simp)
  obtain ⟨B, hB⟩ := Ground.LinkSlice.exists_isBetween (K := R.linkSlice (pictures v))
    (K' := R.linkSlice (pictures w)) (D := D) (a := a) (b := b) dvd_rfl
    (O := R.ground.link.agreeSet (R.equations.cone (pictures w)) \ X.ball i '' closedBall 0 1)
    ((R.ground.link.isOpen_agreeSet _).sdiff (hball 1).isClosed)
    (fun y hy => ⟨R.subset_agreeSet _ hy, fun h => disjoint_left.1 (R.disjoint_region i) hy
      (image_mono (closedBall_subset_closedBall one_le_two) h)⟩)
    { hS with
      mem_iff := fun {p} hp hpO => (hD p.1 hp p.2 hpO.2).trans
        (ConeStructure.mem_zeros_iff_of_mem_agreeSet hpO.1).symm }
  refine ⟨B, hB, ?_⟩
  obtain ⟨Z, hZ, hg⟩ := hg
  obtain ⟨-, E, hE, -, hED, hBE⟩ := hB
  have hvi : w i < v i := by
    rw [hv, hw]
    exact Fin.castSucc_lt_succ
  have hlt : w < v := Pi.lt_def.2 ⟨fun k => (eq_or_ne k i).elim (fun hk => hk ▸ hvi.le)
    fun hk => (hvw k hk).ge, i, hvi⟩
  obtain ⟨N', hN', hN, hNg⟩ := mem_nhdsSet_iff_exists.1 ((R.eventually_graph_eq_innerLevel v i).and
    ((R.eventually_graph_eq_innerLevel w i).and (((hX.isLocalDiffeomorph i).isOpenMap _
      (isOpen_ball (x := 0) (ε := 3 / 2))).mem_nhdsSet.2
        (image_mono (closedBall_subset_ball (by norm_num))))))
  obtain ⟨u, hu, hu', h1, h2, h3, h4, h5⟩ := exists_time_of_graphs (𝓡 3) (h := R.graph v)
    (h' := R.graph w) (R.graph_add_two_le v w hlt) (s := a - 1) (s' := b + 1) (by linarith)
    (by linarith) (hball 1).isClosed hN' hN (fun y hy => (hNg hy).1) (fun y hy => (hNg hy).2.1)
    (e := eventTime i j) (by linarith [innerLevel_add_nine_le (v := v) (i := i) (j := j) hv.ge])
    (by linarith [eventTime_add_ten_le (v := w) (i := i) (j := j) hw.le])
  have hm (y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => hu' (t, y)
  -- the places where nothing changes
  have h6 (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hp : p.2 ∈ X.ball i '' closedBall 0 1 → p.1 < 0) : (u p, p.2) ∈ stillRegion X.ball v := by
    intro k hk
    have h8 := R.mem_stillRegion v (R.graph v p.2 - 1, p.2) (by norm_num [abs_le]) k hk
    have h9 := R.mem_stillRegion w (R.graph w p.2 + 1, p.2) (by norm_num [abs_le]) k hk
    rcases eq_or_ne k i with rfl | hki
    · refine fun l => ⟨fun hl => ((h8 l).1 hl).trans (h3 p).1, fun hl => ?_⟩
      have h10 := (hm p.2 (hp hk)).trans_eq (h4 0 ⟨le_rfl, zero_le_one⟩ p.2 hk)
      rw [hv, Fin.succ_le_succ_iff] at hl
      rcases hl.eq_or_lt with rfl | hl
      · linarith
      · linarith [eventTime_add_period_le (i := k) hl, twenty_le_period m k]
    · rw [← hvw k hki] at h9
      exact (ordConnected_restTimes k (v k)).out h8 h9 ⟨(h3 p).1.le, (h3 p).2.le⟩
  have h7 (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hp : p.2 ∈ X.ball i '' closedBall 0 1 → 1 < p.1) : (u p, p.2) ∈ stillRegion X.ball w := by
    intro k hk
    have h8 := R.mem_stillRegion v (R.graph v p.2 - 1, p.2) (by norm_num [abs_le]) k hk
    have h9 := R.mem_stillRegion w (R.graph w p.2 + 1, p.2) (by norm_num [abs_le]) k hk
    rcases eq_or_ne k i with rfl | hki
    · refine fun l => ⟨fun hl => ?_, fun hl => (h3 p).2.trans ((h9 l).2 hl)⟩
      have h10 := (h4 1 ⟨zero_le_one, le_rfl⟩ p.2 hk).symm.trans_lt (hm p.2 (hp hk))
      rw [hw, Fin.castSucc_le_castSucc_iff] at hl
      rcases hl.eq_or_lt with rfl | hl
      · linarith
      · linarith [eventTime_add_period_le (i := k) hl, twenty_le_period m k]
    · rw [hvw k hki] at h8
      exact (ordConnected_restTimes k (w k)).out h8 h9 ⟨(h3 p).1.le, (h3 p).2.le⟩
  suffices h8 : ∃ i V, B.IsIsomorphism Z i V by
    obtain ⟨i, V, h8⟩ := h8
    exact h8.isMap_iff.2 hg
  refine hBE.exists_isIsomorphism_of_graphs
    (h := (R.graph v : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ)))
    (h' := (R.graph w : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ))) hZ hu hu' h1 h2
    (fun y hy => ?_) (fun p => ?_) (a := a) (b := b) (by linarith) (by linarith) fun p hp => ?_
  · have h8 : ∀ z ∈ R.ground.region, R.graph v z = outerLevel v ∧ R.graph w z = outerLevel w ∧
        z ∉ N' := fun z hz => by
      have h9 (k) : z ∉ X.ball k '' closedBall 0 2 :=
        disjoint_left.1 (R.disjoint_region k) (subset_closure hz)
      have h10 : z ∈ (⋃ k, X.ball k '' Metric.ball 0 (3 / 2))ᶜ := fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact h9 k (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))) hk)
      exact ⟨(R.eventually_graph_eq_outerLevel v).self_of_nhdsSet z h10,
        (R.eventually_graph_eq_outerLevel w).self_of_nhdsSet z h10, fun h => h9 i (image_mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
          (hNg h).2.2)⟩
    obtain ⟨h9, h10, h11⟩ := h8 y (R.ground.core_subset hy)
    filter_upwards [R.ground.isOpen_region.mem_nhds (R.ground.core_subset hy)] with z hz
    obtain ⟨h12, h13, h14⟩ := h8 z hz
    exact h5 z h14 y h11 (h12.trans h9.symm) (h13.trans h10.symm)
  · have h8 (hp : p.2 ∈ X.ball i '' closedBall 0 1 → p.1 < 0) :
        (u p, p.2) ∈ (R.equations.surface hX m).zeros ↔
          p.2 ∈ (X.link (pictures v)).link.carrier := hX.mem_totalSurface_iff (h6 p hp)
    have h9 (hp : p.2 ∈ X.ball i '' closedBall 0 1 → 1 < p.1) :
        (u p, p.2) ∈ (R.equations.surface hX m).zeros ↔
          p.2 ∈ (X.link (pictures w)).link.carrier := hX.mem_totalSurface_iff (h7 p hp)
    rcases lt_or_ge p.1 a with hpa | hpa
    · exact (ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.early ⟨hpa.le, trivial⟩)).trans
        (h8 fun _ => hpa.trans ha).symm
    rcases lt_or_ge b p.1 with hpb | hpb
    · exact (ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.late ⟨hpb.le, trivial⟩)).trans
        (h9 fun _ => hb.trans hpb).symm
    rw [hED p ⟨hpa, hpb⟩]
    by_cases hpi : p.2 ∈ X.ball i '' closedBall 0 1
    · obtain ⟨t, y⟩ := p
      obtain ⟨q, hq, rfl⟩ := hpi
      have hq := mem_closedBall_zero_iff.1 hq
      rw [hD' t ⟨hpa, hpb⟩ q hq]
      rcases lt_or_ge t 0 with ht | ht
      · rw [h8 fun _ => ht, hX.mem_iff _ i (by linarith), turnEquation_of_le _ (by linarith),
          pictures, hv]
        rfl
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [h9 fun _ => ht', hX.mem_iff _ i (by linarith), turnEquation_of_ge _ (by linarith),
          pictures, hw]
        simp
      have h10 : (eventTime i j + t, X.ball i q) ∈ changeBox X.ball (i, j) := by
        refine ⟨?_, q, mem_ball_zero_iff.2 (by linarith), rfl⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [twenty_le_period m i]
      rw [h4 t ⟨ht, ht'⟩ _ ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩]
      refine Iff.trans ?_ (hX.apply_mem_totalSurface_iff h10 (by linarith)).symm
      rw [add_sub_cancel_left]
    · rw [h9 fun h => (hpi h).elim]
      exact hD p.1 ⟨hpa, hpb⟩ p.2 hpi
  · have h8 (hp : p.2 ∈ X.ball i '' closedBall 0 1 → p.1 < 0) :
        (u p, p.2) ∈ (R.equations.cone (pictures v)).stillSet (R.equations.surface hX m) :=
      R.equations.mem_stillSet hX fun k hk =>
        subset_closure (h6 p hp k (image_mono ball_subset_closedBall hk))
    have h9 (hp : p.2 ∈ X.ball i '' closedBall 0 1 → 1 < p.1) :
        (u p, p.2) ∈ (R.equations.cone (pictures w)).stillSet (R.equations.surface hX m) :=
      R.equations.mem_stillSet hX fun k hk =>
        subset_closure (h7 p hp k (image_mono ball_subset_closedBall hk))
    rcases hp with hp | hp | hp
    · exact ⟨_, hE.early ⟨hp.le, trivial⟩, h8 fun _ => hp.trans ha⟩
    · exact ⟨_, hE.late ⟨hp.le, trivial⟩, h9 fun _ => hb.trans hp⟩
    · exact ⟨R.ground.link, hE.region ⟨trivial, subset_closure hp⟩,
        ConeStructure.mem_stillSet_of_mem_agreeSet (R.subset_agreeSet _ (subset_closure hp))
          (h8 fun h => (disjoint_left.1 (R.disjoint_region i) (subset_closure hp) (image_mono
            (closedBall_subset_closedBall (by norm_num)) h)).elim)⟩

/-- **The maps of the changes of a cube** are those of saddles. -/
theorem IsEdge.exists_isSurface
    {g : (R.slice (pictures v)).homology →+ (R.slice (pictures w)).homology}
    (hg : R.IsEdge v w g) (hv : v i = j.succ) (hw : w i = j.castSucc) (hvw : ∀ k ≠ i, v k = w k)
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : Disjoint (X.ball i '' closedBall 0 2) U)
    (hL₀ : ∀ y ∈ U, y ∈ (X.link (pictures w)).link.carrier ↔ y ∈ L₀) :
    ∃ D, IsSurface U L₀ D (-1) 2 (X.link (pictures v)).link.carrier
        (X.link (pictures w)).link.carrier ∧
      (∀ t, ∀ y ∉ X.ball i '' closedBall 0 1,
        (t, y) ∈ D ↔ y ∈ (X.link (pictures w)).link.carrier) ∧
      (∀ t q, ‖q‖ ≤ 1 → ((t, X.ball i q) ∈ D ↔ turnEquation (j + 1 : ℕ) (t, q) = 0)) ∧
      (R.linkSlice (pictures v)).IsMap (R.linkSlice (pictures w)) D (-1) 2 g := by
  obtain ⟨D, hS, hD, hD'⟩ := X.isSaddleCube.exists_isSurface (v := pictures v) (w := pictures w)
    (i := i) (j := (j + 1 : ℕ)) (by rw [pictures, hv]; rfl) (by
      rw [pictures, hw]
      show ((j : ℕ) : ZMod 3) = _
      simp) (fun k hk => by rw [pictures, pictures, hvw k hk]) hU hL₀ (a := -1) (b := 2)
    (by norm_num) (by norm_num)
  exact ⟨D, hS, hD, hD', hg.isMap hv hw hvw (by norm_num) (by norm_num) hS (fun t _ => hD t)
    fun t _ => hD' t⟩

end SaddleCube.Realization

end FurtherProofs.SingularCube
