import Canon.Lemmas.Links2.Proofs.GraphThickening.Height
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Connected

/-!
# The open stars of a thickened graph

The open star of a vertex of a thickened graph consists of the 0-handle of the vertex and of the
tubes that end there, without the free boundary and without the discs where the tubes reach other
0-handles.

## Main statements

* `Published2.Links.GraphThickening.star`: the open star of a vertex.
* `Published2.Links.GraphThickening.mem_star_inter_iff`: the stars of two vertices meet in the tubes
  that join them.
* `Published2.Links.GraphThickening.isPathConnected_level`: the points of height one half of a star
  are path connected, for a thickened graph of dimension three.
-/

noncomputable section

open Metric Set Topology Function

namespace Published2.Links.GraphThickening

section Star

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : Published2.GraphThickening n V E X)

/-- The open star of a vertex: the points of the region on no other 0-handle and on no tube away
from the vertex. -/
def star (v : V) : Set X :=
  region T \ ((⋃ w ∈ {w | w ≠ v}, range (T.ball w)) ∪
    ⋃ e ∈ {e | ∀ b, T.ends e b ≠ v}, range (T.tube e))

theorem mem_star_iff {v : V} {x : X} : x ∈ star T v ↔ x ∈ region T ∧
    (∀ w y, T.ball w y = x → w = v) ∧ ∀ e p, T.tube e p = x → ∃ b, T.ends e b = v := by
  simp only [star, mem_sdiff, mem_union, mem_iUnion, mem_range, not_or, not_exists, exists_prop,
    mem_ofPred_eq, not_and]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun w => ⟨fun h y hy => by_contra fun hw => h hw y hy,
      fun h hw y hy => hw (h y hy)⟩
  · exact forall_congr' fun e => ⟨fun h p hp => by_contra fun he => h (not_exists.1 he) p hp,
      fun h he p hp => (h p hp).elim he⟩

theorem isOpen_star [T2Space X] (v : V) : IsOpen (star T v) := by
  have := T.finite_edges
  have := T.finite_vertices
  exact T.isOpen_region.sdiff
    (((toFinite _).isClosed_biUnion fun w _ => isClosed_range_ball T w).union
      ((toFinite _).isClosed_biUnion fun e _ => isClosed_range_tube T e))

/-- The interior of a 0-handle lies in the star of its vertex. -/
theorem ball_mem_star {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hy : ‖y.1‖ < 1) : T.ball v y ∈ star T v :=
  (mem_star_iff T).2 ⟨ball_mem_region T hy, fun _ _ h => (ball_inj h).1, fun _ _ h =>
    absurd (tube_eq_ball h).1 hy.ne⟩

/-- A point inside of a tube lies in the star of an end of its edge unless it is on the end disc at
the other end. -/
theorem tube_mem_star {e : E} {b : Bool}
    {p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval} (hp : ‖p.1.1‖ < 1)
    (h : p.2 ≠ if b then 0 else 1) : T.tube e p ∈ star T (T.ends e b) := by
  refine (mem_star_iff T).2 ⟨(tube_mem_region T).2 hp, fun w y hw => ?_, fun f r hf => ?_⟩
  · obtain ⟨-, b', hb, rfl⟩ := tube_eq_ball hw.symm
    rw [hb] at h
    cases b <;> cases b' <;> simp_all
  · obtain ⟨rfl, -⟩ := tube_inj hf
    exact ⟨b, rfl⟩

/-- The stars cover the region. -/
theorem iUnion_star : ⋃ v, star T v = region T := by
  refine Subset.antisymm (iUnion_subset fun v => sdiff_subset) ?_
  rintro x (hx | hx)
  · obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨v, ball_mem_star T hy⟩
  · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx
    by_cases h : p.2 = 0
    · exact mem_iUnion.2 ⟨_, tube_mem_star T (b := false) hp (by simp [h])⟩
    · exact mem_iUnion.2 ⟨_, tube_mem_star T (b := true) hp (by simpa using h)⟩

/-- The stars of two different vertices meet in the insides of the tubes that join them. -/
theorem mem_star_inter_iff {v w : V} (hvw : v ≠ w) {x : X} : x ∈ star T v ∩ star T w ↔
    ∃ e, ({T.ends e false, T.ends e true} : Set V) = {v, w} ∧
      ∃ p, T.tube e p = x ∧ ‖p.1.1‖ < 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  constructor
  · rintro ⟨hv, hw⟩
    obtain ⟨hx, hvb, hvt⟩ := (mem_star_iff T).1 hv
    obtain ⟨-, hwb, hwt⟩ := (mem_star_iff T).1 hw
    by_cases h : ∃ e p, T.tube e p = x
    · obtain ⟨e, p, rfl⟩ := h
      obtain ⟨b, hb⟩ := hvt e p rfl
      obtain ⟨b', hb'⟩ := hwt e p rfl
      have hend : ∀ c : Bool, p.2 ≠ if c then 1 else 0 := fun c hc => by
        obtain ⟨y, -, hy⟩ := T.tube_end_mem e c p.1
        rw [← hc] at hy
        exact hvw ((hvb _ y hy).symm.trans (hwb _ y hy))
      refine ⟨e, ?_, p, rfl, (tube_mem_region T).1 hx, hend false, hend true⟩
      subst hb hb'
      cases b <;> cases b'
      exacts [absurd rfl hvw, rfl, pair_comm _ _, absurd rfl hvw]
    · push Not at h
      obtain ⟨u, y, -, hy⟩ := exists_of_mem_region T hx h
      exact absurd ((hvb u y hy).symm.trans (hwb u y hy)) hvw
  · rintro ⟨e, he, p, rfl, hp, h0, h1⟩
    have key : ∀ u ∈ ({v, w} : Set V), T.tube e p ∈ star T u := by
      rw [← he]
      rintro u (rfl | rfl)
      exacts [tube_mem_star T (b := false) hp h1, tube_mem_star T (b := true) hp h0]
    exact ⟨key v (Or.inl rfl), key w (Or.inr rfl)⟩

end Star

/-! ### The points of height one half -/

section Level

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : Published2.GraphThickening n V E X)

/-- The point at distance one half from the centre of a disc in the direction of a given one. -/
def toHalf (d : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨(2 * ‖d.1‖)⁻¹ • d.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_mul, norm_norm, mul_inv, mul_assoc]
    exact mul_le_one₀ (by norm_num) (by positivity) inv_mul_le_one⟩

theorem norm_toHalf {d : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hd : ‖d.1‖ ≠ 0) :
    ‖(toHalf d).1‖ = 1 / 2 := by
  rw [toHalf, norm_smul, norm_inv, norm_mul, norm_norm]
  field_simp
  norm_num

theorem toHalf_of_norm_eq {d : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hd : ‖d.1‖ = 1 / 2) :
    toHalf d = d :=
  Subtype.ext (by simp [toHalf, hd])

/-- The map that pushes the points of the tubes to distance one half from the axis. -/
def push : X → X :=
  extend (fun z : Σ _ : E, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval =>
    T.tube z.1 z.2) (fun z => T.tube z.1 (toHalf z.2.1, z.2.2)) id

theorem push_tube (e : E) (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :
    push T (T.tube e p) = T.tube e (toHalf p.1, p.2) :=
  T.isEmbedding_tube.injective.extend_apply _ _ ⟨e, p⟩

theorem continuousAt_toHalf {d : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hd : ‖d.1‖ ≠ 0) :
    ContinuousAt toHalf d := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  exact ((continuous_const.mul continuous_subtype_val.norm).continuousAt.inv₀
    (mul_ne_zero two_ne_zero hd)).smul continuous_subtype_val.continuousAt

theorem continuousOn_push :
    ContinuousOn (push T) {x | ∃ e p, T.tube e p = x ∧ ‖p.1.1‖ ≠ 0} := by
  have h : {x | ∃ e p, T.tube e p = x ∧ ‖p.1.1‖ ≠ 0} =
      (fun z : Σ _ : E, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval =>
        T.tube z.1 z.2) '' {z | ‖z.2.1.1‖ ≠ 0} := by
    ext x
    exact ⟨fun ⟨e, p, hx, hp⟩ => ⟨⟨e, p⟩, hp, hx⟩, fun ⟨z, hp, hx⟩ => ⟨z.1, z.2, hx, hp⟩⟩
  rw [h, T.isEmbedding_tube.isInducing.continuousOn_image_iff]
  rintro ⟨e, p⟩ hp
  refine ContinuousAt.continuousWithinAt (IsOpenEmbedding.sigmaMk.continuousAt_iff.1 ?_)
  have h1 : ContinuousAt (fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval =>
      (toHalf p.1, p.2)) p :=
    ((continuousAt_toHalf hp).comp continuousAt_fst).prodMk continuousAt_snd
  exact ((isEmbedding_tube T e).continuous.continuousAt.comp h1).congr
    (.of_forall fun p => (push_tube T e p).symm)

end Level

section Connected

variable {V E X : Type*} [TopologicalSpace X] (T : Published2.GraphThickening 2 V E X)

/-- The radius at the points of the boundary sphere of a 0-handle. -/
def sphereRadius (v : V) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  radius T (T.ball v (inclusion sphere_subset_closedBall u))

/-- The boundary sphere of a 0-handle without the ends of the axes of the tubes is path
connected. -/
theorem isPathConnected_sphereRadius_ne_zero (v : V) :
    IsPathConnected {u | sphereRadius T v u ≠ 0} := by
  have := T.finite_edges
  have hrank (m : ℕ) : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 2)
  have hS : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_sphere (hrank 1) 0 1
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 hS
  have hF : {u | sphereRadius T v u = 0}.Finite := by
    refine ((finite_range fun z : E × Bool => T.tube z.1 (⟨0, mem_closedBall_self zero_le_one⟩,
      if z.2 then 1 else 0)).preimage (((isEmbedding_ball T v).injective.comp
        (inclusion_injective sphere_subset_closedBall)).injOn)).subset fun u hu => ?_
    by_cases h : ∃ e p, T.tube e p = T.ball v (inclusion sphere_subset_closedBall u)
    · obtain ⟨e, p, h⟩ := h
      rw [mem_ofPred_eq, sphereRadius, ← h, radius_tube, norm_eq_zero] at hu
      obtain ⟨-, b, hb, -⟩ := tube_eq_ball h
      exact ⟨(e, b), Eq.trans (congrArg (T.tube e) (Prod.ext (Subtype.ext hu.symm) hb.symm)) h⟩
    · push Not at h
      exact absurd ((radius_of_forall_ne T h).symm.trans hu) one_ne_zero
  have : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (hS.infinite_of_nontrivial ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 1 1,
      by simp, fun h => by simpa using congrArg (fun x => x 0) h⟩).to_subtype
  obtain ⟨u, hu⟩ := hF.infinite_compl.nonempty
  exact ⟨u, hu, fun w hw => Manifold.joinedIn_compl_finite (hrank 0) hF hu hw
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩

/-- The point of the unit ball on the radius of `u` at distance `1 / (2 s)` from the centre, or `u`
itself for `s < 1 / 2`. -/
def onRadius (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(2 * max (1 / 2) s)⁻¹ • u.1, by
    have h : 1 ≤ 2 * max (1 / 2) s := by linarith [le_max_left (1 / 2) s]
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans h)]
    exact inv_le_one_of_one_le₀ h⟩

theorem continuous_onRadius {Y : Type*} [TopologicalSpace Y]
    {f : Y → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {g : Y → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun y => onRadius (f y) (g y) := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.mul (continuous_const.max hg)).inv₀ fun y => ?_).smul
    (continuous_subtype_val.comp hf)
  have h : 0 < 2 * max (1 / 2) (g y) := by linarith [le_max_left (1 / 2) (g y)]
  exact h.ne'

/-- A point of height one half for every point `u` of the boundary sphere of a 0-handle that is not
on an axis: the one on the radius of `u` if the height of `u` is more than one half, and else the
one on the end disc of a tube in the direction of `u`. -/
def levelPoint (v : V) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : X :=
  if sphereRadius T v u ≤ 1 / 2 then push T (T.ball v (inclusion sphere_subset_closedBall u))
  else T.ball v (onRadius u (sphereRadius T v u))

/-- A point of the boundary sphere at distance less than one from an axis lies on a tube that ends
at the vertex. -/
theorem exists_tube_eq {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : radius T (T.ball v y) < 1) : ∃ e b d, T.ends e b = v ∧
      T.tube e (d, if b then 1 else 0) = T.ball v y ∧ ‖d.1‖ = radius T (T.ball v y) := by
  by_cases hx : ∃ e p, T.tube e p = T.ball v y
  · obtain ⟨e, p, hx⟩ := hx
    obtain ⟨-, b, hb, hv⟩ := tube_eq_ball hx
    exact ⟨e, b, p.1, hv, hb ▸ hx, by rw [← hx, radius_tube]⟩
  · push Not at hx
    exact absurd (radius_of_forall_ne T hx) h.ne

theorem continuous_sphereRadius [T2Space X] (v : V) : Continuous (sphereRadius T v) :=
  (continuousOn_radius_ball T v).comp_continuous (continuous_inclusion _) fun u =>
    mem_sphere_zero_iff_norm.1 u.2

/-- On the circle of radius one half around an axis nothing is pushed. -/
theorem push_eq_self {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : radius T (T.ball v y) = 1 / 2) : push T (T.ball v y) = T.ball v y := by
  obtain ⟨e, b, d, -, h', hd⟩ := exists_tube_eq T (h.trans_lt (by norm_num))
  rw [← h', push_tube, toHalf_of_norm_eq (hd.trans h)]

theorem onRadius_half (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    onRadius u (1 / 2) = inclusion sphere_subset_closedBall u :=
  Subtype.ext (by simp [onRadius])

theorem coe_onRadius (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {s : ℝ} (hs : 1 / 2 ≤ s) :
    (onRadius u s).1 = (2 * s)⁻¹ • u.1 :=
  congrArg (fun t => (2 * t)⁻¹ • u.1) (max_eq_right hs)

theorem norm_onRadius (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {s : ℝ} (hs : 1 / 2 ≤ s) :
    ‖(onRadius u s).1‖ = (2 * s)⁻¹ := by
  rw [coe_onRadius u hs, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, norm_inv,
    Real.norm_of_nonneg (by linarith)]

theorem toSphere_onRadius (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    toSphere (onRadius u s) = inclusion sphere_subset_closedBall u := by
  have h : 0 < (2 * max (1 / 2) s)⁻¹ := inv_pos.2 (by linarith [le_max_left (1 / 2) s])
  refine Subtype.ext ?_
  change ‖(2 * max (1 / 2) s)⁻¹ • u.1‖⁻¹ • (2 * max (1 / 2) s)⁻¹ • u.1 = u.1
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg h.le, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]

theorem continuousOn_levelPoint [T2Space X] (v : V) :
    ContinuousOn (levelPoint T v) {u | sphereRadius T v u ≠ 0} := by
  have hr := (continuous_sphereRadius T v).comp
    (continuous_subtype_val (p := fun u => u ∈ {u | sphereRadius T v u ≠ 0}))
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le hr continuous_const ?_ ?_ fun u hu => ?_
  · refine (continuousOn_push T).comp ((isEmbedding_ball T v).continuous.comp
      ((continuous_inclusion sphere_subset_closedBall).comp continuous_subtype_val)).continuousOn
      fun u hu => ?_
    obtain ⟨e, b, d, -, h, hd⟩ := exists_tube_eq T (hu.out.trans_lt (by norm_num))
    exact ⟨e, _, h, hd ▸ u.2⟩
  · exact ((isEmbedding_ball T v).continuous.comp
      (continuous_onRadius continuous_subtype_val hr)).continuousOn
  · have hu : sphereRadius T v u = 1 / 2 := hu
    rw [push_eq_self T hu, hu, onRadius_half]

/-- The chosen points have height one half and lie in the star. -/
theorem levelPoint_mem {v : V} {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : sphereRadius T v u ≠ 0) : levelPoint T v u ∈ star T v ∩ height T ⁻¹' {1 / 2} := by
  rw [levelPoint]
  split_ifs with h
  · obtain ⟨e, b, d, rfl, h', hd⟩ := exists_tube_eq T (h.trans_lt (by norm_num))
    have hd' : ‖(toHalf d).1‖ = 1 / 2 := norm_toHalf (hd ▸ hu)
    rw [← h', push_tube]
    refine ⟨tube_mem_star T (hd'.trans_lt (by norm_num)) (by cases b <;> simp), ?_⟩
    rw [mem_preimage, height_tube, hd', mem_singleton_iff]
  · have h := not_le.1 h
    have hn := norm_onRadius u h.le
    refine ⟨ball_mem_star T (hn.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))), ?_⟩
    rw [mem_preimage, height_ball, hn, toSphere_onRadius, ← sphereRadius, mul_inv, mul_assoc,
      inv_mul_cancel₀ hu, mul_one, one_div, mem_singleton_iff]

/-- Every point of height one half of a 0-handle is one of the chosen points. -/
theorem exists_levelPoint_eq {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : height T (T.ball v y) = 1 / 2) :
    ∃ u, sphereRadius T v u ≠ 0 ∧ levelPoint T v u = T.ball v y := by
  rw [height_ball] at hy
  have h0 : y.1 ≠ 0 := fun h => by norm_num [h] at hy
  have hr : radius T (T.ball v (toSphere y)) ≠ 0 := fun h => by norm_num [h] at hy
  refine ⟨⟨(toSphere y).1, mem_sphere_zero_iff_norm.2 (norm_toSphere h0)⟩, hr, ?_⟩
  set u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨(toSphere y).1, mem_sphere_zero_iff_norm.2 (norm_toSphere h0)⟩ with hu
  have hs : sphereRadius T v u = radius T (T.ball v (toSphere y)) := rfl
  have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
  rw [levelPoint]
  split_ifs with h
  · have h1 : ‖y.1‖ = 1 := by nlinarith [norm_nonneg y.1]
    have hsy := toSphere_of_norm_eq_one h1
    rw [h1, one_mul, hsy] at hy
    exact (congrArg (fun z => push T (T.ball v z)) hsy).trans (push_eq_self T hy)
  · refine congrArg (T.ball v) (Subtype.ext ?_)
    rw [coe_onRadius u (not_le.1 h).le, hs]
    change _ • ‖y.1‖⁻¹ • y.1 = y.1
    rw [smul_smul, ← mul_inv, mul_assoc, mul_comm _ ‖y.1‖, hy]
    norm_num

/-- **The points of height one half of a star are path connected.** -/
theorem isPathConnected_level [T2Space X] (v : V) :
    IsPathConnected (star T v ∩ height T ⁻¹' {1 / 2}) := by
  have hc := (isPathConnected_sphereRadius_ne_zero T v).image' (continuousOn_levelPoint T v)
  have hsub : levelPoint T v '' {u | sphereRadius T v u ≠ 0} ⊆ star T v ∩ height T ⁻¹' {1 / 2} :=
    image_subset_iff.2 fun u hu => levelPoint_mem T hu
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have key : ∀ y, height T (T.ball v y) = 1 / 2 →
      JoinedIn (star T v ∩ height T ⁻¹' {1 / 2}) x₀ (T.ball v y) := fun y hy => by
    obtain ⟨u, hu, h⟩ := exists_levelPoint_eq T hy
    exact h ▸ (hc.joinedIn _ hx₀ _ (mem_image_of_mem _ hu)).mono hsub
  refine ⟨x₀, hsub hx₀, fun x hx => ?_⟩
  obtain ⟨hv, hh⟩ := hx
  have hh : height T x = 1 / 2 := hh
  obtain ⟨hr, hvb, hvt⟩ := (mem_star_iff T).1 hv
  by_cases hb : ∃ w y, T.ball w y = x
  · obtain ⟨w, y, rfl⟩ := hb
    obtain rfl := hvb w y rfl
    exact key y hh
  push Not at hb
  by_cases ht : ∃ e p, T.tube e p = x
  · obtain ⟨e, ⟨d, t⟩, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := hvt e _ rfl
    have hd : ‖d.1‖ = 1 / 2 := (height_tube T e (d, t)).symm.trans hh
    obtain ⟨y, -, hy⟩ := T.tube_end_mem e b d
    have hend : height T (T.ball (T.ends e b) y) = 1 / 2 :=
      (congrArg (height T) hy).trans ((height_tube T e _).trans hd)
    refine (key y hend).trans ?_
    rw [hy]
    have ht (c : Bool) : t ≠ if c then 1 else 0 := fun h => by
      obtain ⟨z, -, hz⟩ := T.tube_end_mem e c d
      exact hb _ z (hz.trans (by rw [h]))
    have hmem (s : unitInterval) (hs : s ≠ if b then 0 else 1) :
        T.tube e (d, s) ∈ star T (T.ends e b) ∩ height T ⁻¹' {1 / 2} :=
      ⟨tube_mem_star T (p := (d, s)) (hd.trans_lt (by norm_num)) hs,
        (height_tube T e (d, s)).trans hd⟩
    have hc := (isEmbedding_tube T e).continuous
    cases b with
    | false =>
      exact ⟨⟨⟨fun s => T.tube e (d, s * t), by fun_prop⟩, by simp, by simp⟩, fun s =>
        hmem _ fun h => ht true (le_antisymm unitInterval.le_one' (h ▸ unitInterval.mul_le_right))⟩
    | true =>
      refine ⟨⟨⟨fun s => T.tube e (d, unitInterval.symm (s * unitInterval.symm t)), by fun_prop⟩,
        by simp, by simp⟩, fun s => hmem _ fun h => ht false ?_⟩
      have h1 : s * unitInterval.symm t = 1 := unitInterval.symm_eq_zero.1 h
      exact unitInterval.symm_eq_one.1
        (le_antisymm unitInterval.le_one' (h1 ▸ unitInterval.mul_le_right))
  · push Not at ht
    rw [height_of_forall_ne T hb, radius_of_forall_ne T ht] at hh
    norm_num at hh

end Connected

end Published2.Links.GraphThickening
