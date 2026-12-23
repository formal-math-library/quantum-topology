/-
A handlebody whose core is not the spine of a graph model.
-/
import Canon.Lemmas.Links2.GraphHandlebody.SolidTorus
import Canon.Lemmas.Links2.Proofs.Skein.GraphHandlebody

/-!
# A handlebody that is no graph model

In a graph model (`Canon.Skein.GraphModel`) the edges leave a vertex in the directions of one plane,
so near each of its points the spine lies on a smooth surface.  In an official handlebody
(`Published2.GraphHandlebody`) they may leave it in any directions.  The tripod, a ball with three
legs along the coordinate axes, is an official handlebody whose core is not the spine of any graph
model.

## Main results

* `Published2.Links.Skein.exists_flat_of_mem_spine`: near each of its points the spine of a graph
  model lies on a smooth surface.
* `Published2.Links.Skein.spine_ne_core_tripod`: the core of the tripod is not such a spine.
-/

open Function Metric Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Skein

open Canon.Skein (GraphModel IsPositiveEmbedding portMap endSign closedSlab openSlab radialVector)

/-! ### The surface around a spine -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} (Γ : GraphModel o)

/-- A port preserves the height up to the factor `w`. -/
theorem portMap_height (w θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    portMap w θ s p 2 = w * p 2 := by
  simp [portMap, radialVector]

/-- The points of the spine in a 0-handle have height zero. -/
theorem height_eq_zero_of_ball_mem_spine {v : Γ.Vertex} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ closedBall 0 3) (h : Γ.ball v q ∈ Γ.spine) : q 2 = 0 := by
  have key : ∀ {v'} {q' : EuclideanSpace ℝ (Fin 3)}, q' ∈ closedBall 0 3 →
      Γ.ball v' q' = Γ.ball v q → q' = q := fun {v' q'} hq' h' => by
    by_cases hv : v' = v
    · subst hv
      exact (Γ.isPositiveEmbedding_ball v').1.injective h'
    · exact ((Γ.disjoint_ball v' v hv).le_bot ⟨⟨q', hq', h'⟩, ⟨q, hq, rfl⟩⟩).elim
  rcases h with (h | h) | h
  · obtain ⟨v', h⟩ := mem_iUnion.1 h
    rw [← key (by simp) (mem_singleton_iff.1 h).symm]
    rfl
  · obtain ⟨a, r, hr, h⟩ := mem_iUnion.1 h
    rw [← key ?_ h]
    · simp [radialVector]
    · rw [mem_closedBall_zero_iff, norm_smul, norm_radialVector, mul_one,
        Real.norm_of_nonneg hr.1]
      exact hr.2
  · obtain ⟨e, t, ht, h⟩ := mem_iUnion.1 h
    obtain ⟨s, -, -, hs⟩ := Γ.eq_portMap_of_ball_eq_tube v e q hq !₂[t, 0, 0]
      ⟨(abs_le.2 ht).trans (by norm_num), by simp, by simp⟩ h.symm
    rw [hs, portMap_height]
    simp

/-- The points of the spine in a slab have height zero. -/
theorem height_eq_zero_of_tube_mem_spine {e : Γ.Edge} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closedSlab) (h : Γ.tube e p ∈ Γ.spine) : p 2 = 0 := by
  have key : ∀ {v} {q : EuclideanSpace ℝ (Fin 3)}, q ∈ closedBall 0 3 → q 2 = 0 →
      Γ.ball v q = Γ.tube e p → p 2 = 0 := fun {v q} hq hq2 h' => by
    obtain ⟨s, -, -, hs⟩ := Γ.eq_portMap_of_ball_eq_tube v e q hq p hp h'
    rw [hs, portMap_height] at hq2
    exact (mul_eq_zero.1 hq2).resolve_left Γ.width_pos.ne'
  rcases h with (h | h) | h
  · obtain ⟨v', h⟩ := mem_iUnion.1 h
    exact key (by simp) rfl (mem_singleton_iff.1 h).symm
  · obtain ⟨a, r, hr, h⟩ := mem_iUnion.1 h
    refine key ?_ ?_ h
    · rw [mem_closedBall_zero_iff, norm_smul, norm_radialVector, mul_one,
        Real.norm_of_nonneg hr.1]
      exact hr.2
    · simp [radialVector]
  · obtain ⟨e', t, ht, h⟩ := mem_iUnion.1 h
    have hs : (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ closedSlab :=
      ⟨(abs_le.2 ht).trans (by norm_num), by simp, by simp⟩
    by_cases he : e' = e
    · subst he
      rw [← (Γ.isPositiveEmbedding_tube e').1.injective h]
      rfl
    · exact ((Γ.disjoint_tube e' e he).le_bot ⟨⟨_, hs, h⟩, ⟨p, hp, rfl⟩⟩).elim

/-- **Near each of its points the spine of a graph model lies on a surface**, the plane of height
zero of some coordinates of space. -/
theorem exists_flat_of_mem_spine {m : M} (hm : m ∈ Γ.spine) : ∃ φ q, IsPositiveEmbedding o φ ∧
    φ q = m ∧ ∀ᶠ p in 𝓝 q, φ p ∈ Γ.spine → p 2 = 0 := by
  have hball : ∀ {v} {q : EuclideanSpace ℝ (Fin 3)}, q ∈ ball 0 3 → Γ.ball v q = m →
      ∃ φ q, IsPositiveEmbedding o φ ∧ φ q = m ∧ ∀ᶠ p in 𝓝 q, φ p ∈ Γ.spine → p 2 = 0 :=
    fun {v q} hq h => ⟨_, q, Γ.isPositiveEmbedding_ball v, h, by
      filter_upwards [isOpen_ball.mem_nhds hq] with p hp h'
      exact height_eq_zero_of_ball_mem_spine Γ (ball_subset_closedBall hp) h'⟩
  have htube : ∀ {e} {t : ℝ}, |t| ≤ 1 → Γ.tube e !₂[t, 0, 0] = m →
      ∃ φ q, IsPositiveEmbedding o φ ∧ φ q = m ∧ ∀ᶠ p in 𝓝 q, φ p ∈ Γ.spine → p 2 = 0 :=
    fun {e t} ht h => ⟨_, _, Γ.isPositiveEmbedding_tube e, h, by
      have ho : IsOpen openSlab := by
        simp only [openSlab, ofPred_and]
        exact ((isOpen_lt (by fun_prop) continuous_const)).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const))
      filter_upwards [ho.mem_nhds (show !₂[t, 0, 0] ∈ openSlab from
        ⟨ht.trans_lt (by norm_num), by simp, by simp⟩)] with p hp h'
      exact height_eq_zero_of_tube_mem_spine Γ (openSlab_subset hp) h'⟩
  rcases hm with (hm | hm) | hm
  · obtain ⟨v, hm⟩ := mem_iUnion.1 hm
    exact hball (by simp) (mem_singleton_iff.1 hm).symm
  · obtain ⟨⟨e, b⟩, r, hr, rfl⟩ := mem_iUnion.1 hm
    rcases hr.2.lt_or_eq with h | rfl
    · refine hball ?_ rfl
      rw [mem_ball_zero_iff, norm_smul, norm_radialVector, mul_one, Real.norm_of_nonneg hr.1]
      exact h
    · exact htube (by cases b <;> simp [endSign]) (tube_axis Γ e b)
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hm
    exact htube (abs_le.2 ht) rfl

end Flat

/-! ### The tripod -/

open SolidTorusModel Real

namespace Tripod

/-- The rotation of space that permutes the axes cyclically and brings the first one to the `i`-th
one. -/
def turn (i : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight i)

/-- The rotation in coordinates. -/
theorem turn_apply (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : turn i x j = x (j - i) := by
  simp [turn, Equiv.piCongrLeft', sub_eq_add_neg]

/-- The rotation preserves orientation. -/
theorem preservesAt_turn (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (turn i) x := by
  refine preservesAt_of_det_pos (Matrix.of fun j k => if k = j - i then 1 else 0) (fun j => ?_) ?_
  · simp only [turn_apply]
    refine (EuclideanSpace.proj (j - i) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.congr_fderiv ?_
    ext y
    simp
  · have h1 : (-1 : Fin 3) = 2 := rfl
    have h2 : (-2 : Fin 3) = 1 := rfl
    fin_cases i <;> simp [Matrix.det_fin_three, h1, h2]

/-- The centres of the four balls: the origin and a point on every axis. -/
def centre (v : Option (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v.elim 0 fun i => EuclideanSpace.single i (2 * π)

/-- Two different centres are further apart than two. -/
theorem eq_of_centre_add_eq {v v' : Option (Fin 3)} {x x' : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (h : centre v + x = centre v' + x') : v = v' := by
  have hπ := pi_gt_three
  have hc : ∀ {z : EuclideanSpace ℝ (Fin 3)} (i : Fin 3), ‖z‖ ≤ 1 → |z i| ≤ 1 := fun i hz =>
    (PiLp.norm_apply_le _ i).trans hz
  have key : ∀ (i : Fin 3) {v : Option (Fin 3)} {x x' : EuclideanSpace ℝ (Fin 3)}, ‖x‖ ≤ 1 →
      ‖x'‖ ≤ 1 → centre (some i) + x = centre v + x' → v = some i := fun i v x x' hx hx' h => by
    have h1 := congrArg (fun z => z i) h
    have h2 := abs_le.1 (hc i hx)
    have h3 := abs_le.1 (hc i hx')
    by_contra hv
    have h4 : centre v i = 0 := by
      cases v with
      | none => rfl
      | some j => simpa [centre] using fun h : i = j => hv (congrArg some h.symm)
    simp only [PiLp.add_apply, h4] at h1
    simp [centre] at h1
    linarith
  cases v with
  | some i => exact (key i hx hx' h).symm
  | none =>
    cases v' with
    | some i => exact key i hx' hx h.symm
    | none => rfl

/-- A leg of the tripod stays near its axis. -/
theorem abs_turn_stretch_le {i j : Fin 3} (hij : j ≠ i) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) : |turn i (stretch p) j| ≤ 1 / 2 := by
  have h1 : |p 1 / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    have : |p 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (p 2)])
    linarith
  have h2 : |p 2 / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    have : |p 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (p 1)])
    linarith
  rw [turn_apply]
  have h : j - i = 1 ∨ j - i = 2 := by
    have : j - i ≠ 0 := sub_ne_zero.2 hij
    omega
  rcases h with h | h <;> rw [h]
  exacts [h1, h2]

/-- A leg of the tripod keeps away from the other two. -/
theorem half_lt_turn_stretch {i : Fin 3} {p : EuclideanSpace ℝ (Fin 3)} (hp0 : |p 0| ≤ 1)
    (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) : 1 / 2 < turn i (stretch p) i := by
  have hπ := pi_gt_three
  have h1 : 1 / 2 < √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) := lt_sqrt_of_sq_lt (by linarith)
  have h2 := (sqrt_bounds hp).2
  rw [turn_apply, sub_self]
  change 1 / 2 < π + p 0 * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4))
  nlinarith [(abs_le.1 hp0).1]

/-- The ends of a leg lie on the unit spheres around the two centres. -/
theorem exists_turn_stretch_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1)
    (i : Fin 3) {b : Bool} (hb : p 0 = if b then 1 else -1) : ∃ x : EuclideanSpace ℝ (Fin 3),
      ‖x‖ = 1 ∧ centre (if b then some i else none) + x = turn i (stretch p) := by
  have hs : √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) ^ 2 = 1 - (p 1 ^ 2 + p 2 ^ 2) / 4 :=
    sq_sqrt (by linarith)
  have hc : centre (if b then some i else none) =
      turn i (EuclideanSpace.single 0 (if b then 2 * π else 0)) := by
    rw [turn, LinearIsometryEquiv.piLpCongrLeft_single]
    cases b
    · ext j
      simp [centre]
    · simp [centre]
  refine ⟨turn i (stretch p - EuclideanSpace.single 0 (if b then 2 * π else 0)), ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [Fin.sum_univ_three, norm_eq_abs, sq_abs]
    cases b <;> simp [stretch, hb] <;> linear_combination hs
  · rw [hc, ← map_add, add_sub_cancel]

/-- A leg of the tripod meets the balls in its end discs only. -/
theorem abs_eq_one_of_turn_stretch_eq {i : Fin 3} {v : Option (Fin 3)}
    {p x : EuclideanSpace ℝ (Fin 3)} (hp0 : |p 0| ≤ 1) (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) (hx : ‖x‖ ≤ 1)
    (h : turn i (stretch p) = centre v + x) : |p 0| = 1 := by
  have hπ := pi_gt_three
  have hn : ‖(turn i).symm x‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  cases v with
  | none =>
    refine abs_eq_one_of_bend_stretch_eq hp0 hp hn (congrArg bend ?_)
    rw [← (turn i).symm_apply_apply (stretch p), h]
    simp [centre]
  | some j =>
    by_cases hj : j = i
    · subst hj
      refine abs_eq_one_of_bend_stretch_eq hp0 hp hn ?_
      have h1 : stretch p = EuclideanSpace.single 0 (2 * π) + (turn j).symm x := by
        refine (turn j).injective ?_
        rw [h, map_add, LinearIsometryEquiv.apply_symm_apply, turn,
          LinearIsometryEquiv.piLpCongrLeft_single]
        simp [centre]
      rw [h1]
      simp [bend, add_comm (2 * π)]
    · have h1 := abs_le.1 (abs_turn_stretch_le hj hp)
      rw [h] at h1
      have h2 := abs_le.1 ((PiLp.norm_apply_le x j).trans hx)
      simp [centre] at h1
      linarith

/-- A translation preserves orientation. -/
theorem preservesAt_const_add (c x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y => c + y) x := by
  refine preservesAt_of_det_pos 1 (fun i => ?_) (by simp)
  refine ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_add
    (c i)).congr_fderiv ?_
  ext y
  simp [Matrix.one_apply]

/-- A leg of the tripod preserves orientation. -/
theorem preservesAt_turn_stretch (i : Fin 3) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 1 ^ 2 + p 2 ^ 2 < 4) : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (turn i ∘ stretch) p :=
  (preservesAt_turn i _).comp (preservesAt_stretch hp)
    (mdifferentiableAt_iff_differentiableAt.2 (turn i).differentiableAt)
    (mdifferentiableAt_iff_differentiableAt.2 ((contDiffAt_stretch hp).differentiableAt (by simp)))

/-- The standard 1-handle in coordinates. -/
theorem mem_oneHandle_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ oneHandle ↔ |p 0| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
  rw [oneHandle, mem_ofPred_eq, mem_closedBall_plane, mem_closedBall_zero_iff, norm_eq_abs]

end Tripod

open Tripod

/-- **The tripod**: four balls in space, one around the origin and one on every axis, and three
legs along the axes. -/
def tripod : GraphHandlebody (Manifold.Orientation.euclidean 3) (Option (Fin 3)) (Fin 3) where
  ends i b := if b then some i else none
  ball v x := centre v + x
  tube i := turn i ∘ stretch
  finite_vertices := inferInstance
  finite_edges := inferInstance
  isLocalDiffeomorphOn_ball v x := isLocalDiffeomorphAt_of_preservesAt
    (preservesAt_const_add _ _) (.of_forall fun _ => contDiffAt_const.add contDiffAt_id)
  preservesAt_ball v x _ := preservesAt_const_add _ x
  ball_inj v v' x hx x' hx' h := by
    rw [mem_closedBall_zero_iff] at hx hx'
    obtain rfl := eq_of_centre_add_eq hx hx' h
    exact ⟨rfl, add_left_cancel h⟩
  isLocalDiffeomorphOn_tube i p := by
    have hp : p.1 1 ^ 2 + p.1 2 ^ 2 < 4 := (mem_oneHandle_iff.1 p.2).2.trans_lt (by norm_num)
    have ho : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 + q 2 ^ 2 < 4} :=
      isOpen_lt (by fun_prop) continuous_const
    refine isLocalDiffeomorphAt_of_preservesAt (preservesAt_turn_stretch i hp) ?_
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (turn i).contDiff.contDiffAt.comp q (contDiffAt_stretch hq)
  preservesAt_tube i p hp :=
    preservesAt_turn_stretch i ((mem_oneHandle_iff.1 hp).2.trans_lt (by norm_num))
  tube_inj i j p hp q hq h := by
    rw [mem_oneHandle_iff] at hp hq
    have hij : i = j := by
      by_contra hij
      have h1 := half_lt_turn_stretch (i := i) hp.1 hp.2
      rw [show turn i (stretch p) = turn j (stretch q) from h] at h1
      exact h1.not_ge ((le_abs_self _).trans (abs_turn_stretch_le hij hq.2))
    subst hij
    exact ⟨rfl, bend_stretch_injOn hp.1 hp.2 hq.1 hq.2 (congrArg bend ((turn i).injective h))⟩
  tube_end_mem i b p hp hb := by
    obtain ⟨x, hx, h⟩ := exists_turn_stretch_eq (mem_oneHandle_iff.1 hp).2 i hb
    exact ⟨x, mem_sphere_zero_iff_norm.2 hx, h⟩
  abs_eq_one_of_tube_eq_ball i v p hp x hx h := by
    rw [mem_oneHandle_iff] at hp
    exact abs_eq_one_of_turn_stretch_eq hp.1 hp.2 (mem_closedBall_zero_iff.1 hx) h

/-- The core of the tripod contains the beginnings of all three axes. -/
theorem smul_single_mem_core_tripod (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • EuclideanSpace.single i (1 : ℝ) ∈ tripod.core := by
  refine Or.inr ⟨i, false, EuclideanSpace.single i 1, by simp, t, ht, ?_, ?_⟩
  · have h : stretch (EuclideanSpace.single 0 (-1)) = EuclideanSpace.single 0 1 := by
      ext j
      fin_cases j <;> simp [stretch]
    change centre none + _ = turn i (stretch _)
    simp only [Bool.false_eq_true, if_false]
    rw [h, turn, LinearIsometryEquiv.piLpCongrLeft_single]
    simp [centre]
  · change _ = centre none + _
    simp [centre]

/-- **The core of the tripod is not the spine of any graph model**, because its legs leave the
origin in three independent directions. -/
theorem spine_ne_core_tripod {o : Canon.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (Γ : GraphModel o) : Γ.spine ≠ tripod.core := by
  intro h
  have hmem : ∀ (i : Fin 3), ∀ t ∈ Icc (0 : ℝ) 1,
      t • EuclideanSpace.single i (1 : ℝ) ∈ Γ.spine := fun i t ht =>
    h ▸ smul_single_mem_core_tripod i ht
  obtain ⟨φ, q, hφ, hq, hflat⟩ := exists_flat_of_mem_spine Γ (m := 0)
    (by simpa using hmem 0 0 (by simp))
  have hd : HasFDerivAt φ (fderiv ℝ φ q) q :=
    (contMDiff_iff_contDiff.1 hφ.2.1).differentiable (by simp) q |>.hasFDerivAt
  have hb : Bijective (fderiv ℝ φ q) := by
    have h := hφ.bijective_mfderiv q
    rwa [mfderiv_eq_fderiv] at h
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective (fderiv ℝ φ q).toLinearMap hb).toContinuousLinearEquiv
  let f := hφ.1.toOpenPartialHomeomorph φ
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ f.target := ⟨q, trivial, hq⟩
  have hf0 : f.symm 0 = q := by
    rw [← hq]
    exact f.left_inv trivial
  have hsymm : HasFDerivAt f.symm (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) 0 :=
    f.hasFDerivAt_symm h0 (hf0 ▸ hd)
  have key : ∀ i : Fin 3, A.symm (EuclideanSpace.single i 1) 2 = 0 := fun i => by
    have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => f.symm (t • EuclideanSpace.single i 1) 2)
        (A.symm (EuclideanSpace.single i 1) 2) 0 :=
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (hsymm.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici)
    have h3 : Tendsto (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
      simpa using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto f.symm (𝓝 0) (𝓝 q) := hf0 ▸ hsymm.continuousAt.tendsto
    filter_upwards [h3.eventually (f.open_target.mem_nhds h0), (h4.comp h3).eventually hflat,
      Icc_mem_nhdsGE one_pos] with t h5 h6 h7
    refine h6 ?_
    rw [comp_apply, show φ (f.symm _) = _ from f.right_inv h5]
    exact hmem i t h7
  have hA : ∀ y, A.symm y 2 = 0 := fun y => by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
    simp [key]
  simpa using hA (A (EuclideanSpace.single 2 1))

/-- So the tripod has no slabs, and neither has any other official handlebody with the same core. -/
theorem core_ne_core_tripod {V W : Type} {R : ℝ} (hR : 0 < R)
    {o : Canon.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {G : GraphHandlebody (Manifold.Orientation.ofOther o) V W} (S : Slabs R G) :
    G.core ≠ tripod.core := fun h => spine_ne_core_tripod S.graphModel <|
  (core_handlebody S.graphModel hR).symm.trans <|
    (congrArg GraphHandlebody.core (handlebody_graphModel S hR)).trans h

end Published2.Links.Skein
