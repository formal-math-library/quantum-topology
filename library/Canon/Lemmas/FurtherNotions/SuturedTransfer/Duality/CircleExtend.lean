/-
Maps to the circle extend over points of a three-manifold.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Maps to the circle extend over isolated points

A map to the circle that is continuous off finitely many points of a space that is Euclidean of
dimension three near them becomes continuous after a change close to the points, since its
restriction to a small sphere has a real lift.

## Main results

* `FurtherNotions.SuturedTransfer.exists_circleMap_eq_off`: the changed map.
-/

open Set Filter Topology Metric

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Z O : Set X} {u : X → Circle}

/-- A continuous map to the circle is the exponential of a continuous real function if its domain is
simply connected and locally path connected. -/
theorem exists_forall_exp_eq {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (v : C(A, Circle)) :
    ∃ l : C(A, ℝ), ∀ a, Circle.exp (l a) = v a :=
  have a : A := Classical.choice PathConnectedSpace.nonempty
  have ⟨_, hx⟩ := Circle.exp_surjective (v a)
  have ⟨l, hl, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v a _ hx
  ⟨l, congrFun hl.2⟩

/-- A continuous map from a sphere in three-space to the circle is the exponential of a continuous
real function on the whole space. -/
theorem exists_lift_sphere {u : EuclideanSpace ℝ (Fin 3) → Circle} {y : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (hu : ContinuousOn u (sphere y r)) :
    ∃ l : C(EuclideanSpace ℝ (Fin 3), ℝ), ∀ x ∈ sphere y r, Circle.exp (l x) = u x := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hk : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, y + r • (s : _) ∈ sphere y r :=
    fun s => by simp [norm_smul, abs_of_pos hr]
  obtain ⟨L, hLu⟩ := exists_forall_exp_eq
    ⟨_, hu.comp_continuous (f := fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => y + r • (s : _))
      (by fun_prop) hk⟩
  have hk' : ∀ x : sphere y r, r⁻¹ • ((x : EuclideanSpace ℝ (Fin 3)) - y) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, ← dist_eq_norm, x.2, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  obtain ⟨l, hl⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    (⟨fun x : sphere y r => L ⟨_, hk' x⟩, L.continuous.comp (by fun_prop)⟩ : C(sphere y r, ℝ))
  refine ⟨l, fun x hx => ?_⟩
  have h1 := hLu ⟨_, hk' ⟨x, hx⟩⟩
  have h2 := DFunLike.congr_fun hl ⟨x, hx⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at h2
  rw [h2, h1]
  simp [smul_smul, hr.ne']

/-- The change near one point. -/
theorem exists_circleMap_eq_off_singleton {z : X}
    {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))} (hz : z ∈ e.source) (hO : IsOpen O)
    (hzO : z ∈ O) (hu : ContinuousOn u (O \ {z})) :
    ∃ u' : X → Circle, ContinuousOn u' O ∧ ∀ x ∉ O, u' =ᶠ[𝓝 x] u := by
  classical
  have hnhds : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e z) := inter_mem (e.open_target.mem_nhds
    (e.map_source hz)) ((e.continuousAt_symm (e.map_source hz)).preimage_mem_nhds
      (hO.mem_nhds (by rwa [e.left_inv hz])))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  obtain ⟨l, hl⟩ := exists_lift_sphere (u := u ∘ e.symm) hr (y := e z) (hu.comp
    (e.continuousOn_symm.mono fun y hy => (hball (sphere_subset_closedBall hy)).1) fun y hy =>
      ⟨(hball (sphere_subset_closedBall hy)).2, fun h => by
        rw [mem_sphere, ← e.right_inv (hball (sphere_subset_closedBall hy)).1,
          mem_singleton_iff.1 h, dist_self] at hy
        exact hr.ne hy⟩)
  let K := e.symm '' closedBall (e z) r
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun y hy => (hball hy).1)).isClosed
  have hKO : K ⊆ O := by
    rintro - ⟨y, hy, rfl⟩
    exact (hball hy).2
  have hKs : K ⊆ e.source := by
    rintro - ⟨y, hy, rfl⟩
    exact e.map_target (hball hy).1
  have hKi : e.source ∩ e ⁻¹' ball (e z) r ⊆ interior K :=
    interior_maximal (fun x hx => ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩)
      (e.isOpen_inter_preimage isOpen_ball)
  refine ⟨K.piecewise (fun x => Circle.exp (l (e x))) u, ContinuousOn.piecewise ?_ ?_ ?_,
    fun x hx => ?_⟩
  · rintro x ⟨-, hx⟩
    rw [hKc.frontier_eq] at hx
    obtain ⟨⟨y, hy, rfl⟩, hx⟩ := hx
    have hy' : y ∈ sphere (e z) r := by
      refine le_antisymm hy (not_lt.1 fun h => hx (hKi ⟨e.map_target (hball hy).1, ?_⟩))
      rwa [mem_preimage, e.right_inv (hball hy).1]
    rw [e.right_inv (hball hy).1, hl y hy', Function.comp_apply]
  · rw [hKc.closure_eq]
    exact (Circle.exp.continuous.comp l.continuous).comp_continuousOn
      (e.continuousOn.mono fun x hx => hKs hx.2)
  · rw [closure_compl]
    exact hu.mono fun x hx => ⟨hx.1, fun h => hx.2 (hKi ⟨h ▸ hz, by
      rw [mem_singleton_iff.1 h]
      exact mem_ball_self hr⟩)⟩
  · filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hx (hKO h)] with y hy
    exact piecewise_eq_of_notMem _ _ _ hy

/-- **Maps to the circle extend over finitely many points of a three-manifold** after a change close
to them. -/
theorem exists_circleMap_eq_off (hZ : Z.Finite)
    (hchart : ∀ z ∈ Z, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), z ∈ e.source)
    (hu : ContinuousOn u Zᶜ) (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ θ : C(X, Circle), ∀ x ∉ O, θ x = u x := by
  induction Z, hZ using Set.Finite.induction_on generalizing u with
  | empty => exact ⟨⟨u, by simpa [← continuousOn_univ] using hu⟩, fun _ _ => rfl⟩
  | @insert z Z' hz hZ' ih =>
    have hO' : IsOpen (O \ Z') := hO.sdiff hZ'.isClosed
    obtain ⟨e, he⟩ := hchart z (mem_insert z Z')
    have hzO : z ∈ O \ Z' := ⟨hZO (mem_insert z Z'), hz⟩
    obtain ⟨u', hu', huu'⟩ := exists_circleMap_eq_off_singleton he hO' hzO
      (hu.mono fun x hx h => h.elim hx.2 hx.1.2)
    have hc : ContinuousOn u' Z'ᶜ := fun x hx => by
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hxO : x ∈ O \ Z'
      · exact hu'.continuousAt (hO'.mem_nhds hxO)
      · have hxZ : x ∈ (insert z Z')ᶜ := fun h => h.elim (fun h => hxO (h ▸ hzO)) hx
        exact (hu.continuousAt ((hZ'.insert z).isClosed.isOpen_compl.mem_nhds hxZ)).congr
          (huu' x hxO).symm
    obtain ⟨θ, hθ⟩ := ih (fun w hw => hchart w (mem_insert_of_mem z hw)) hc
      ((subset_insert z Z').trans hZO)
    exact ⟨θ, fun x hx => (hθ x hx).trans (huu' x fun h => hx h.1).eq_of_nhds⟩

end FurtherNotions.SuturedTransfer
