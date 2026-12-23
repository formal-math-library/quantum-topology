/-
Real lifts of maps to the circle extend over isolated points.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.FlowLift

/-!
# Lifts over isolated points

A continuous map to the circle with a real lift off finitely many points of a manifold of dimension
at least two has a real lift.

## Main results

* `FurtherNotions.SuturedTransfer.exists_lift_extend`: the extended lift.
-/

open Set Filter Topology Metric

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  {u : X → Circle} {F : X → ℝ} {Z : Set X}

/-- Near an isolated point a lift off it continues to the point. -/
theorem exists_lift_near (hE : 1 < Module.rank ℝ E) (hu : Continuous u) {z : X}
    {e : OpenPartialHomeomorph X E} (hz : z ∈ e.source) {N : Set X} (hN : IsOpen N) (hzN : z ∈ N)
    (hF : ContinuousOn F (N \ {z})) (hFu : ∀ x ∈ N \ {z}, Circle.exp (F x) = u x) :
    ∃ l : X → ℝ, ContinuousAt l z ∧ Circle.exp (l z) = u z ∧ ∀ᶠ x in 𝓝 z, x ≠ z → F x = l x := by
  have hnhds : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e z) := inter_mem (e.open_target.mem_nhds
    (e.map_source hz)) ((e.continuousAt_symm (e.map_source hz)).preimage_mem_nhds
      (hN.mem_nhds (by rwa [e.left_inv hz])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hk : ∀ y ∈ ball (0 : E) r, e z + y ∈ ball (e z) r := fun y hy => by simpa using hy
  have hkc : ContinuousOn (fun y : E => e.symm (e z + y)) (ball 0 r) :=
    e.continuousOn_symm.comp (by fun_prop) fun y hy => (hball (hk y hy)).1
  obtain ⟨l, hl, hlu⟩ := exists_lift_ball (hu.comp_continuousOn hkc)
  have hne : ∀ y ∈ ball (0 : E) r \ {0}, e.symm (e z + y) ∈ N \ {z} := fun y hy => by
    refine ⟨(hball (hk y hy.1)).2, fun h => hy.2 ?_⟩
    have h1 := congrArg e h
    rwa [e.right_inv (hball (hk y hy.1)).1, add_eq_left] at h1
  have hconn : IsPreconnected (ball (0 : E) r \ {0}) := isPreconnected_ball_diff_center hE 0 r
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    simp at hE
  obtain ⟨y₀, hy₀, hy₀'⟩ : ∃ y₀ ∈ ball (0 : E) r, y₀ ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    refine ⟨(r / 2 / ‖y‖) • y, ?_, smul_ne_zero (by positivity) hy⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    linarith
  set c := F (e.symm (e z + y₀)) - l y₀ with hc
  have hconst : ∀ y ∈ ball (0 : E) r \ {0}, F (e.symm (e z + y)) - l y = c := fun y hy =>
    Circle.isCoveringMap_exp.constOn_of_comp hconn
      ((hF.comp (hkc.mono sdiff_subset) hne).sub (hl.mono sdiff_subset))
      (fun a ha b hb => by
        simp only [Pi.sub_apply, Circle.exp_sub, Function.comp_apply, hFu _ (hne a ha),
          hFu _ (hne b hb), hlu a ha.1, hlu b hb.1, div_self']) hy ⟨hy₀, hy₀'⟩
  have hc1 : Circle.exp c = 1 := by
    rw [hc, Circle.exp_sub, hFu _ (hne y₀ ⟨hy₀, hy₀'⟩), hlu y₀ hy₀, Function.comp_apply, div_self']
  refine ⟨fun x => l (e x - e z) + c, ?_, ?_, ?_⟩
  · refine (ContinuousAt.comp (f := fun x => e x - e z) ?_
      ((e.continuousAt hz).sub continuousAt_const)).add continuousAt_const
    rw [sub_self]
    exact hl.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  · beta_reduce
    rw [sub_self, Circle.exp_add, hc1, mul_one, hlu 0 (mem_ball_self hr)]
    simp [e.left_inv hz]
  · filter_upwards [e.open_source.mem_nhds hz, (e.continuousAt hz).preimage_mem_nhds
      (ball_mem_nhds _ hr)] with x hx hxr hxz
    have hy : e x - e z ∈ ball (0 : E) r \ {0} := by
      refine ⟨by simpa [dist_eq_norm] using hxr, fun h => hxz ?_⟩
      exact e.injOn hx hz (sub_eq_zero.1 h)
    rw [← hconst _ hy, add_sub_cancel, add_sub_cancel, e.left_inv hx]

/-- **Lifts extend over finitely many points.** -/
theorem exists_lift_extend [T1Space X] (hE : 1 < Module.rank ℝ E) (hZ : Z.Finite)
    (hchart : ∀ z ∈ Z, ∃ e : OpenPartialHomeomorph X E, z ∈ e.source) (hu : Continuous u)
    (hF : ContinuousOn F Zᶜ) (hFu : ∀ x ∉ Z, Circle.exp (F x) = u x) :
    ∃ G : X → ℝ, Continuous G ∧ (∀ x, Circle.exp (G x) = u x) ∧ ∀ x ∉ Z, G x = F x := by
  classical
  have h : ∀ z, ∃ l : X → ℝ, z ∈ Z → ContinuousAt l z ∧ Circle.exp (l z) = u z ∧
      ∀ᶠ x in 𝓝 z, x ≠ z → F x = l x := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨e, he⟩ := hchart z hz
      have hsub : (Z \ {z})ᶜ \ {z} ⊆ Zᶜ := fun x hx hxZ => hx.1 ⟨hxZ, hx.2⟩
      obtain ⟨l, hl⟩ := exists_lift_near hE hu he (hZ.subset sdiff_subset).isClosed.isOpen_compl
        (fun h : z ∈ Z \ {z} => h.2 rfl) (hF.mono hsub) fun x hx => hFu x (hsub hx)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose l hl using h
  refine ⟨fun x => if x ∈ Z then l x x else F x, ?_, fun x => ?_, fun x hx => if_neg hx⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ Z
    · refine (hl x hx).1.congr ?_
      filter_upwards [(hl x hx).2.2,
        (hZ.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
          (fun h : x ∈ Z \ {x} => h.2 rfl)] with y hy hyZ
      by_cases hyx : y = x
      · rw [hyx, if_pos hx]
      · rw [if_neg fun h => hyZ ⟨h, hyx⟩, hy hyx]
    · refine (hF.continuousAt (hZ.isClosed.isOpen_compl.mem_nhds hx)).congr ?_
      filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hx] with y hy using (if_neg hy).symm
  · beta_reduce
    split_ifs with hx
    exacts [(hl x hx).2.1, hFu x hx]

end FurtherNotions.SuturedTransfer
