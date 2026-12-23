import Canon.Lemmas.Topology.Pseudogroup.ReebFoliation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The leaves of the Reeb foliation of `S² × S¹`

Two points of space without the origin at the same height are sent to the same leaf.  So a closed
curve that crosses the torus leaf in both directions, a great circle of the sphere, meets every
leaf, though the foliation has no closed transversal with this property.
-/

namespace FurtherNotions

open Topology Topology.Pseudogroup Set Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_reebSpace

/-- The point of `S² × S¹` that a point of space without the origin stands for: its direction, and
the logarithm of its norm as an angle. -/
noncomputable def reebPoint (x : ReebSpace) : ReebSphere × Circle :=
  (reebDirection x, Circle.exp (Real.log ‖x‖))

/-- Near a point of space other than the origin some chart of the foliation reads the given
coordinates. -/
theorem eventually_reebChart_reebPoint {x₀ : ReebSpace} (h₀ : x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, reebPoint x ∈ (reebChart (Real.log ‖x₀‖)).source ∧
      reebChart (Real.log ‖x₀‖) (reebPoint x) = reebSplit x := by
  set a := Real.log ‖x₀‖ with ha
  have hlog : ContinuousAt (fun x : ReebSpace => Real.log ‖x‖) x₀ :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h₀)
  filter_upwards [hlog.eventually (Ioo_mem_nhds (show a - Real.pi < a by linarith [Real.pi_pos])
    (show a < a + Real.pi by linarith [Real.pi_pos])), isOpen_ne.mem_nhds h₀] with x hx hx0
  have hsrc : Circle.exp (Real.log ‖x‖) ∈ (angleBranch a).source := (angleBranch a).map_target hx
  refine ⟨mem_source_reebChart.2 hsrc, ?_⟩
  show reebSplit (Real.exp (angleBranch a (Circle.exp (Real.log ‖x‖))) •
    (reebDirection x : ReebSpace)) = _
  rw [show angleBranch a (Circle.exp (Real.log ‖x‖)) = Real.log ‖x‖ from
    (angleBranch a).right_inv hx, coe_reebDirection hx0, Real.exp_log (norm_pos_iff.2 hx0),
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]

/-- Points of space at one height stand for points of one leaf. -/
theorem reebPoint_mem_leaf {x y : ReebSpace} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : reebHeight y = reebHeight x) : reebPoint y ∈ leaf reebFoliation (reebPoint x) := by
  -- nearby points at one height lie on one leaf
  have hnear : ∀ z : ReebSpace, z ≠ 0 → ∀ᶠ w in 𝓝 z, reebHeight w = reebHeight z →
      reebPoint w ∈ leaf reebFoliation (reebPoint z) := by
    intro z hz
    have he := eventually_reebChart_reebPoint hz
    set φ := reebChart (Real.log ‖z‖)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source he.self_of_nhds.1)
    filter_upwards [he, reebSplit.continuous.continuousAt.eventually
      (Metric.ball_mem_nhds (reebSplit z) hr)] with w hw hwb hh
    refine mem_leaf_of_mem_box (reebChart_mem_charts _) hball he.self_of_nhds.1 hw.1
      (Metric.mem_ball_self hr) ?_ ?_
    · rw [hw.2, he.self_of_nhds.2]; exact hwb
    · rw [hw.2, he.self_of_nhds.2]
      have h0 : (reebSplit w).2 0 = (reebSplit z).2 0 := hh
      rw [← coordOne_apply_zero (reebSplit w).2, h0, coordOne_apply_zero]
  -- the points at one height, without the origin, are connected
  set S : Set ReebSpace := {z | z ≠ 0 ∧ reebHeight z = reebHeight x} with hS
  have hconn : IsPreconnected S := by
    set c := reebHeight x with hc
    have hA : IsPreconnected {v : EuclideanSpace ℝ (Fin (3 - 1)) | c = 0 → v ≠ 0} := by
      by_cases h0 : c = 0
      · have h2 : {v : EuclideanSpace ℝ (Fin (3 - 1)) | c = 0 → v ≠ 0} = {0}ᶜ := by
          ext v; simp [h0]
        rw [h2]
        refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
        rw [← Module.finrank_eq_rank]
        norm_num
      · have h2 : {v : EuclideanSpace ℝ (Fin (3 - 1)) | c = 0 → v ≠ 0} = univ := by
          ext v; simp [h0]
        rw [h2]
        exact isPreconnected_univ
    have hS' : S = (fun v => reebSplit.symm (v, coordOne c)) ''
        {v : EuclideanSpace ℝ (Fin (3 - 1)) | c = 0 → v ≠ 0} := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        have h1 : (reebSplit z).2 = coordOne c := by
          rw [← coordOne_apply_zero (reebSplit z).2]; exact congrArg coordOne hz'
        refine ⟨(reebSplit z).1, fun h0 h2 => hz ?_, ?_⟩
        · rw [h0, map_zero] at h1
          exact reebSplit.injective (by rw [map_zero]; exact Prod.ext h2 h1)
        · simp only [← h1, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun h0 => ?_, ?_⟩
        · rw [← map_zero reebSplit.symm, reebSplit.symm.injective.eq_iff, Prod.mk_eq_zero] at h0
          exact hv (coordOne.injective (h0.2.trans (map_zero _).symm)) h0.1
        · simp only [reebHeight, ContinuousLinearEquiv.apply_symm_apply]
          rfl
    rw [hS']
    exact hA.image _ (by fun_prop)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
  have hloc : IsLocallyConstant fun z : S => leaf reebFoliation (reebPoint z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hnear z z.2.1)] with w hw
    exact leaf_eq_of_mem (hw (w.2.2.trans z.2.2.symm))
  have := hloc.apply_eq_of_preconnectedSpace ⟨y, hy, h⟩ ⟨x, hx, rfl⟩
  exact this ▸ mem_leaf_self _ _

/-- A great circle of the sphere meets every leaf of the Reeb foliation of `S² × S¹`. -/
theorem exists_closed_curve_through_leaves_reebFoliation :
    ∃ γ : ℝ → ReebSphere × Circle, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1)) 1 γ ∧
      Function.Periodic γ 1 ∧ ∀ p, ∃ t, γ t ∈ leaf reebFoliation p := by
  set e₁ : EuclideanSpace ℝ (Fin (3 - 1)) := EuclideanSpace.single 0 1 with he₁
  have he₁0 : e₁ ≠ 0 := fun h => by simpa [he₁] using congrArg norm h
  -- a closed curve in a vertical plane, around the origin
  set v : ℝ → ReebSpace := fun t => reebSplit.symm
    (Real.cos (2 * Real.pi * t) • e₁, coordOne (Real.sin (2 * Real.pi * t))) with hv
  have hv0 : ∀ t, v t ≠ 0 := fun t h => by
    rw [hv, ← map_zero reebSplit.symm] at h
    have h1 := Prod.mk_eq_zero.1 (reebSplit.symm.injective h)
    have h2 := (smul_eq_zero.1 h1.1).resolve_right he₁0
    have h3 : Real.sin (2 * Real.pi * t) = 0 := coordOne.injective (h1.2.trans (map_zero _).symm)
    have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [h2, h3] at h4
    norm_num at h4
  have hvs : ContDiff ℝ ∞ v := reebSplit.symm.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).prodMk
      (coordOne.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hvp : ∀ t, v (t + 1) = v t := fun t => by
    simp only [hv, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hheight : ∀ t, reebHeight (reebDirection (v t)) = Real.sin (2 * Real.pi * t) / ‖v t‖ := by
    intro t
    rw [reebHeight, coe_reebDirection (hv0 t), map_smul, hv, ContinuousLinearEquiv.apply_symm_apply,
      div_eq_inv_mul]
    rfl
  have hcont : Continuous fun t => reebHeight (reebDirection (v t)) := by
    simp only [hheight]
    exact (by fun_prop : Continuous fun t => Real.sin (2 * Real.pi * t)).div hvs.continuous.norm
      fun t => norm_ne_zero_iff.2 (hv0 t)
  refine ⟨fun t => (reebDirection (v t), 1), ?_, fun t => by simp only [hvp], fun p => ?_⟩
  · refine ContMDiff.prodMk ?_ contMDiff_const
    exact ((contMDiffOn_reebDirection.comp_contMDiff hvs.contMDiff fun t => hv0 t).of_le
      (by simp))
  -- the point as one of space, and its height
  set x : ReebSpace := Real.exp (Complex.arg (p.2 : ℂ)) • (p.1 : ReebSpace) with hx
  have hx0 : x ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)
  have hpoint : ∀ (r : ℝ) (s : ReebSphere), reebPoint (Real.exp r • (s : ReebSpace)) =
      (s, Circle.exp r) := fun r s => by
    have h1 := reebPolar.left_inv (mem_univ (s, r) : (s, r) ∈ reebPolar.source)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Prod.ext h2 (congrArg Circle.exp h3)
  have hpx : reebPoint x = p := by
    rw [hx, hpoint, Circle.exp_arg]
  set c := reebHeight x with hc
  set m := reebHeight (reebDirection (v (1 / 4))) with hm
  have hm1 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have hm2 : 2 * Real.pi * (-(1 / 4)) = -(Real.pi / 2) := by ring
  have hmpos : 0 < m := by
    rw [hm, hheight, hm1, Real.sin_pi_div_two]
    exact one_div_pos.2 (norm_pos_iff.2 (hv0 _))
  have hneg : reebHeight (reebDirection (v (-(1 / 4)))) = -m := by
    have h1 : v (-(1 / 4)) = -v (1 / 4) := by
      simp only [hv, hm1, hm2, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two, zero_smul, map_neg, ← map_neg reebSplit.symm, Prod.neg_mk, neg_zero]
    rw [hm, hheight, hheight, h1, norm_neg, hm1, hm2, Real.sin_neg, neg_div]
  -- some copy of the height under the scalings is met by the curve
  obtain ⟨k, hk⟩ : ∃ k : ℕ, |c| * Real.exp (-(k * (2 * Real.pi))) ≤ m := by
    have h1 : Tendsto (fun k : ℕ => |c| * Real.exp (-(k * (2 * Real.pi)))) atTop (𝓝 (|c| * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
        Real.two_pi_pos)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds hmpos)).exists
  have hk' : c * Real.exp (-(k * (2 * Real.pi))) ∈ Icc (-m) m := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, Real.abs_exp]; exact hk
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (-(1 / 4) : ℝ) ≤ 1 / 4 by norm_num)
    hcont.continuousOn (show _ ∈ Icc _ _ by rw [hneg]; exact hk')
  refine ⟨t, ?_⟩
  have hy : reebPoint (Real.exp (k * (2 * Real.pi)) • (reebDirection (v t) : ReebSpace)) =
      (reebDirection (v t), 1) := by
    rw [hpoint]
    exact Prod.ext rfl (Circle.exp_eq_one.2 ⟨k, by push_cast; ring⟩)
  show (reebDirection (v t), 1) ∈ leaf reebFoliation p
  rw [← hy, ← hpx]
  refine reebPoint_mem_leaf hx0
    (smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere _)) ?_
  replace ht : reebHeight (reebDirection (v t)) = _ := ht
  have h1 : reebHeight (Real.exp (k * (2 * Real.pi)) • (reebDirection (v t) : ReebSpace)) =
      Real.exp (k * (2 * Real.pi)) * reebHeight (reebDirection (v t)) := by
    simp only [reebHeight, map_smul]; rfl
  rw [h1, ht, mul_comm c, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end FurtherNotions
