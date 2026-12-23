/-
The arcs of a bridge under an axis.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Bridge
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.InnerArcs

/-!
# The arcs of a bridge under an axis

The ball `FurtherProofs.SingularCube.bridge` meets the second axis in two segments.  When these
are replaced by the two arcs of the other smoothing, the part of the axis between them is closed up
to a circle, and the rest of the axis is joined by the other arc.

## Main definitions and results

* `FurtherProofs.SingularCube.bridgeEnd`: the ends of the segments.
* `FurtherProofs.SingularCube.mem_image_bridge_ball_iff`: the two segments.
* `FurtherProofs.SingularCube.bridgeArc`: the two new arcs.
* `FurtherProofs.SingularCube.notMem_image_bridge`: the ball is not near the first axis.
-/

open Set Metric Real

noncomputable section

namespace FurtherProofs.SingularCube

/-- The distance from the origin of a point of the axis whose last coordinate in the ball of the
bridge is `t`. -/
def axisHeight (t : ℝ) : ℝ := exp (3 * (2 - t)) * pictureHeight t

/-- The distance decreases. -/
theorem strictAnti_axisHeight : StrictAnti axisHeight := strictAnti_stretch

/-- The distances from the origin of the ends of the two segments of the axis in the ball. -/
def bridgeEnd (b : Bool) : ℝ := axisHeight (arcSign b * (√3)⁻¹)

/-- The inner ends lie between the outer ends. -/
theorem bridgeEnd_lt : bridgeEnd true < bridgeEnd false := strictAnti_axisHeight <| by
  show -1 * (√3)⁻¹ < 1 * (√3)⁻¹
  linarith [(by positivity : (0 : ℝ) < (√3)⁻¹)]

/-- The arcs of the picture in the open ball. -/
private theorem norm_lt_one_iff_of_mem_longArcs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) :
    ‖p‖ < 1 ↔ |p 2| < (√3)⁻¹ := by
  have h1 := norm_le_one_iff_of_mem_longArcs hp
  refine ⟨fun h => (h1.1 h.le).lt_of_ne fun h2 => h.ne ?_, fun h => (h1.2 h.le).lt_of_ne fun h2 =>
    h.ne (abs_eq_of_norm_eq_one hp h2)⟩
  have h3 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h4 : p 2 ^ 2 = 3⁻¹ := by rw [← sq_abs, h2, inv_pow, sq_sqrt (by norm_num)]
  have h5 : pictureHeight (p 2) ^ 2 = p 2 ^ 2 := by rw [pictureHeight_eq_abs h2.ge, sq_abs]
  rw [← sq_eq_sq₀ (norm_nonneg p) one_pos.le, h3]
  rcases (mem_longArcs_iff p).1 hp with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7] <;> linarith

/-- The points of the ball on the axis. -/
private theorem abs_bridge {q : EuclideanSpace ℝ (Fin 3)} {y : ℝ} (h : bridge q = !₂[0, y, 0]) :
    |y| = axisHeight (q 2) ∧ (‖q‖ < 1 ↔ |q 2| < (√3)⁻¹) := by
  have hh := pictureHeight_pos (q 2)
  have hk : ∀ k, bridge q k = !₂[0, y, 0] k := fun k => by rw [h]
  have h3 : |q 1| = pictureHeight (q 2) := by
    rw [← abs_of_pos hh, ← sq_eq_sq_iff_abs_eq_abs]
    exact sub_eq_zero.1 ((mul_eq_zero.1 (hk 2)).resolve_left (by positivity))
  have h4 : |q 0| = |q 2| := by
    rw [show q 0 = q 1 * q 2 / pictureHeight (q 2) from sub_eq_zero.1 (hk 0), abs_div, abs_mul, h3,
      abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']
  have h5 := norm_lt_one_iff_of_mem_longArcs ((bridge_mem_iff q).1 ⟨hk 0, hk 2⟩)
  rw [LinearIsometryEquiv.norm_map] at h5
  refine ⟨?_, h5.trans (by rw [← h4]; rfl)⟩
  rw [← show exp (3 * (2 - q 2)) * q 1 = y from hk 1, abs_mul, abs_exp, h3, axisHeight]

/-- **The segments.**  The ball meets the axis in two segments. -/
theorem mem_image_bridge_ball_iff (y : ℝ) :
    !₂[0, y, 0] ∈ bridge '' ball 0 1 ↔ bridgeEnd true < |y| ∧ |y| < bridgeEnd false := by
  have ht : bridgeEnd true = axisHeight (√3)⁻¹ := congrArg _ (one_mul _)
  have hf : bridgeEnd false = axisHeight (-(√3)⁻¹) := congrArg _ (neg_one_mul _)
  rw [ht, hf]
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨h1, h2⟩ := abs_bridge he
    have h3 := abs_lt.1 (h2.1 (mem_ball_zero_iff.1 hq))
    exact h1 ▸ ⟨strictAnti_axisHeight h3.2, strictAnti_axisHeight h3.1⟩
  · rintro h
    have hc : Continuous axisHeight := by
      have := contDiff_pictureHeight.continuous
      unfold axisHeight
      fun_prop
    obtain ⟨t, ht, hty⟩ := intermediate_value_Ioo'
      (neg_lt_self (by positivity : (0 : ℝ) < (√3)⁻¹)).le hc.continuousOn h
    obtain ⟨e, he, hey⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ y = e * |y| := by
      rcases abs_cases y with h3 | h3
      · exact ⟨1, one_pow 2, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    have hh := pictureHeight_pos t
    have h3 : bridge !₂[e * t, e * pictureHeight t, t] = !₂[0, y, 0] := by
      ext k
      fin_cases k
      · show e * t - e * pictureHeight t * t / pictureHeight t = 0
        field_simp
        ring
      · show exp (3 * (2 - t)) * (e * pictureHeight t) = y
        rw [hey, ← hty, axisHeight]
        ring
      · show exp (3 * (2 - t)) ^ 2 * ((e * pictureHeight t) ^ 2 - pictureHeight t ^ 2) = 0
        rw [mul_pow, he, one_mul, sub_self, mul_zero]
    exact ⟨_, mem_ball_zero_iff.2 ((abs_bridge h3).2.2 (abs_lt.2 ht)), h3⟩

/-- The two arcs of the other smoothing in the ball of the bridge. -/
def bridgeArc (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun u => bridge !₂[arcSign b * u, u, arcSign b * pictureHeight u]) '' Icc (-(√3)⁻¹) (√3)⁻¹

/-- The arcs are the turned picture. -/
theorem image_bridge_innerArcs :
    bridge '' (Knot.saddleTurn 1 '' InstantonFloer.CubeExample.innerArcs) =
      bridgeArc true ∪ bridgeArc false := by
  have h : ∀ b u, Knot.saddleTurn 1 (pictureArc (arcSign b) u) =
      !₂[arcSign b * u, u, arcSign b * pictureHeight u] := fun b u => by
    ext k
    fin_cases k <;> rfl
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨b, u, hu, rfl⟩ := mem_innerArcs_iff_exists.1 hp
    rw [h]
    cases b
    exacts [Or.inr ⟨u, hu, rfl⟩, Or.inl ⟨u, hu, rfl⟩]
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
    exact ⟨_, ⟨_, mem_innerArcs_iff_exists.2 ⟨_, u, hu, rfl⟩, h _ _⟩, rfl⟩

/-- The arcs are compact and connected. -/
theorem isCompact_bridgeArc (b : Bool) : IsCompact (bridgeArc b) ∧ IsConnected (bridgeArc b) := by
  have hc : Continuous fun u => bridge !₂[arcSign b * u, u, arcSign b * pictureHeight u] :=
    isOrientedBall_bridge.1.continuous.comp (by
      have := contDiff_pictureHeight.continuous
      fun_prop)
  refine ⟨isCompact_Icc.image hc, (isConnected_Icc ?_).image _ hc.continuousOn⟩
  exact (neg_lt_self (by positivity : (0 : ℝ) < (√3)⁻¹)).le

/-- The arcs do not meet. -/
theorem disjoint_bridgeArc : Disjoint (bridgeArc true) (bridgeArc false) := by
  rw [disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨t, -, h⟩
  have h1 : -1 * pictureHeight t = 1 * pictureHeight u :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (injective_bridge h)
  linarith [pictureHeight_pos u, pictureHeight_pos t]

/-- The arcs end on the axis. -/
theorem end_mem_bridgeArc (b : Bool) : !₂[0, bridgeEnd b, 0] ∈ bridgeArc b := by
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  have h1 : pictureHeight (√3)⁻¹ = (√3)⁻¹ :=
    (pictureHeight_eq_abs (le_abs_self _)).trans (abs_of_pos h0)
  have h2 : pictureHeight (arcSign b * (√3)⁻¹) = (√3)⁻¹ := by
    cases b
    · rw [arcSign, if_neg (by decide), neg_one_mul, pictureHeight_neg, h1]
    · rw [arcSign, if_pos rfl, one_mul, h1]
  refine ⟨(√3)⁻¹, right_mem_Icc.2 (neg_lt_self h0).le, ?_⟩
  beta_reduce
  rw [h1]
  ext k
  fin_cases k
  · show arcSign b * (√3)⁻¹ -
      (√3)⁻¹ * (arcSign b * (√3)⁻¹) / pictureHeight (arcSign b * (√3)⁻¹) = 0
    rw [h2, mul_div_cancel_left₀ _ h0.ne', sub_self]
  · show exp (3 * (2 - arcSign b * (√3)⁻¹)) * (√3)⁻¹ = bridgeEnd b
    rw [bridgeEnd, axisHeight, h2]
  · show _ * ((√3)⁻¹ ^ 2 - pictureHeight (arcSign b * (√3)⁻¹) ^ 2) = 0
    rw [h2, sub_self, mul_zero]

/-- The first arc meets the axis only between the outer ends. -/
theorem abs_lt_of_mem_bridgeArc {y : ℝ} (h : !₂[0, y, 0] ∈ bridgeArc true) :
    |y| < bridgeEnd false := by
  obtain ⟨u, -, h1⟩ := h
  rw [(abs_bridge h1).1]
  refine strictAnti_axisHeight ?_
  show -1 * (√3)⁻¹ < 1 * pictureHeight u
  linarith [pictureHeight_pos u, (by positivity : (0 : ℝ) < (√3)⁻¹)]

/-- The second arc meets the axis only beyond the inner ends. -/
theorem lt_abs_of_mem_bridgeArc {y : ℝ} (h : !₂[0, y, 0] ∈ bridgeArc false) :
    bridgeEnd true < |y| := by
  obtain ⟨u, -, h1⟩ := h
  rw [(abs_bridge h1).1]
  refine strictAnti_axisHeight ?_
  show -1 * pictureHeight u < 1 * (√3)⁻¹
  linarith [pictureHeight_pos u, (by positivity : (0 : ℝ) < (√3)⁻¹)]

/-- The inner ends are not near the origin. -/
theorem two_le_bridgeEnd : 2 ≤ bridgeEnd true := by
  have h0 : (√3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by norm_num))
  have h1 : 4 ≤ exp (3 * (2 - (√3)⁻¹)) := by
    linarith [add_one_le_exp (3 * (2 - (√3)⁻¹))]
  have h2 := one_le_four_mul_sq_pictureHeight (√3)⁻¹
  have h3 := pictureHeight_pos (√3)⁻¹
  rw [bridgeEnd, arcSign, if_pos rfl, one_mul, axisHeight]
  nlinarith

/-- The ball of the bridge is not near the first axis. -/
theorem notMem_image_bridge {p : EuclideanSpace ℝ (Fin 3)} (h1 : |p 1| < 2) (h2 : |p 2| < 2) :
    p ∉ bridge '' closedBall 0 1 := by
  rintro ⟨q, hq, rfl⟩
  have h3 : q 2 ≤ 1 := (le_abs_self _).trans
    ((PiLp.norm_apply_le q 2).trans (mem_closedBall_zero_iff.1 hq))
  have h4 : 8 ≤ exp (3 * (2 - q 2)) := by
    have := quadratic_le_exp_of_nonneg (x := 3 * (2 - q 2)) (by linarith)
    nlinarith
  have h5 := one_le_four_mul_sq_pictureHeight (q 2)
  have h6 : bridge q 2 = bridge q 1 ^ 2 - (exp (3 * (2 - q 2)) * pictureHeight (q 2)) ^ 2 := by
    show exp (3 * (2 - q 2)) ^ 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2) =
      (exp (3 * (2 - q 2)) * q 1) ^ 2 - _
    ring
  have h7 := (sq_lt_sq₀ (abs_nonneg _) two_pos.le).2 h1
  rw [sq_abs] at h7
  have h8 : 64 ≤ exp (3 * (2 - q 2)) ^ 2 := by nlinarith
  have h9 := (abs_lt.1 h2).1
  nlinarith

end FurtherProofs.SingularCube
