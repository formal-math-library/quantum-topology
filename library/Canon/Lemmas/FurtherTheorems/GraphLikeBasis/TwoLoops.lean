/-
A handlebody of genus two round two loops and a stick.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SphereHandlebody
import Canon.Lemmas.Skein.LollipopTwoGraph

/-!
# Two loops and a stick in a handlebody

The plane without two points is an open disc with two holes.  The part of it where the product of
the distances from the two points lies between two bounds is a disc with two holes, and contains the
graph `Skein.LollipopTwoGraph.graph` of two loops and a stick.

## Main results

* `FurtherTheorems.GraphLikeBasis.TwoLoops.exists_isPlanarHandlebody`: the product of this disc and an
  interval, as a piece of the three-sphere.
-/

open scoped Manifold ContDiff Topology
open Set BordismB WRT Skein.TwicePuncturedPlane

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.TwoLoops

/-- The square of the product of the distances from the two centres, in units of its value half way
between them. -/
def cassini (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - 3) ^ 2 + (x 1 - 4 / 3) ^ 2) * ((x 0 + 3) ^ 2 + (x 1 - 4 / 3) ^ 2) / 81

/-- This function is smooth. -/
theorem contDiff_cassini : ContDiff ℝ ∞ cassini := by
  unfold cassini
  fun_prop

/-- It is positive in the region. -/
theorem cassini_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ region) : 0 < cassini x := by
  have h : ∀ b, x ≠ centre b → 0 < (x 0 - if b then 3 else -3) ^ 2 + (x 1 - 4 / 3) ^ 2 := by
    refine fun b hb => lt_of_le_of_ne (by positivity) fun h => hb ?_
    have h0 := sq_nonneg (x 0 - if b then 3 else -3)
    have h1 := sq_nonneg (x 1 - 4 / 3)
    have e0 : (x 0 - if b then 3 else -3) ^ 2 = 0 := by linarith
    have e1 : (x 1 - 4 / 3) ^ 2 = 0 := by linarith
    ext i
    fin_cases i
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e0)
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1)
  have h1 := h true hx.2
  have h2 := h false hx.1
  simp only [if_true, Bool.false_eq_true, if_false, sub_neg_eq_add] at h1 h2
  exact div_pos (mul_pos h1 h2) (by norm_num)

/-- Half way between the centres is the only critical point in the region. -/
theorem eq_one_of_fderiv_cassini_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ region)
    (h : fderiv ℝ cassini x = 0) : cassini x = 1 := by
  have hpos := cassini_pos hx
  have hi : ∀ i, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt cassini _ x := (((((hi 0).sub_const 3).pow 2).add
    (((hi 1).sub_const (4 / 3)).pow 2)).mul ((((hi 0).add_const 3).pow 2).add
      (((hi 1).sub_const (4 / 3)).pow 2))).mul_const (1 / 81 : ℝ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [cassini, div_eq_mul_inv])
  rw [hd.fderiv] at h
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[1, 0]) h
  have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[0, 1]) h
  simp at h0 h1
  have hy : x 1 - 4 / 3 = 0 := by
    refine (mul_eq_zero.1 (?_ : (x 0 ^ 2 + 9 + (x 1 - 4 / 3) ^ 2) * (x 1 - 4 / 3) = 0)).resolve_left
      (by positivity)
    linear_combination 81 / 4 * h1
  rw [hy] at h0
  have hu : (x 0 - 3) * (x 0 + 3) * x 0 = 0 := by linear_combination 81 / 4 * h0
  have hc : cassini x = ((x 0 - 3) * (x 0 + 3)) ^ 2 / 81 := by rw [cassini, hy]; ring
  rcases mul_eq_zero.1 hu with h2 | h2
  · rw [hc, h2] at hpos
    norm_num at hpos
  · rw [hc, h2]
    norm_num

/-- The function that is positive where the product of the distances is neither small nor large. -/
def rounding (x : region) : ℝ := 10 ^ 4 - cassini x - (cassini x)⁻¹

/-- The rounding is smooth. -/
theorem contMDiff_rounding : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ rounding := fun x =>
  ((contDiffAt_const.sub contDiff_cassini.contDiffAt).sub
    (contDiff_cassini.contDiffAt.inv (cassini_pos x.2).ne')).contMDiffAt.comp x
      (contMDiff_subtype_val x)

/-- The rounding has no critical points with values that are not positive. -/
theorem mfderiv_rounding_ne_zero {x : region} (hx : rounding x ≤ 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) rounding x ≠ 0 := by
  intro h
  have hpos := cassini_pos x.2
  have hd : HasFDerivAt (fun y => 10 ^ 4 - cassini y - (cassini y)⁻¹)
      (((cassini x ^ 2)⁻¹ - 1) • fderiv ℝ cassini x) x.1 := by
    have h1 := (contDiff_cassini.differentiable (by simp) x.1).hasFDerivAt
    refine ((h1.const_sub _).sub
      ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x.1 h1)).congr_fderiv ?_
    module
  have h0 : fderiv ℝ (fun y => 10 ^ 4 - cassini y - (cassini y)⁻¹) x.1 = 0 := by
    have h1 := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (Manifold.isLocalDiffeomorph_subtype_val region x) hd.differentiableAt.mdifferentiableAt).1
        ⟨(contMDiff_rounding x).mdifferentiableAt (by simp), h⟩
    have h2 := h1.2
    rw [mfderiv_eq_fderiv] at h2
    exact h2
  rw [hd.fderiv, smul_eq_zero] at h0
  have h1 : cassini x = 1 := by
    refine h0.elim (fun h0 => ?_) (eq_one_of_fderiv_cassini_eq_zero x.2)
    have h2 : cassini x ^ 2 = 1 := by rw [← inv_inv (cassini x ^ 2), sub_eq_zero.1 h0, inv_one]
    exact (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).1 h2
  rw [rounding, h1] at hx
  norm_num at hx

/-- The superlevels of the rounding are compact. -/
theorem isCompact_le_rounding (c : ℝ) : IsCompact {x | c ≤ rounding x} := by
  let K : ℝ := |10 ^ 4 - c| + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  have h1 : IsCompact {x | cassini x ≤ K} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le contDiff_cassini.continuous continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 9 * K + 9)).subset fun x hx => ?_
    have hx : cassini x ≤ K := hx
    rw [mem_closedBall_zero_iff]
    by_contra! h
    have h2 := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h2
    rw [cassini, div_le_iff₀ (by norm_num)] at hx
    obtain ⟨h3, h4⟩ := abs_le.1 (PiLp.norm_apply_le x 0)
    obtain ⟨h5, h6⟩ := abs_le.1 (PiLp.norm_apply_le x 1)
    have h7 : 81 * K < ‖x‖ ^ 2 - 9 * ‖x‖ := by nlinarith
    have h8 : 81 * K < (x 0 - 3) ^ 2 + (x 1 - 4 / 3) ^ 2 := by nlinarith
    have h9 : 81 * K < (x 0 + 3) ^ 2 + (x 1 - 4 / 3) ^ 2 := by nlinarith
    nlinarith
  have h2 : IsCompact {x | cassini x ≤ K ∧ 1 ≤ K * cassini x} :=
    h1.inter_right (isClosed_le continuous_const (continuous_const.mul contDiff_cassini.continuous))
  have h3 : {x | cassini x ≤ K ∧ 1 ≤ K * cassini x} ⊆ range ((↑) : region → _) := by
    refine fun x hx => ⟨⟨x, ?_⟩, rfl⟩
    have h : ∀ b, cassini (centre b) = 0 := fun b => by cases b <;> simp [cassini, centre]
    constructor <;> rintro rfl <;> exact absurd hx.2 (by rw [h]; norm_num)
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' h2 h3).of_isClosed_subset
    (isClosed_le continuous_const contMDiff_rounding.continuous) fun x hx => ?_
  have hx : c ≤ 10 ^ 4 - cassini x - (cassini x)⁻¹ := hx
  have hpos := cassini_pos x.2
  have h4 := inv_pos.2 hpos
  have h5 : cassini x + (cassini x)⁻¹ ≤ K :=
    (by linarith : _ ≤ 10 ^ 4 - c).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨by linarith, ?_⟩
  calc (1 : ℝ) = (cassini x)⁻¹ * cassini x := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ K * cassini x := by gcongr; linarith

/-- The graph lies where the rounding is positive. -/
theorem rounding_pos {x : region} (hx : x ∈ Skein.LollipopTwoGraph.graph.support) :
    0 < rounding x := by
  rw [Skein.LollipopTwoGraph.support_graph] at hx
  obtain ⟨⟨hx0, hx1⟩, hx2⟩ := hx
  have h1 : ∀ b : Bool, 1 / 9 ≤ (x.1 0 - if b then 3 else -3) ^ 2 + (x.1 1 - 4 / 3) ^ 2 := by
    intro b
    have h : x.1 ∉ hole b := fun h => hx2 (by cases b <;> simp [h])
    rw [mem_hole_iff, not_and_or, not_lt, not_lt] at h
    set u := x.1 0 - if b then 3 else -3
    rcases h with h | h
    · nlinarith [sq_nonneg u]
    · rcases abs_cases u with ⟨hu, -⟩ | ⟨hu, -⟩ <;> rw [hu] at h <;>
        nlinarith [sq_nonneg (u - (x.1 1 - 4 / 3)), sq_nonneg (u + (x.1 1 - 4 / 3))]
  have h2 := h1 true
  have h3 := h1 false
  simp only [if_true, Bool.false_eq_true, if_false, sub_neg_eq_add] at h2 h3
  have h4 : 1 / 6561 ≤ cassini x := by
    rw [cassini, le_div_iff₀ (by norm_num)]
    calc (1 / 6561 * 81 : ℝ) = 1 / 9 * (1 / 9) := by norm_num
      _ ≤ _ := by gcongr
  have h5 : cassini x ≤ 100 := by
    rw [cassini, div_le_iff₀ (by norm_num)]
    calc _ ≤ (67 * 67 : ℝ) := by
          gcongr <;> nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
      _ ≤ 100 * 81 := by norm_num
  have h6 : (cassini x)⁻¹ ≤ 6561 := by
    rw [inv_le_comm₀ (cassini_pos x.2) (by norm_num)]
    linarith
  rw [rounding]
  linarith

/-- The plane without the two centres is not empty. -/
instance : Nonempty region :=
  ⟨0, by constructor <;> exact ne_of_apply_ne (fun x => x 1) (by norm_num [centre])⟩

/-- **A handlebody of genus two** with two loops and a stick at level zero.  It lies in the
three-sphere. -/
theorem exists_isPlanarHandlebody :
    ∃ (o : Manifold.Orientation (𝓡 2) region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S) (N : ExtendedBordismB S ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (κ : H.toBordismB.carrier → region × ℝ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ∀ point,
        IsPlanarHandlebody Skein.LollipopTwoGraph.graph o point (BandedPoints.empty S) H κ :=
  GraphLikeBasis.exists_isPlanarHandlebody _
    (by
      simp only [Skein.StripGraph.pointEnds, Skein.StripGraph.halfEdges,
        Skein.LollipopTwoGraph.graph]
      decide)
    nonempty_homeomorph_region (Skein.LollipopTwoGraph.support_graph ▸ isDeformationRetract_holed)
    contMDiff_rounding isCompact_le_rounding (fun _ => mfderiv_rounding_ne_zero)
    fun _ => rounding_pos

end FurtherTheorems.GraphLikeBasis.TwoLoops
