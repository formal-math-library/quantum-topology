/-
The value of the linking datum at a connection from a solution of the transport equation.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# Transport around the linking circles

For any components `B` on space, parallel transport around a circle of the linking torus in the
lift with monodromy `-1` is the solution of one linear equation, with the opposite sign at the end:
the circle passes once from one piece of the lift to the other and back.  So the value of the
linking datum is minus the real part of that solution after one turn.

## Main results

* `GaugeAnalysis.GradientExamples.value_linkingDatum_of_transport`.
-/

noncomputable section

namespace GaugeAnalysis.GradientExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel CylinderExamples

/-- The velocity of the circles of the linking torus at a point: the field `x₁ ∂₂ - x₂ ∂₁`. -/
def turnField (x : Coord 3) : Fin 3 → ℝ := ![0, -x 2, x 1]

/-- The components `B` paired with the velocity of the linking circle through `y` at the time `t`,
in `SO(3)`. -/
def frameCoeff (B : FrameOneForm (smoothAtlas 3)) (y : Disc) (t : ℝ) : End3 :=
  ∑ μ, turnField (linkingTorus t y) μ • B () (linkingTorus t y) μ

/-- The components `B` paired with the velocity of the linking circle through `y` at the time `t`,
in the lift. -/
def spinCoeff (B : FrameOneForm (smoothAtlas 3)) (y : Disc) (t : ℝ) : ℍ[ℝ] :=
  ∑ μ, turnField (linkingTorus t y) μ • spinValue (B () (linkingTorus t y) μ)

/-- A circle moves along the field. -/
theorem hasDerivAt_circle (y : Disc) (t : ℝ) :
    HasDerivAt (fun s => linkingTorus s y)
      (pt 0 (-linkingTorus t y 2) (linkingTorus t y 1)) t :=
  hasDerivAt_linkingCircle y t

/-- A path that agrees with a circle has the velocity of the circle. -/
theorem deriv_eq_turnField {y : Disc} {a b t : ℝ} (ht : t ∈ Ioo a b) {γ : ℝ → Coord 3}
    (hγ : ∀ s ∈ Icc a b, γ s = linkingTorus s y) (μ : Fin 3) :
    deriv γ t μ = turnField (linkingTorus t y) μ := by
  have e : γ =ᶠ[𝓝 t] fun s => linkingTorus s y := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hγ s hs
  rw [e.deriv_eq, (hasDerivAt_circle y t).deriv]
  fin_cases μ <;> rfl

variable {B : FrameOneForm (smoothAtlas 3)} {y : Disc} {U : ℝ → ℍ[ℝ]}

/-- Minus the solution after one turn is the lifted holonomy. -/
theorem isSpinHolonomy_neg (hy : -1 ≤ y 0) (hU0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U (-spinCoeff B y t * U t) t) :
    IsSpinHolonomy twistedLift B (fun t => linkingTorus t y) (piece 1) (linkingTorus 0 y)
      (-U (2 * Real.pi)) := by
  classical
  have hr : 0 < 2 + y 0 := by linarith
  have hpi := Real.pi_pos
  refine ⟨fun t q _ => (if q = piece 1 ∧ Real.pi < t then (-1 : ℝ) else 1) • U t,
    by simp [hU0, not_lt.2 hpi.le], by simp [Real.pi_pos], ?_, ?_⟩
  · intro t ht q hq o ho x hx z hz hxc hzc
    obtain rfl : x = linkingTorus t y := hxc
    obtain rfl : z = linkingTorus t y := hzc
    by_cases e : q = o
    · subst e
      simp [twistedLift]
    · have hs : Real.sin t ≠ 0 := fun h0 => by
        have hz2 : linkingTorus t y 2 ≠ 0 := by
          rcases hq with rfl | rfl <;> rcases ho with rfl | rfl
          exacts [absurd rfl e, height_ne_zero hx hz, height_ne_zero hz hx, absurd rfl e]
        simp [linkingTorus, h0] at hz2
      have hsign : heightSign (linkingTorus t y) =
          ((if Real.pi < t then (-1 : ℝ) else 1) : ℍ[ℝ]) := by
        rw [heightSign]
        rcases lt_trichotomy t Real.pi with h | h | h
        · have : 0 < Real.sin t :=
            lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 h.le) (Ne.symm hs)
          simp [linkingTorus, this, hr, not_lt.2 h.le]
        · exact absurd (by rw [h, Real.sin_pi]) hs
        · have h2 : Real.sin (t - 2 * Real.pi) ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
          rw [Real.sin_sub_two_pi] at h2
          rw [if_neg (show ¬ 0 < linkingTorus t y 2 from
            fun hp => (not_lt.2 h2) (pos_of_mul_pos_right hp hr.le)), if_pos h]
          simp
      rw [show twistedLift.lift q o (linkingTorus t y) (linkingTorus t y) =
        heightSign (linkingTorus t y) by simp [twistedLift, e], hsign]
      rcases hq with rfl | rfl <;> rcases ho with rfl | rfl
      · exact absurd rfl e
      · simp only [Ne.symm slit_ne, false_and, if_false, true_and, one_smul]
        split_ifs <;> simp
      · simp only [Ne.symm slit_ne, false_and, if_false, true_and, one_smul]
        split_ifs <;> simp
      · exact absurd rfl e
  · intro a b q γ hq ha hb _ hγ
    obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ s ∈ Icc a b,
        (if q = piece 1 ∧ Real.pi < s then (-1 : ℝ) else 1) = k := by
      by_cases e : q = piece 1
      · subst e
        have hπ : ∀ s ∈ Icc a b, s ≠ Real.pi := fun s hs hsπ => by
          obtain ⟨hm, hc⟩ := hγ s hs
          rw [show γ s = linkingTorus s y from hc, hsπ] at hm
          rcases hm with h | h <;> simp [linkingTorus] at h
          linarith
        by_cases hab : Real.pi < a
        · exact ⟨-1, fun s hs => if_pos ⟨rfl, hab.trans_le hs.1⟩⟩
        · refine ⟨1, fun s hs => if_neg fun h => hπ Real.pi ⟨not_lt.1 hab, ?_⟩ rfl⟩
          exact h.2.le.trans hs.2
      · exact ⟨1, fun s _ => if_neg fun h => e h.1⟩
    have hd := fun t => (hU t).const_smul k
    refine ⟨(continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn.congr
      fun s hs => by simp only [hk s hs, Pi.smul_apply], fun t ht => ?_⟩
    simp only [deriv_eq_turnField ht (γ := γ) fun s hs => (hγ s hs).2,
      show γ t = linkingTorus t y from (hγ t (Ioo_subset_Icc_self ht)).2]
    refine ((hd t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      simp only [hk s hs, Pi.smul_apply]
    · rw [hk t (Ioo_subset_Icc_self ht), mul_smul_comm]
      rfl

/-- A solution of the equation in `SO(3)` gives the holonomy of the trivial bundle. -/
theorem isHolonomy_of_transport {W : ℝ → End3} (hW0 : W 0 = 1)
    (hW : ∀ t, HasDerivAt W (-frameCoeff B y t * W t) t) :
    IsHolonomy trivialBundle B (fun t => linkingTorus t y) () (linkingTorus 0 y)
      (W (2 * Real.pi)) := by
  refine ⟨fun t _ _ => W t, hW0, rfl, fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm,
    fun a b j γ _ _ _ hγ =>
    ⟨(continuous_iff_continuousAt.2 fun t => (hW t).continuousAt).continuousOn,
      fun t ht => ?_⟩⟩
  simp only [deriv_eq_turnField ht (γ := γ) fun s hs => (hγ s hs).2,
    show γ t = linkingTorus t y from (hγ t (Ioo_subset_Icc_self ht)).2]
  exact hW t

/-- The value of the linking datum at a connection is minus the real part of the solution after
one turn. -/
theorem value_linkingDatum_of_transport (hB : trivialBundle.IsConnection B) (hy : ‖y‖ ≤ 1)
    (hU0 : U 0 = 1) (hU : ∀ t, HasDerivAt U (-spinCoeff B y t * U t) t) {W : ℝ → End3}
    (hW0 : W 0 = 1) (hW : ∀ t, HasDerivAt W (-frameCoeff B y t * W t) t) :
    linkingDatum.value twistedLift B y = -(U (2 * Real.pi)).re := by
  have hy' := neg_one_le hy
  refine value_eq_of_isValue linkingDatum twistedLift hB hy
    ⟨piece 1, linkingTorus 0 y, fun _ => -U (2 * Real.pi), fun _ => W (2 * Real.pi),
      ⟨mem_univ _, isFree_empty _⟩, fun _ => ⟨Or.inl rfl, base_mem hy'⟩,
      fun k => ⟨rfl, isHolonomy_of_transport hW0 hW, fun _ => isSpinHolonomy_neg hy' hU0 hU,
        fun h => Bool.noConfusion h⟩, (Quaternion.re_neg _).symm⟩

end GaugeAnalysis.GradientExamples

end
