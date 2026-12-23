/-
The difference of two maps of a disk with the same boundary, as a disk with constant boundary.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Basic

/-!
# The difference of two disks

Two maps of the closed disk that agree on the circle make up a map that is constant on the circle:
the first in the inner half of the disk, the second turned inside out in the ring around it.  When
this map is homotopic to a constant relative to the circle, so are the two maps to one another.

## Main results

* `FurtherTheory.differenceDisk`: the difference.
* `FurtherTheory.homotopicRel_of_differenceDisk`: when it contracts, the two maps are homotopic.
-/

noncomputable section

open Set Metric
open scoped unitInterval

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X]

/-- Maps into a convex set that agree on `s` are homotopic relative to `s` after any map of the
convex set. -/
theorem homotopicRel_comp_of_convex {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} (hC : Convex ℝ C) (K : C(C, X)) {f g : C(Y, C)} {s : Set Y}
    (h : ∀ z ∈ s, f z = g z) : (K.comp f).HomotopicRel (K.comp g) s := by
  let L : C(I × Y, C) := ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2 : V) + (p.1 : ℝ) • (g p.2 : V),
    hC (f p.2).2 (g p.2).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩, by fun_prop⟩
  refine ⟨{ toContinuousMap := K.comp L, map_zero_left := fun z => ?_, map_one_left := fun z => ?_,
            prop' := fun t z hz => ?_ }⟩
  · exact congrArg K (Subtype.ext (by simp [L]))
  · exact congrArg K (Subtype.ext (by simp [L]))
  · refine congrArg K (Subtype.ext ?_)
    simp only [L, ContinuousMap.coe_mk, h z hz, ← add_smul]
    simp

/-- The map of the disk that moves the points of norm `r ≥ ε` along their rays to those of norm
`a + b r`, cut off at `0` and `1`. -/
def radialMap {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨((max ‖(z : ℂ)‖ ε)⁻¹ * max 0 (min 1 (a + b * ‖(z : ℂ)‖))) • (z : ℂ), by
    have h0 : 0 < max ‖(z : ℂ)‖ ε := lt_max_of_lt_right hε
    have h1 : 0 ≤ max 0 (min 1 (a + b * ‖(z : ℂ)‖)) := le_max_left _ _
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_pos.2 h0).le h1),
      mul_assoc, inv_mul_le_iff₀ h0, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans
      (le_max_left _ _)⟩, by
    have := fun z : closedBall (0 : ℂ) 1 => (lt_max_of_lt_right hε : 0 < max ‖(z : ℂ)‖ ε).ne'
    fun_prop (disch := assumption)⟩

variable {ε a b : ℝ} {hε : 0 < ε} {z : closedBall (0 : ℂ) 1}

/-- The value of the map at a point of norm at least `ε`. -/
theorem coe_radialMap (hz : ε ≤ ‖(z : ℂ)‖) (h0 : 0 ≤ a + b * ‖(z : ℂ)‖)
    (h1 : a + b * ‖(z : ℂ)‖ ≤ 1) :
    (radialMap hε a b z : ℂ) = ((a + b * ‖(z : ℂ)‖) / ‖(z : ℂ)‖) • (z : ℂ) := by
  simp only [radialMap, ContinuousMap.coe_mk, max_eq_left hz, min_eq_right h1, max_eq_right h0]
  rw [div_eq_inv_mul]

/-- The norm of the value at a point of norm at least `ε`. -/
theorem norm_radialMap (hz : ε ≤ ‖(z : ℂ)‖) (h0 : 0 ≤ a + b * ‖(z : ℂ)‖)
    (h1 : a + b * ‖(z : ℂ)‖ ≤ 1) : ‖(radialMap hε a b z : ℂ)‖ = a + b * ‖(z : ℂ)‖ := by
  have h2 : ‖(z : ℂ)‖ ≠ 0 := (hε.trans_le hz).ne'
  rw [coe_radialMap hz h0 h1, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h2]

/-- The map does not depend on the numbers where these give one value after the cut off. -/
theorem coe_radialMap_of_eq {c : ℝ} (h : max 0 (min 1 (a + b * ‖(z : ℂ)‖)) = c) :
    (radialMap hε a b z : ℂ) = ((max ‖(z : ℂ)‖ ε)⁻¹ * c) • (z : ℂ) := by
  rw [← h]
  rfl

/-- The points of the disk have norm at most one. -/
theorem norm_le_one (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2

/-- The centre of the disk. -/
def centre : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

variable {u v : C(closedBall (0 : ℂ) 1, X)}

/-- On the circle of radius one half the two parts of the difference agree. -/
theorem differenceDisk_aux (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = v z)
    (hz : ‖(z : ℂ)‖ = 1 / 2) :
    u (radialMap one_half_pos 1 0 z) = v (radialMap one_half_pos 2 (-2) z) := by
  have e : radialMap one_half_pos 1 0 z = radialMap one_half_pos 2 (-2) z := Subtype.ext (by
    rw [coe_radialMap hz.ge (by norm_num) (by norm_num),
      coe_radialMap hz.ge (by rw [hz]; norm_num) (by rw [hz]; norm_num), hz]
    norm_num)
  rw [← e]
  exact h _ ((norm_radialMap hz.ge (by norm_num) (by norm_num)).trans (by norm_num))

/-- The *difference* of two maps of the disk that agree on the circle: the first in the inner half
of the disk, the second turned inside out in the ring around it. -/
def differenceDisk (u v : C(closedBall (0 : ℂ) 1, X))
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = v z) : C(closedBall (0 : ℂ) 1, X) where
  toFun z := if ‖(z : ℂ)‖ ≤ 1 / 2 then u (radialMap one_half_pos 1 0 z)
    else v (radialMap one_half_pos 2 (-2) z)
  continuous_toFun := continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
    fun _ hz => differenceDisk_aux h hz

variable {h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = v z}

/-- The difference in the ring around the inner half. -/
theorem differenceDisk_of_half_le (hz : 1 / 2 ≤ ‖(z : ℂ)‖) :
    differenceDisk u v h z = v (radialMap one_half_pos 2 (-2) z) := by
  rcases hz.eq_or_lt with e | e
  · exact (if_pos e.ge).trans (differenceDisk_aux h e.symm)
  · exact if_neg e.not_ge

/-- The difference is constant on the circle, where it has the value of the second map at the
centre. -/
theorem differenceDisk_of_norm_eq_one (hz : ‖(z : ℂ)‖ = 1) :
    differenceDisk u v h z = v centre := by
  rw [differenceDisk_of_half_le (by rw [hz]; norm_num)]
  refine congrArg v (Subtype.ext ?_)
  rw [coe_radialMap_of_eq (c := 0) (by rw [hz]; norm_num)]
  simp [centre]

/-- The difference at the half of a point of the disk. -/
theorem differenceDisk_half {z' : closedBall (0 : ℂ) 1} (hz : (z' : ℂ) = (1 / 2 : ℝ) • (z : ℂ)) :
    differenceDisk u v h z' = u z := by
  have hn : ‖(z' : ℂ)‖ ≤ 1 / 2 := by
    rw [hz, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    linarith [norm_le_one z]
  refine (if_pos hn).trans (congrArg u (Subtype.ext ?_))
  rw [coe_radialMap_of_eq (c := 1) (by norm_num), max_eq_right hn, hz, smul_smul]
  norm_num

/-- **When the difference contracts the two maps are homotopic** relative to the circle. -/
theorem homotopicRel_of_differenceDisk
    (H : (differenceDisk u v h).HomotopicRel (ContinuousMap.const _ (v centre))
      {z | ‖(z : ℂ)‖ = 1}) : u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨K⟩ := H
  have hC : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    (convex_Icc 0 1).prod (convex_closedBall 0 1)
  let K' : C(Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, X) :=
    ⟨fun p => K (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), by fun_prop⟩
  -- the bottom of the cylinder, and a disk that climbs over its top
  let f : C(closedBall (0 : ℂ) 1, Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨(0, (1 / 2 : ℝ) • (z : ℂ)), ⟨left_mem_Icc.2 zero_le_one, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg one_half_pos.le]
      linarith [norm_le_one z]⟩⟩, by fun_prop⟩
  let q : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    radialMap (ε := 1 / 4) (by norm_num) (3 / 2) (-1)
  let g : C(closedBall (0 : ℂ) 1, Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨(max 0 (min 1 (2 - 4 * ‖(z : ℂ)‖)), (q z : ℂ)),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, (q z).2⟩⟩, by fun_prop⟩
  have hfg : (K'.comp f).HomotopicRel (K'.comp g) {z | ‖(z : ℂ)‖ = 1} :=
    homotopicRel_comp_of_convex hC K' fun z (hz : ‖(z : ℂ)‖ = 1) => Subtype.ext (by
      have e : (q z : ℂ) = (1 / 2 : ℝ) • (z : ℂ) := by
        simp only [q]
        rw [coe_radialMap (by rw [hz]; norm_num) (by rw [hz]; norm_num) (by rw [hz]; norm_num), hz]
        norm_num
      simp only [f, g, ContinuousMap.coe_mk, hz, e]
      norm_num)
  -- the second disk, shrunk to the outer half
  let φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := radialMap one_half_pos (-1) 2
  have hφ : (v.comp φ).HomotopicRel (v.comp (ContinuousMap.id _)) {z | ‖(z : ℂ)‖ = 1} :=
    homotopicRel_comp_of_convex (convex_closedBall 0 1) v fun z (hz : ‖(z : ℂ)‖ = 1) =>
      Subtype.ext (by
        simp only [φ]
        rw [coe_radialMap (by rw [hz]; norm_num) (by rw [hz]; norm_num) (by rw [hz]; norm_num), hz]
        norm_num)
  have e1 : K'.comp f = u := ContinuousMap.ext fun z =>
    (K.apply_zero _).trans (differenceDisk_half rfl)
  have e2 : K'.comp g = v.comp φ := ContinuousMap.ext fun z => by
    have hz := norm_le_one z
    change K (⟨max 0 (min 1 (2 - 4 * ‖(z : ℂ)‖)), _⟩, q z) = v (φ z)
    rcases le_total ‖(z : ℂ)‖ (1 / 2) with h2 | h2
    · have e : φ z = centre := Subtype.ext (by
        simp only [φ]
        rw [coe_radialMap_of_eq (c := 0) (max_eq_left ((min_le_right _ _).trans (by linarith)))]
        simp [centre])
      rw [e]
      rcases le_total ‖(z : ℂ)‖ (1 / 4) with h3 | h3
      · have e1 : max 0 (min 1 (2 - 4 * ‖(z : ℂ)‖)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simp only [e1]
        exact K.apply_one _
      · have e1 : ‖(q z : ℂ)‖ = 1 := by
          have h4 : ‖(z : ℂ)‖ ≠ 0 := by linarith
          rw [coe_radialMap_of_eq (c := 1) (by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]), max_eq_left h3, mul_one,
            norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]
        exact (K.eq_fst _ e1).trans (differenceDisk_of_norm_eq_one e1)
    · have e1 : max 0 (min 1 (2 - 4 * ‖(z : ℂ)‖)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have hq : ‖(q z : ℂ)‖ = 3 / 2 + -1 * ‖(z : ℂ)‖ :=
        norm_radialMap (by linarith) (by linarith) (by linarith)
      simp only [e1]
      refine (K.apply_zero _).trans ((differenceDisk_of_half_le (by linarith)).trans
        (congrArg v (Subtype.ext ?_)))
      have h3 : 3 / 2 + -1 * ‖(z : ℂ)‖ ≠ 0 := by linarith
      rw [coe_radialMap (by linarith) (by linarith) (by linarith), hq,
        coe_radialMap (by linarith) (by linarith) (by linarith),
        coe_radialMap (by linarith) (by linarith) (by linarith), smul_smul,
        div_mul_div_cancel₀ h3]
      congr 2
      ring
  rw [e1, e2] at hfg
  exact hfg.trans hφ

end FurtherTheory
