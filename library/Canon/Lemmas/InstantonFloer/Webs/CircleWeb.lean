/-
The round circle as a web without vertices.
-/
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere

/-!
# The round circle

The unit circle in the plane where the last coordinate vanishes is a smooth curve, so a web
without vertices.  It serves the tests of cobordisms of foams, where the two ends must carry a
web with points.
-/

noncomputable section

namespace InstantonWeb

open scoped ContDiff
open Set

namespace CircleWeb

open FoamSphere

/-- The unit circle in the plane of the first two coordinates. -/
def circleSet : Set Space := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}

/-- A coordinate of space is smooth. -/
theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : Space => x k :=
  contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)

/-- Two points of space with the same coordinates are equal. -/
theorem space_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext k
  fin_cases k <;> assumption

/-- A map to space is smooth when its coordinates are. -/
theorem contDiffOn_vec {f g h : Space → ℝ} {s : Set Space} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) :
    ContDiffOn ℝ ∞ (fun x => vec (f x) (g x) (h x)) s := by
  refine contDiffOn_euclidean.2 fun k => ?_
  fin_cases k <;> assumption

/-- The turn about the vertical axis that carries `(a, b, 0)` to `(1, 0, 0)`. -/
def turnBy (a b : ℝ) (x : Space) : Space := vec (a * x 0 + b * x 1) (-b * x 0 + a * x 1) (x 2)

/-- A turn is smooth. -/
theorem contDiff_turnBy (a b : ℝ) : ContDiff ℝ ∞ (turnBy a b) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_vec
    (((contDiff_const.mul (contDiff_coord 0)).add
      (contDiff_const.mul (contDiff_coord 1))).contDiffOn)
    (((contDiff_const.mul (contDiff_coord 0)).add
      (contDiff_const.mul (contDiff_coord 1))).contDiffOn)
    (contDiff_coord 2).contDiffOn

/-- Opposite turns undo each other. -/
theorem turnBy_inverse {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (x : Space) :
    turnBy a (-b) (turnBy a b x) = x := by
  refine space_ext ?_ ?_ ?_ <;> simp only [turnBy, vec_zero, vec_one, vec_two]
  · linear_combination x 0 * h
  · linear_combination x 1 * h

/-- A turn as a homeomorphism. -/
def turnHomeo {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : Space ≃ₜ Space where
  toFun := turnBy a b
  invFun := turnBy a (-b)
  left_inv := turnBy_inverse h
  right_inv x := by
    simpa using turnBy_inverse (a := a) (b := -b) (by rwa [neg_sq]) x
  continuous_toFun := (contDiff_turnBy a b).continuous
  continuous_invFun := (contDiff_turnBy a (-b)).continuous

/-- The chart that straightens the right half of the circle about `(1, 0, 0)`. -/
def flatten : OpenPartialHomeomorph Space Space where
  toFun x := vec (x 1) (x 0 - Real.sqrt (1 - x 1 ^ 2)) (x 2)
  invFun y := vec (y 1 + Real.sqrt (1 - y 0 ^ 2)) (y 0) (y 2)
  source := {x | 0 < x 0 ∧ 0 < 1 - x 1 ^ 2}
  target := {y | 0 < y 1 + Real.sqrt (1 - y 0 ^ 2) ∧ 0 < 1 - y 0 ^ 2}
  map_source' x hx := by simpa using hx
  map_target' y hy := by simpa using hy
  left_inv' x _ := space_ext (by simp) (by simp) (by simp)
  right_inv' y _ := space_ext (by simp) (by simp) (by simp)
  open_source := (isOpen_lt (f := fun _ : Space => (0 : ℝ)) (g := fun x : Space => x 0) continuous_const (by fun_prop)).inter
    (isOpen_lt (f := fun _ : Space => (0 : ℝ)) (g := fun x : Space => 1 - x 1 ^ 2) continuous_const (by fun_prop))
  open_target :=
    (isOpen_lt (f := fun _ : Space => (0 : ℝ)) (g := fun y : Space => y 1 + Real.sqrt (1 - y 0 ^ 2)) continuous_const
      (by fun_prop)).inter
    (isOpen_lt (f := fun _ : Space => (0 : ℝ)) (g := fun y : Space => 1 - y 0 ^ 2) continuous_const (by fun_prop))
  continuousOn_toFun := (contDiffOn_vec (contDiff_coord 1).contDiffOn
    ((contDiff_coord 0).contDiffOn.sub
      ((contDiff_const.sub ((contDiff_coord 1).pow 2)).contDiffOn.sqrt fun x hx => hx.2.ne'))
    (contDiff_coord 2).contDiffOn).continuousOn
  continuousOn_invFun := (contDiffOn_vec
    ((contDiff_coord 1).contDiffOn.add
      ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun x hx => hx.2.ne'))
    (contDiff_coord 0).contDiffOn (contDiff_coord 2).contDiffOn).continuousOn

/-- The circle looks like a line at `(1, 0, 0)`. -/
theorem hasLocalModel_right :
    HasLocalModel circleSet (vec 1 0 0) {x | x 1 = 0 ∧ x 2 = 0} := by
  refine ⟨flatten, ⟨by simp, by simp⟩, space_ext (by simp [flatten]) (by simp [flatten])
    (by simp [flatten]), ?_, ?_, fun x hx => ?_⟩
  · exact contDiffOn_vec (contDiff_coord 1).contDiffOn
      ((contDiff_coord 0).contDiffOn.sub
        ((contDiff_const.sub ((contDiff_coord 1).pow 2)).contDiffOn.sqrt fun y hy => hy.2.ne'))
      (contDiff_coord 2).contDiffOn
  · exact contDiffOn_vec
      ((contDiff_coord 1).contDiffOn.add
        ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun y hy => hy.2.ne'))
      (contDiff_coord 0).contDiffOn (contDiff_coord 2).contDiffOn
  · have e : x 0 - Real.sqrt (1 - x 1 ^ 2) = 0 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
      rw [sub_eq_zero, eq_comm, Real.sqrt_eq_iff_eq_sq hx.2.le hx.1.le]
      constructor <;> intro h <;> linarith
    simp only [circleSet, flatten, mem_ofPred_eq, vec_one, vec_two]
    exact (and_congr_right fun _ => e.symm).trans and_comm

/-- The circle looks like a line at each of its points. -/
theorem hasLocalModel_circleSet {p : Space} (hp : p ∈ circleSet) :
    HasLocalModel circleSet p {x | x 1 = 0 ∧ x 2 = 0} := by
  have h : p 0 ^ 2 + p 1 ^ 2 = 1 := hp.2
  have e : turnHomeo h ⁻¹' circleSet = circleSet := by
    ext x
    simp only [mem_preimage, circleSet, mem_ofPred_eq, turnHomeo, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, turnBy, vec_zero, vec_one, vec_two]
    refine and_congr_right fun _ => ?_
    have k : (p 0 * x 0 + p 1 * x 1) ^ 2 + (-p 1 * x 0 + p 0 * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * h
    rw [k]
  have hq : turnHomeo h p = vec 1 0 0 := by
    refine space_ext ?_ ?_ ?_ <;> simp [turnHomeo, turnBy, hp.1]
    · linear_combination h
    · ring
  rw [← e]
  exact hasLocalModel_preimage (turnHomeo h) (contDiff_turnBy _ _) (contDiff_turnBy _ _)
    (hq ▸ hasLocalModel_right)

/-- The circle is compact. -/
theorem isCompact_circleSet : IsCompact circleSet := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (contDiff_coord 2).continuous continuous_const).inter (isClosed_eq
      (((contDiff_coord 0).continuous.pow 2).add ((contDiff_coord 1).continuous.pow 2))
      continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 1)).subset fun x hx => ?_
  have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [mem_closedBall_zero_iff]
  have := hx.2
  rw [hx.1] at h3
  nlinarith [norm_nonneg x]

/-- The round circle as a web without vertices. -/
def circle : Web where
  carrier := circleSet
  vertices := ∅
  isCompact_carrier := isCompact_circleSet
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge _ hp := hasLocalModel_circleSet hp.1
  planar_vertex _ hv := hv.elim

/-- The point `(1, 0, 0)` lies on the circle. -/
theorem right_mem_circle : vec 1 0 0 ∈ circle.carrier :=
  ⟨vec_two 1 0 0, by simp⟩

end CircleWeb

end InstantonWeb

end
