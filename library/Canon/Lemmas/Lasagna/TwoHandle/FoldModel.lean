/-
The straightened model of a fold and the balls that cut its neck.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.TwoHandle.FoldProfile

/-!
# The model of a fold

In `ℝ⁴` the surface of revolution `x₃ = 0`, `x₁² + x₂² = radiusSq x₀` is the paraboloid of a
fold, stretched so that it crosses the balls of a split diagram along rays.  The unit ball
contains exactly its part `|x₀| ≤ 4/5`; a smaller ball contains exactly the part between the
spheres of the two balls of a split diagram; and the tip, with the ball about `(1/2, 0, 0, 0)`,
lies in a ball that misses the hyperplane `x₀ = 3`.  The planes `x₀ = c`, `x₁ = 0` of the
cocores are kept by the stretch.

## Main definitions

* `Lasagna.FoldModel.surface`, `Lasagna.FoldModel.unstretch`: the surface and the stretch.
* `Lasagna.FoldModel.seam`: the height of the circles on the two small spheres.
* `Lasagna.FoldModel.tipCentre`, `Lasagna.FoldModel.tipRadius`: the ball around the tip.
-/

open scoped ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna

namespace FoldModel

open FoldProfile

/-- The space of the model. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The squared norm in coordinates. -/
theorem norm_sq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

/-- The centres of a split diagram in coordinates. -/
theorem splitCentre_apply (b : Bool) :
    splitCentre b 0 = (if b then (1 / 2 : ℝ) else -(1 / 2)) ∧ splitCentre b 1 = 0 ∧
      splitCentre b 2 = 0 ∧ splitCentre b 3 = 0 := by
  simp [splitCentre]

/-- The model surface of a fold. -/
def surface : Set Space := {x | x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = radiusSq (x 0)}

theorem le_of_mem_surface {x : Space} (h : x ∈ surface) : x 0 ≤ 13 / 5 :=
  le_of_radiusSq_nonneg (h.2 ▸ by positivity)

theorem norm_sq_of_mem_surface {x : Space} (h : x ∈ surface) :
    ‖x‖ ^ 2 = x 0 ^ 2 + radiusSq (x 0) := by
  rw [norm_sq, h.1, ← h.2]; ring

/-- The paraboloid of a fold. -/
def paraboloid : Set Space := {x | x 3 = 0 ∧ x 0 = 13 / 5 - 5 * (x 1 ^ 2 + x 2 ^ 2)}

/-- The length of the framing vector of the straightened surface: the one with which the circle
on a split ball becomes the round unknot. -/
def fieldLength : ℝ := √5 / 10

theorem fieldLength_pos : 0 < fieldLength := by unfold fieldLength; positivity

/-- The map from the straightened coordinates to those of the paraboloid. -/
def unstretchMap (x : Space) : Space :=
  !₂[x 0, x 1 / stretch (x 0), x 2 / stretch (x 0), x 3 / fieldLength]

/-- The map from the coordinates of the paraboloid to the straightened ones. -/
def stretchMap (x : Space) : Space :=
  !₂[x 0, stretch (x 0) * x 1, stretch (x 0) * x 2, fieldLength * x 3]

theorem contDiff_unstretchMap : ContDiff ℝ ∞ unstretchMap := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ fun x : Space => stretch (x 0) := contDiff_stretch.comp (hc 0)
  have hne : ∀ x : Space, stretch (x 0) ≠ 0 := fun x => (stretch_pos _).ne'
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [unstretchMap] using hc 0
  · simp [unstretchMap]
    exact (hc 1).div hs hne
  · simp [unstretchMap]
    exact (hc 2).div hs hne
  · simp [unstretchMap]
    exact (hc 3).div_const _

theorem contDiff_stretchMap : ContDiff ℝ ∞ stretchMap := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ fun x : Space => stretch (x 0) := contDiff_stretch.comp (hc 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [stretchMap] using hc 0
  · simpa [stretchMap] using hs.mul (hc 1)
  · simpa [stretchMap] using hs.mul (hc 2)
  · simpa [stretchMap] using contDiff_const.mul (hc 3)

theorem stretchMap_unstretchMap (x : Space) : stretchMap (unstretchMap x) = x := by
  have := (stretch_pos (x 0)).ne'
  have := fieldLength_pos.ne'
  ext i
  fin_cases i <;> simp [stretchMap, unstretchMap] <;> field_simp

theorem unstretchMap_stretchMap (x : Space) : unstretchMap (stretchMap x) = x := by
  have := (stretch_pos (x 0)).ne'
  have := fieldLength_pos.ne'
  ext i
  fin_cases i <;> simp [stretchMap, unstretchMap] <;> field_simp

/-- The straightened surface is the preimage of the paraboloid. -/
theorem mem_surface_iff {x : Space} : x ∈ surface ↔ unstretchMap x ∈ paraboloid := by
  have hs := (stretch_pos (x 0)).ne'
  have hf := fieldLength_pos.ne'
  simp [surface, paraboloid, unstretchMap, radiusSq, hf]
  intro _
  field_simp
  constructor <;> intro h <;> linarith

/-- The stretch keeps the planes of the cocores. -/
theorem unstretchMap_mem_plane_iff {x : Space} {c : ℝ} :
    (unstretchMap x 0 = c ∧ unstretchMap x 1 = 0) ↔ x 0 = c ∧ x 1 = 0 := by
  simp [unstretchMap, (stretch_pos (x 0)).ne']

/-- The height of the circles in which the surface meets the spheres of the split balls. -/
def seam : ℝ := 1 / 2 + √5 / 20

theorem sq_sqrt_five : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

theorem seam_bounds : 61 / 100 < seam ∧ seam < 62 / 100 := by
  have h := sq_sqrt_five
  have h0 := Real.sqrt_nonneg 5
  constructor <;> unfold seam <;> nlinarith

/-- The radius of the ball that contains exactly the part between the two seams. -/
def waistRadius : ℝ := √(seam ^ 2 + (2 * seam - 1) ^ 2)

theorem waistRadius_sq : waistRadius ^ 2 = seam ^ 2 + (2 * seam - 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem waistRadius_bounds : 63 / 100 < waistRadius ∧ waistRadius < 2 / 3 := by
  obtain ⟨h1, h2⟩ := seam_bounds
  have h := waistRadius_sq
  have h0 : 0 ≤ waistRadius := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- The centre of the ball around the tip. -/
def tipCentre : Space := EuclideanSpace.single 0 (36 / 25)

/-- The radius of the ball around the tip. -/
def tipRadius : ℝ := 5 / 4

/-- The unit sphere meets the surface in the circles at `x₀ = ±4/5`. -/
theorem norm_eq_one_iff {x : Space} (h : x ∈ surface) : ‖x‖ = 1 ↔ |x 0| = 4 / 5 := by
  rw [← sq_add_radiusSq_eq_one_iff, ← norm_sq_of_mem_surface h]
  constructor
  · intro e; rw [e]; norm_num
  · intro e; nlinarith [norm_nonneg x]

/-- The unit ball contains exactly the part `|x₀| ≤ 4/5` of the surface. -/
theorem norm_le_one_iff {x : Space} (h : x ∈ surface) : ‖x‖ ≤ 1 ↔ |x 0| ≤ 4 / 5 := by
  rw [← sq_add_radiusSq_le_one_iff, ← norm_sq_of_mem_surface h]
  constructor <;> intro e <;> nlinarith [norm_nonneg x]

/-- The smaller ball contains exactly the part between the seams. -/
theorem norm_le_waistRadius_iff {x : Space} (h : x ∈ surface) :
    ‖x‖ ≤ waistRadius ↔ |x 0| ≤ seam := by
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨w1, w2⟩ := waistRadius_bounds
  have hw := waistRadius_sq
  have hn := norm_sq_of_mem_surface h
  have hxx : x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
  have hnn := norm_nonneg x
  have ha := abs_nonneg (x 0)
  constructor
  · intro e
    by_contra hlt
    rw [not_le] at hlt
    have e2 : ‖x‖ ^ 2 ≤ waistRadius ^ 2 := by nlinarith
    rcases le_or_gt |x 0| (43 / 50) with h' | h'
    · rw [radiusSq_straight (by linarith) h', hxx] at hn
      nlinarith
    · have h1 : 1 < x 0 ^ 2 + radiusSq (x 0) := by
        by_contra hc
        linarith [sq_add_radiusSq_le_one_iff.1 (not_lt.1 hc)]
      nlinarith
  · intro e
    have e2 : ‖x‖ ^ 2 ≤ waistRadius ^ 2 := by
      rcases le_or_gt |x 0| (29 / 50) with h' | h'
      · nlinarith [radiusSq_waist (x := x 0) (by linarith)]
      · rw [radiusSq_straight h'.le (by linarith), hxx] at hn
        nlinarith
    nlinarith

/-- The squared distance of a point of the surface from a centre of a split diagram. -/
theorem dist_sq_splitCentre {x : Space} (h : x ∈ surface) (b : Bool) :
    ‖x - splitCentre b‖ ^ 2 = (x 0 - if b then (1 / 2 : ℝ) else -(1 / 2)) ^ 2 + radiusSq (x 0) := by
  obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
  simp only [norm_sq, PiLp.sub_apply, c0, c1, c2, c3, sub_zero, h.1, ← h.2]
  ring

/-- Beyond the seams the surface meets the closed split balls only in the seams. -/
theorem dist_splitCentre_le_iff {x : Space} (h : x ∈ surface) (hx : seam ≤ |x 0|) (b : Bool) :
    ‖x - splitCentre b‖ ≤ 1 / 4 ↔ x 0 = if b then seam else -seam := by
  obtain ⟨s1, s2⟩ := seam_bounds
  have h5 := sq_sqrt_five
  have hs : seam = 1 / 2 + √5 / 20 := rfl
  have hd := dist_sq_splitCentre h b
  have hn := norm_nonneg (x - splitCentre b)
  constructor
  · intro e
    have e2 : ‖x - splitCentre b‖ ^ 2 ≤ 1 / 16 := by nlinarith
    rw [hd] at e2
    have hb : |x 0 - (if b then (1 / 2 : ℝ) else -(1 / 2))| ≤ 1 / 4 := by
      have : 0 ≤ radiusSq (x 0) := h.2 ▸ by positivity
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    rw [abs_le] at hb
    cases b
    · simp only [Bool.false_eq_true, if_false] at hb e2 ⊢
      have habs : |x 0| = -x 0 := abs_of_nonpos (by linarith)
      rw [radiusSq_straight (by linarith) (by linarith), habs] at e2
      rw [habs] at hx
      nlinarith
    · simp only [if_true] at hb e2 ⊢
      have habs : |x 0| = x 0 := abs_of_nonneg (by linarith)
      rw [radiusSq_straight (by linarith) (by linarith), habs] at e2
      rw [habs] at hx
      nlinarith
  · intro e
    have habs : |x 0| = seam := by
      cases b
      · simp only [Bool.false_eq_true, if_false] at e
        rw [e, abs_neg, abs_of_pos (by linarith)]
      · simp only [if_true] at e
        rw [e, abs_of_pos (by linarith)]
    rw [radiusSq_straight (by linarith) (by linarith), habs] at hd
    have e2 : ‖x - splitCentre b‖ ^ 2 ≤ 1 / 16 := by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at e hd ⊢ <;>
        rw [hd, e] <;> nlinarith
    nlinarith

/-- On the bands a point of the surface lies on the ray from the centre of its side. -/
theorem norm_sub_splitCentre_of_straight {x : Space} (h : x ∈ surface) (b : Bool)
    (hx : (if b then x 0 else -x 0) ∈ Icc (29 / 50 : ℝ) (43 / 50)) :
    ‖x - splitCentre b‖ = √5 * ((if b then x 0 else -x 0) - 1 / 2) := by
  have hd := dist_sq_splitCentre h b
  have h5 := sq_sqrt_five
  have hn := norm_nonneg (x - splitCentre b)
  have h0 := Real.sqrt_nonneg 5
  set u := if b then x 0 else -x 0 with hu
  have habs : |x 0| = u := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at hu hx
      rw [hu]; exact abs_of_nonpos (by linarith [hx.1])
    · simp only [if_true] at hu hx
      rw [hu]; exact abs_of_nonneg (by linarith [hx.1])
  rw [radiusSq_straight (by rw [habs]; exact hx.1) (by rw [habs]; exact hx.2), habs] at hd
  have hsq : ‖x - splitCentre b‖ ^ 2 = (√5 * (u - 1 / 2)) ^ 2 := by
    rw [hd, mul_pow, h5]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu ⊢ <;> rw [hu] <;> ring
  exact (pow_left_inj₀ hn (mul_nonneg h0 (by linarith [hx.1])) two_ne_zero).1 hsq

/-- The tip, from its seam on, lies in the interior of the ball around it. -/
theorem dist_tipCentre_lt {x : Space} (h : x ∈ surface) (hx : seam ≤ x 0) :
    ‖x - tipCentre‖ < tipRadius := by
  obtain ⟨s1, s2⟩ := seam_bounds
  have hle := le_of_mem_surface h
  have habs : |x 0| = x 0 := abs_of_nonneg (by linarith)
  have hd : ‖x - tipCentre‖ ^ 2 = (x 0 - 36 / 25) ^ 2 + radiusSq (x 0) := by
    rw [norm_sq]
    simp [tipCentre, h.1, ← h.2]
    ring
  have hlt : ‖x - tipCentre‖ ^ 2 < tipRadius ^ 2 := by
    rw [hd, tipRadius]
    rcases le_or_gt (87 / 100) (x 0) with h1 | h1
    · rw [radiusSq_of_ge (by rw [habs]; exact h1)]
      nlinarith
    rcases le_or_gt (x 0) (43 / 50) with h2 | h2
    · rw [radiusSq_straight (by rw [habs]; linarith) (by rw [habs]; exact h2), habs]
      nlinarith
    · have hx : x 0 < 13 / 5 := by linarith
      have hs : paraboloidRadius (x 0) ^ 2 = (13 / 5 - x 0) / 5 := Real.sq_sqrt (by linarith)
      have hle' := radius_le_paraboloidRadius (x := x 0) (by rw [habs]; linarith)
        (by rw [habs]; linarith)
      have hp := paraboloidRadius_pos hx
      obtain ⟨hw0, hw1⟩ := neckWeight_mem (x 0)
      have h1' : stretch (x 0) * paraboloidRadius (x 0) ≤ 13 / 10 * paraboloidRadius (x 0) := by
        rw [stretch_mul_paraboloidRadius_eq hx]
        nlinarith [mul_le_mul_of_nonneg_left hle' hw0]
      have hq : radiusSq (x 0) ≤ 3 / 5 := by
        calc radiusSq (x 0) = (stretch (x 0) * paraboloidRadius (x 0)) ^ 2 := by
              rw [mul_pow, hs, radiusSq]
          _ ≤ (13 / 10 * paraboloidRadius (x 0)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (stretch_pos _).le hp.le) h1' 2
          _ ≤ 3 / 5 := by rw [mul_pow, hs]; linarith
      nlinarith
  have hn := norm_nonneg (x - tipCentre)
  unfold tipRadius at hlt ⊢
  nlinarith

/-- The tip's split ball lies in the interior of the ball around the tip. -/
theorem dist_tipCentre_lt_of_ball {x : Space} (h : ‖x - splitCentre true‖ ≤ 1 / 4) :
    ‖x - tipCentre‖ < tipRadius := by
  have h1 : ‖splitCentre true - tipCentre‖ = 47 / 50 := by
    have : splitCentre true - tipCentre = EuclideanSpace.single (0 : Fin 4) (-(47 / 50) : ℝ) := by
      ext i; fin_cases i <;> simp [splitCentre, tipCentre]
      norm_num
    rw [this]; simp
  calc ‖x - tipCentre‖ = ‖(x - splitCentre true) + (splitCentre true - tipCentre)‖ := by abel_nf
    _ ≤ ‖x - splitCentre true‖ + ‖splitCentre true - tipCentre‖ := norm_add_le _ _
    _ < tipRadius := by rw [h1, tipRadius]; linarith

/-- The ball around the tip meets neither the hyperplanes `x₀ = c`, `3 ≤ c`, nor the half-space
`x₀ ≤ -1/4`, which contains the other split ball and the rest of the surface. -/
theorem lt_of_dist_tipCentre_le {x : Space} (h : ‖x - tipCentre‖ ≤ tipRadius) :
    -1 / 4 < x 0 ∧ x 0 < 3 := by
  have h1 : |(x - tipCentre) (0 : Fin 4)| ≤ ‖x - tipCentre‖ :=
    PiLp.norm_apply_le (x - tipCentre) (0 : Fin 4)
  simp [tipCentre] at h1
  unfold tipRadius at h
  obtain ⟨a, b⟩ := abs_le.1 (h1.trans h)
  constructor <;> linarith

end FoldModel

end Lasagna

end
