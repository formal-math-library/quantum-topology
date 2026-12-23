/-
A model unoriented skein triple of Euclidean 3-space and of the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A model unoriented skein triple

Three links of `ℝ³` that form an unoriented skein triple in the unit ball: outside the ball all
of them are the two arcs `Knot.tetraOutLeg` from the vertex `0` to the vertex `1` and from the
vertex `2` to the vertex `3` of the tetrahedron, and inside the ball they are the images under
the homeomorphism `Knot.ballSqueeze` of the three pairs of opposite edges.

## Main definitions and results

* `Knot.tetraLinkTwo`: the link with two components, through the vertices `0`, `1` and through
  the vertices `2`, `3`.
* `Knot.tetraLinkOne`, `Knot.tetraLinkZero`: the knots through the vertices `0`, `3`, `2`, `1`
  and through the vertices `0`, `2`, `3`, `1`, in this cyclic order.
* `Knot.carrier_tetraLinkTwo_inter` and its companions: inside the closed unit ball the three
  links are the images under `Knot.ballSqueeze` of the three pairs of opposite edges.
* `Knot.carrier_tetraLinkOne_diff`, `Knot.carrier_tetraLinkZero_diff`: outside the closed unit
  ball the three links are the same.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### Parameters on the circle -/

/-- A point `(x, y)` of the unit circle is `(cos s, sin s)` for some real `s`. -/
theorem exists_cos_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ s : ℝ, Real.cos s = x ∧ Real.sin s = y := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- Two reals with the same cosine and the same sine differ by an integer multiple of `2π`. -/
theorem exists_int_of_cos_sin_eq {s t : ℝ} (hc : Real.cos s = Real.cos t)
    (hs : Real.sin s = Real.sin t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by rw [hk]; ring⟩

/-- The closed curve `Knot.tetraCurve w` is the set of the points `Knot.tetraPoint w x y` with
`(x, y)` on the unit circle. -/
theorem range_tetraCurve (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    range (tetraCurve w) = {q | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ q = tetraPoint w x y} := by
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨Real.cos s, Real.sin s, Real.cos_sq_add_sin_sq s, rfl⟩
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨s, hc, hs⟩ := exists_cos_sin_eq h
    exact ⟨s, by rw [tetraCurve, hc, hs]⟩

/-! ### The three links -/

/-- The two frames `(v₀, v₁, v₀, v₁)` and `(v₂, v₃, v₂, v₃)`. -/
def tetraPairFrame (i : Fin 2) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![![tetraVertex 0, tetraVertex 1, tetraVertex 0, tetraVertex 1],
    ![tetraVertex 2, tetraVertex 3, tetraVertex 2, tetraVertex 3]] i

/-- The vectors of the frames `Knot.tetraPairFrame` have norm `1`. -/
theorem norm_tetraPairFrame (i : Fin 2) (j : Fin 4) : ‖tetraPairFrame i j‖ = 1 := by
  fin_cases i
  · exact norm_pair (norm_tetraVertex 0) (norm_tetraVertex 1) j
  · exact norm_pair (norm_tetraVertex 2) (norm_tetraVertex 3) j

/-- Consecutive vectors of a frame `Knot.tetraPairFrame i` have inner product `-1/3`. -/
theorem inner_tetraPairFrame (i : Fin 2) (j : Fin 4) :
    inner ℝ (tetraPairFrame i j) (tetraPairFrame i (j + 1)) = -(1 / 3 : ℝ) := by
  fin_cases i
  · exact inner_pair (inner_tetraVertex_of_ne (by decide)) j
  · exact inner_pair (inner_tetraVertex_of_ne (by decide)) j

/-- The frame `Knot.tetraPairFrame i` has period `2` in its index. -/
theorem tetraPairFrame_add_two (i : Fin 2) :
    (fun j => tetraPairFrame i (j + 2)) = tetraPairFrame i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- The component of the link `Knot.tetraLinkTwo` with the index `i`: the closed curve through
the vertices `2 i` and `2 i + 1`, inside the ball from the first to the second and outside the
ball back. -/
def tetraPairCurve (i : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tetraCurve (tetraPairFrame i) (s / 2)

/-- The curve `Knot.tetraPairCurve i` is smooth. -/
theorem contDiff_tetraPairCurve (i : Fin 2) : ContDiff ℝ ∞ (tetraPairCurve i) :=
  (contDiff_tetraCurve (norm_tetraPairFrame i) (inner_tetraPairFrame i)).comp
    (contDiff_id.div_const 2)

/-- The curve `Knot.tetraPairCurve i` has period `2π`. -/
theorem periodic_tetraPairCurve (i : Fin 2) :
    Function.Periodic (tetraPairCurve i) (2 * Real.pi) := by
  intro s
  rw [tetraPairCurve, tetraPairCurve, show (s + 2 * Real.pi) / 2 = s / 2 + Real.pi by ring,
    tetraCurve_add_pi, tetraPairFrame_add_two]

/-- The derivative of the curve `Knot.tetraPairCurve i` vanishes nowhere. -/
theorem deriv_tetraPairCurve_ne_zero (i : Fin 2) (s : ℝ) : deriv (tetraPairCurve i) s ≠ 0 := by
  have h1 : HasDerivAt (tetraCurve (tetraPairFrame i))
      (deriv (tetraCurve (tetraPairFrame i)) (s / 2)) (s / 2) :=
    ((contDiff_tetraCurve (norm_tetraPairFrame i) (inner_tetraPairFrame i)).differentiable
      (by simp) (s / 2)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
  have h3 : HasDerivAt (tetraPairCurve i)
      ((1 / 2 : ℝ) • deriv (tetraCurve (tetraPairFrame i)) (s / 2)) s := h1.scomp s h2
  rw [h3.deriv]
  exact smul_ne_zero (by norm_num)
    (deriv_tetraCurve_ne_zero (norm_tetraPairFrame i) (inner_tetraPairFrame i) (s / 2))

/-- If the curves `Knot.tetraPairCurve i` and `Knot.tetraPairCurve j` take one value at the
parameters `s` and `t`, then `i = j` and `s`, `t` differ by an integer multiple of `2π`. -/
theorem injective_tetraPairCurve (i j : Fin 2) (s t : ℝ)
    (h : tetraPairCurve i s = tetraPairCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have key : ∀ (i : Fin 2) (s t : ℝ), tetraPairCurve i s = tetraPairCurve i t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i s t h
    have h' : (Real.cos (s / 2) = Real.cos (t / 2) ∧ Real.sin (s / 2) = Real.sin (t / 2)) ∨
        (Real.cos (s / 2) = -Real.cos (t / 2) ∧ Real.sin (s / 2) = -Real.sin (t / 2)) := by
      fin_cases i
      · exact cos_sin_eq_or_of_tetraCurve_pair_eq (norm_tetraVertex 0) (norm_tetraVertex 1)
          (inner_tetraVertex_of_ne (by decide)) h
      · exact cos_sin_eq_or_of_tetraCurve_pair_eq (norm_tetraVertex 2) (norm_tetraVertex 3)
          (inner_tetraVertex_of_ne (by decide)) h
    rcases h' with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · obtain ⟨k, hk⟩ := exists_int_of_cos_sin_eq hc hs
      refine ⟨2 * k, ?_⟩
      push_cast
      linarith
    · rw [← Real.cos_add_pi] at hc
      rw [← Real.sin_add_pi] at hs
      obtain ⟨k, hk⟩ := exists_int_of_cos_sin_eq hc hs
      refine ⟨2 * k + 1, ?_⟩
      push_cast
      linarith
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, key 0 s t h⟩
  · exact absurd h (tetraCurve_pair_ne (s / 2) (t / 2))
  · exact absurd h.symm (tetraCurve_pair_ne (t / 2) (s / 2))
  · exact ⟨rfl, key 1 s t h⟩

/-- The model link with two components: the closed curve through the vertices `0` and `1` and
the closed curve through the vertices `2` and `3` of the tetrahedron. -/
def tetraLinkTwo : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff tetraPairCurve contDiff_tetraPairCurve periodic_tetraPairCurve
    deriv_tetraPairCurve_ne_zero injective_tetraPairCurve

/-- The model knot through the four vertices of the tetrahedron in the cyclic order `τ 0`,
`τ 1`, `τ 2`, `τ 3`: inside the ball from `τ 0` to `τ 1` and from `τ 2` to `τ 3`, outside the
ball from `τ 1` to `τ 2` and from `τ 3` to `τ 0`. -/
def tetraKnot (τ : Fin 4 → Fin 4) (hτ : Function.Injective τ) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  have hadj : ∀ j, τ j ≠ τ (j + 1) := fun j hj =>
    absurd (hτ hj) ((by decide : ∀ j : Fin 4, j ≠ j + 1) j)
  Link.ofContDiff (fun _ => tetraCurve (tetraFrame τ))
    (fun _ => contDiff_tetraCurve (norm_tetraFrame τ) (inner_tetraFrame hadj))
    (fun _ => tetraCurve_add_two_pi (tetraFrame τ))
    (fun _ => deriv_tetraCurve_ne_zero (norm_tetraFrame τ) (inner_tetraFrame hadj))
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨hc, hs⟩ := cos_sin_eq_of_tetraCurve_eq hτ h
      exact exists_int_of_cos_sin_eq hc hs⟩)

/-- The model knot through the vertices `0`, `3`, `2`, `1`, in this cyclic order. -/
def tetraLinkOne : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := tetraKnot ![0, 3, 2, 1] (by decide)

/-- The model knot through the vertices `0`, `2`, `3`, `1`, in this cyclic order. -/
def tetraLinkZero : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := tetraKnot ![0, 2, 3, 1] (by decide)

/-! ### The three links as sets -/

/-- The two arcs outside the ball that the three model links share. -/
def tetraOutside : Set (EuclideanSpace ℝ (Fin 3)) :=
  tetraOutLeg (tetraVertex 0) (tetraVertex 1) ∪ tetraOutLeg (tetraVertex 2) (tetraVertex 3)

/-- As a set, the knot `Knot.tetraKnot τ hτ` is the union of the arcs inside the ball from the
vertex `τ 0` to `τ 1` and from `τ 2` to `τ 3` and of the arcs outside the ball from `τ 1` to `τ 2`
and from `τ 3` to `τ 0`. -/
theorem carrier_tetraKnot (τ : Fin 4 → Fin 4) (hτ : Function.Injective τ) :
    (tetraKnot τ hτ).carrier =
      tetraInLeg (tetraVertex (τ 0)) (tetraVertex (τ 1)) ∪
        tetraOutLeg (tetraVertex (τ 1)) (tetraVertex (τ 2)) ∪
        tetraInLeg (tetraVertex (τ 2)) (tetraVertex (τ 3)) ∪
        tetraOutLeg (tetraVertex (τ 3)) (tetraVertex (τ 0)) := by
  have h : (tetraKnot τ hτ).carrier = range (tetraCurve (tetraFrame τ)) := by
    show ⋃ _ : Fin 1, range (tetraCurve (tetraFrame τ)) = _
    exact iUnion_const _
  rw [h, range_tetraCurve, setOf_tetraPoint]
  rfl

/-- The curve `Knot.tetraPairCurve i` runs through the arc inside the ball and the arc outside the
ball between the two vertices of its frame. -/
theorem range_tetraPairCurve (i : Fin 2) :
    range (tetraPairCurve i) =
      tetraInLeg (tetraPairFrame i 0) (tetraPairFrame i 1) ∪
        tetraOutLeg (tetraPairFrame i 0) (tetraPairFrame i 1) := by
  have h : range (tetraPairCurve i) = range (tetraCurve (tetraPairFrame i)) := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s / 2, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨2 * s, by rw [tetraPairCurve, mul_div_cancel_left₀ s two_ne_zero]⟩
  have e2 : tetraPairFrame i 2 = tetraPairFrame i 0 := by fin_cases i <;> rfl
  have e3 : tetraPairFrame i 3 = tetraPairFrame i 1 := by fin_cases i <;> rfl
  rw [h, range_tetraCurve, setOf_tetraPoint, e2, e3, tetraOutLeg_comm (tetraPairFrame i 1)]
  ext q
  simp only [mem_union]
  tauto

/-- As a set, the link `Knot.tetraLinkTwo` is the union of the image under `Knot.ballSqueeze` of the
edges `v₀v₁`, `v₂v₃` and of the shared arcs outside the ball. -/
theorem carrier_tetraLinkTwo :
    tetraLinkTwo.carrier = ballSqueeze '' tetraEdgePair ∪ tetraOutside := by
  have h : tetraLinkTwo.carrier = range (tetraPairCurve 0) ∪ range (tetraPairCurve 1) := by
    show ⋃ i : Fin 2, range (tetraPairCurve i) = _
    ext q
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  rw [h, range_tetraPairCurve, range_tetraPairCurve, tetraEdgePair, image_union, tetraOutside,
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 0) (norm_tetraVertex 1)
      (inner_tetraVertex_of_ne (by decide)),
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 2) (norm_tetraVertex 3)
      (inner_tetraVertex_of_ne (by decide))]
  show tetraInLeg (tetraVertex 0) (tetraVertex 1) ∪ tetraOutLeg (tetraVertex 0) (tetraVertex 1) ∪
    (tetraInLeg (tetraVertex 2) (tetraVertex 3) ∪ tetraOutLeg (tetraVertex 2) (tetraVertex 3)) = _
  ext q
  simp only [mem_union]
  tauto

/-- As a set, the knot `Knot.tetraLinkOne` is the union of the image under `Knot.ballSqueeze` of the
edges `v₀v₃`, `v₁v₂` and of the shared arcs outside the ball. -/
theorem carrier_tetraLinkOne :
    tetraLinkOne.carrier = ballSqueeze '' (thirdTurn '' tetraEdgePair) ∪ tetraOutside := by
  rw [tetraLinkOne, carrier_tetraKnot, image_thirdTurn_tetraEdgePair, image_union, tetraOutside,
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 0) (norm_tetraVertex 3)
      (inner_tetraVertex_of_ne (by decide)),
    segment_symm ℝ (tetraVertex 1) (tetraVertex 2),
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 2) (norm_tetraVertex 1)
      (inner_tetraVertex_of_ne (by decide)), tetraOutLeg_comm (tetraVertex 0) (tetraVertex 1),
    tetraOutLeg_comm (tetraVertex 2) (tetraVertex 3)]
  show tetraInLeg (tetraVertex 0) (tetraVertex 3) ∪ tetraOutLeg (tetraVertex 3) (tetraVertex 2) ∪
    tetraInLeg (tetraVertex 2) (tetraVertex 1) ∪ tetraOutLeg (tetraVertex 1) (tetraVertex 0) = _
  ext q
  simp only [mem_union]
  tauto

/-- As a set, the knot `Knot.tetraLinkZero` is the union of the image under `Knot.ballSqueeze` of
the edges `v₀v₂`, `v₃v₁` and of the shared arcs outside the ball. -/
theorem carrier_tetraLinkZero :
    tetraLinkZero.carrier =
      ballSqueeze '' (thirdTurn '' (thirdTurn '' tetraEdgePair)) ∪ tetraOutside := by
  rw [tetraLinkZero, carrier_tetraKnot, image_thirdTurn_image_thirdTurn_tetraEdgePair, image_union,
    tetraOutside,
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 0) (norm_tetraVertex 2)
      (inner_tetraVertex_of_ne (by decide)),
    ← tetraInLeg_eq_image_segment (norm_tetraVertex 3) (norm_tetraVertex 1)
      (inner_tetraVertex_of_ne (by decide)), tetraOutLeg_comm (tetraVertex 0) (tetraVertex 1)]
  show tetraInLeg (tetraVertex 0) (tetraVertex 2) ∪ tetraOutLeg (tetraVertex 2) (tetraVertex 3) ∪
    tetraInLeg (tetraVertex 3) (tetraVertex 1) ∪ tetraOutLeg (tetraVertex 1) (tetraVertex 0) = _
  ext q
  simp only [mem_union]
  tauto

/-- A point of the shared arcs outside the ball is a vertex of the tetrahedron or has norm
greater than `1`. -/
theorem exists_eq_tetraVertex_or_one_lt_norm {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ tetraOutside) :
    (∃ k, q = tetraVertex k) ∨ 1 < ‖q‖ := by
  rcases hq with hq | hq
  · rcases eq_or_eq_or_one_lt_norm_of_mem_tetraOutLeg (norm_tetraVertex 0) (norm_tetraVertex 1)
      (inner_tetraVertex_of_ne (by decide)) hq with h | h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inr h
  · rcases eq_or_eq_or_one_lt_norm_of_mem_tetraOutLeg (norm_tetraVertex 2) (norm_tetraVertex 3)
      (inner_tetraVertex_of_ne (by decide)) hq with h | h | h
    · exact Or.inl ⟨2, h⟩
    · exact Or.inl ⟨3, h⟩
    · exact Or.inr h

/-- The part inside the closed unit ball of the union of the shared arcs with the image under
`Knot.ballSqueeze` of a subset of the ball through the four vertices. -/
theorem image_ballSqueeze_union_inter {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P ⊆ closedBall 0 1)
    (hv : ∀ k, tetraVertex k ∈ P) :
    (ballSqueeze '' P ∪ tetraOutside) ∩ closedBall 0 1 = ballSqueeze '' P := by
  ext q
  constructor
  · rintro ⟨hq | hq, hB⟩
    · exact hq
    · rcases exists_eq_tetraVertex_or_one_lt_norm hq with ⟨k, rfl⟩ | h
      · exact ⟨tetraVertex k, hv k, ballSqueeze_of_one_le_norm (norm_tetraVertex k).ge⟩
      · rw [mem_closedBall_zero_iff] at hB
        linarith
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Or.inl ⟨p, hp, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact norm_ballSqueeze_le_one (mem_closedBall_zero_iff.1 (hP hp))

/-- The part outside the closed unit ball of the same union. -/
theorem image_ballSqueeze_union_diff {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P ⊆ closedBall 0 1) :
    (ballSqueeze '' P ∪ tetraOutside) \ closedBall 0 1 = tetraOutside \ closedBall 0 1 := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩ | hq, hB⟩
    · exact absurd (mem_closedBall_zero_iff.2
        (norm_ballSqueeze_le_one (mem_closedBall_zero_iff.1 (hP hp)))) hB
    · exact ⟨hq, hB⟩
  · rintro ⟨hq, hB⟩
    exact ⟨Or.inr hq, hB⟩

/-- The homeomorphism `Knot.ballSqueeze` is an isotopy inside the unit ball. -/
theorem isBallIsotopic_image_ballSqueeze (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsBallIsotopic S (ballSqueeze '' S) :=
  ⟨ballSqueeze, fun _ hp => ballSqueeze_of_one_le_norm hp, rfl⟩

/-! ### The three links inside and outside the unit ball -/

/-- Inside the closed unit ball the link `Knot.tetraLinkTwo` is the image of the edges `v₀v₁`,
`v₂v₃`. -/
theorem carrier_tetraLinkTwo_inter :
    tetraLinkTwo.carrier ∩ closedBall 0 1 = ballSqueeze '' tetraEdgePair := by
  rw [carrier_tetraLinkTwo]
  exact image_ballSqueeze_union_inter tetraEdgePair_subset_closedBall tetraVertex_mem_tetraEdgePair

/-- Inside the closed unit ball the knot `Knot.tetraLinkOne` is the image of the edges `v₀v₃`,
`v₁v₂`. -/
theorem carrier_tetraLinkOne_inter :
    tetraLinkOne.carrier ∩ closedBall 0 1 = ballSqueeze '' (thirdTurn '' tetraEdgePair) := by
  rw [carrier_tetraLinkOne]
  exact image_ballSqueeze_union_inter image_thirdTurn_subset_closedBall
    tetraVertex_mem_image_thirdTurn

/-- Inside the closed unit ball the knot `Knot.tetraLinkZero` is the image of the edges `v₀v₂`,
`v₃v₁`. -/
theorem carrier_tetraLinkZero_inter :
    tetraLinkZero.carrier ∩ closedBall 0 1 =
      ballSqueeze '' (thirdTurn '' (thirdTurn '' tetraEdgePair)) := by
  rw [carrier_tetraLinkZero]
  exact image_ballSqueeze_union_inter image_thirdTurn_image_thirdTurn_subset_closedBall
    tetraVertex_mem_image_thirdTurn_image_thirdTurn

/-- Outside the closed unit ball the knot `Knot.tetraLinkOne` is the link
`Knot.tetraLinkTwo`. -/
theorem carrier_tetraLinkOne_diff :
    tetraLinkOne.carrier \ closedBall 0 1 = tetraLinkTwo.carrier \ closedBall 0 1 := by
  rw [carrier_tetraLinkOne, carrier_tetraLinkTwo,
    image_ballSqueeze_union_diff image_thirdTurn_subset_closedBall,
    image_ballSqueeze_union_diff tetraEdgePair_subset_closedBall]

/-- Outside the closed unit ball the knot `Knot.tetraLinkZero` is the link
`Knot.tetraLinkTwo`. -/
theorem carrier_tetraLinkZero_diff :
    tetraLinkZero.carrier \ closedBall 0 1 = tetraLinkTwo.carrier \ closedBall 0 1 := by
  rw [carrier_tetraLinkZero, carrier_tetraLinkTwo,
    image_ballSqueeze_union_diff image_thirdTurn_image_thirdTurn_subset_closedBall,
    image_ballSqueeze_union_diff tetraEdgePair_subset_closedBall]

end Knot
