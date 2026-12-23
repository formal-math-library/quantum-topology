/-
A torsion-free group of isometries of hyperbolic 3-space with a fundamental domain of two regular
ideal tetrahedra.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.KnotResurgence.IdealDeveloping.NullVector
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Tiles

/-!
# The group of the figure-eight knot as a group of isometries

The regular ideal tetrahedron with the vertices `∞` and the cube roots of unity gives coordinates on
hyperbolic 3-space.  The products of an even number of crossings of sides are isometries, and they
form a group that acts freely and properly discontinuously.

## Main definitions

* `FurtherTheorems.FigureEight.coord`: the coordinates of a point.
* `FurtherTheorems.FigureEight.group`: the group.

## Main results

* `FurtherTheorems.FigureEight.group_le`: the isometries preserve orientation.
* `FurtherTheorems.FigureEight.model`: the orbit space as a complete hyperbolic manifold.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace
open _root_.UpperHalfSpace (minkowskiPairing)

namespace FurtherTheorems.FigureEight

/-- The coordinates with respect to the null vectors of `∞` and the cube roots of unity, scaled to
equal pairings. -/
def frame : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![3 / 2 * x 0 + x 1 + x 2 + x 3, x 1 - (x 2 + x 3) / 2, √3 / 2 * (x 2 - x 3),
    3 / 2 * x 0]
  invFun X := ![2 / 3 * X 3, (X 0 - X 3 + 2 * X 1) / 3, (X 0 - X 3 - X 1) / 3 + √3 / 3 * X 2,
    (X 0 - X 3 - X 1) / 3 - √3 / 3 * X 2]
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    ext j
    fin_cases j <;> simp
    · ring
    · ring
    · linear_combination (x 2 - x 3) / 6 * h
    · linear_combination (x 3 - x 2) / 6 * h
  right_inv X := by
    have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    ext j
    fin_cases j <;> simp
    · ring
    · ring
    · linear_combination X 2 / 3 * h
    · ring

/-- The pairing in these coordinates. -/
theorem pairing_frame (x y : Fin 4 → ℝ) : minkowskiPairing (frame x) (frame y) =
    3 / 2 * ((∑ j, x j) * (∑ j, y j) - ∑ j, x j * y j) := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [minkowskiPairing, frame, Fin.sum_univ_four, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val]
  linear_combination -(x 2 - x 3) * (y 2 - y 3) / 4 * h

/-- The coordinates of a point of hyperbolic space. -/
def coord (p : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ := frame.symm (sheetVector p)

theorem coord_injective : Function.Injective coord :=
  frame.symm.injective.comp sheetVector_injective

theorem frame_coord (p : Hyperbolic.UpperHalfSpace) : frame (coord p) = sheetVector p :=
  frame.apply_symm_apply _

theorem form_coord (p : Hyperbolic.UpperHalfSpace) : form (coord p) = 2 / 3 := by
  have h := pairing_frame (coord p) (coord p)
  rw [frame_coord, sheetVector_self] at h
  simp only [form, sq]
  linarith

/-- The last entry of a future vector is less than the first. -/
theorem sum_symm_pos {X : Fin 4 → ℝ} (h : 0 < minkowskiPairing X X) (h0 : 0 < X 0) :
    0 < ∑ j, frame.symm X j := by
  have h1 : |X 3| < X 0 := abs_lt_of_sq_lt_sq (by simp only [minkowskiPairing] at h; nlinarith) h0.le
  have h2 : ∑ j, frame.symm X j = X 0 - X 3 / 3 := by
    simp [frame, Fin.sum_univ_four]
    ring
  rw [h2]
  linarith [(abs_lt.1 h1).2]

theorem sum_coord_pos (p : Hyperbolic.UpperHalfSpace) : 0 < ∑ j, coord p j :=
  sum_symm_pos (by rw [sheetVector_self]; exact one_pos) (sheetVector_zero_pos p)

/-- A future vector of square `2 / 3` is the vector of the coordinates of a point. -/
theorem exists_coord_eq {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j) (hx : form x = 2 / 3) :
    ∃ p, coord p = x := by
  have h1 : minkowskiPairing (frame x) (frame x) = 1 := by
    rw [pairing_frame]
    simp only [form, sq] at hx
    rw [hx]
    norm_num
  have h0 : 0 < frame x 0 := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp only [minkowskiPairing, h] at h1
      nlinarith [sq_nonneg (frame x 1), sq_nonneg (frame x 2), sq_nonneg (frame x 3)]
    · have := sum_symm_pos (X := -frame x) (by
        have : minkowskiPairing (-frame x) (-frame x) = 1 := by simpa [minkowskiPairing] using h1
        rw [this]
        exact one_pos) (neg_pos.2 h)
      rw [map_neg, LinearEquiv.symm_apply_apply] at this
      simp only [Pi.neg_apply, Finset.sum_neg_distrib] at this
      linarith
  obtain ⟨p, hp⟩ := exists_sheetVector_eq h1 h0
  exact ⟨p, by rw [coord, hp, LinearEquiv.symm_apply_apply]⟩

/-- The crossings keep the pairing. -/
theorem pairing_act (w : List (Fin 4)) (X Y : Fin 4 → ℝ) :
    minkowskiPairing (frame (act ℝ w (frame.symm X))) (frame (act ℝ w (frame.symm Y))) =
      minkowskiPairing X Y := by
  have h : ∀ x y : Fin 4 → ℝ, minkowskiPairing (frame x) (frame y) =
      3 / 4 * (form (x + y) - form x - form y) := fun x y => by
    rw [pairing_frame]
    simp only [form, Fin.sum_univ_four, Pi.add_apply]
    ring
  rw [h, ← map_add, form_act, form_act, form_act, ← h, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The crossings act on hyperbolic space. -/
theorem exists_coord_act (w : List (Fin 4)) (p : Hyperbolic.UpperHalfSpace) :
    ∃ q, coord q = act ℝ w (coord p) :=
  exists_coord_eq (sum_act_pos (sum_coord_pos p) (by rw [form_coord]; norm_num) w)
    (by rw [form_act, form_coord])

/-- The isometry of a chain of crossings. -/
theorem exists_isometry (w : List (Fin 4)) :
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ p, coord (g p) = act ℝ w (coord p) := by
  let L := frame.toLinearMap ∘ₗ act ℝ w ∘ₗ frame.symm.toLinearMap
  obtain ⟨q, hq⟩ := exists_coord_act w (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  obtain ⟨g, hg⟩ := exists_isometryEquiv_linearOf_eq (L := L) (pairing_act w)
    (X₀ := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) (by
      show 0 < frame (act ℝ w (coord _)) 0
      rw [← hq, frame_coord]
      exact sheetVector_zero_pos q)
  refine ⟨g, fun p => ?_⟩
  rw [coord, ← linearOf_sheetVector, hg]
  exact frame.symm_apply_apply _

/-- **The group** of the figure-eight knot: the isometries of the chains of an even number of
crossings. -/
def group : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  carrier := {g | ∃ w : List (Fin 4), Even w.length ∧ ∀ p, coord (g p) = act ℝ w (coord p)}
  mul_mem' := by
    rintro g h ⟨w, hw, hg⟩ ⟨v, hv, hh⟩
    exact ⟨w ++ v, by rw [List.length_append]; exact hw.add hv, fun p => by
      rw [IsometryEquiv.mul_apply, hg, hh, act_append, Module.End.mul_apply]⟩
  one_mem' := ⟨[], by simp, fun p => rfl⟩
  inv_mem' := by
    rintro g ⟨w, hw, hg⟩
    refine ⟨back w, by simpa [back] using hw, fun p => ?_⟩
    have h := hg (g⁻¹ p)
    rw [IsometryEquiv.apply_inv_self] at h
    rw [h, ← Module.End.mul_apply, act_back_mul, Module.End.one_apply]

/-- The action is free. -/
theorem eq_one_of_apply_eq {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ group) {p : Hyperbolic.UpperHalfSpace} (h : g p = p) : g = 1 := by
  obtain ⟨w, -, hw⟩ := hg
  have h1 : act ℝ w = 1 := act_real_eq_one <| act_eq_one_of_act_eq (sum_coord_pos p)
    (by rw [form_coord]; norm_num) (by rw [← hw, h])
  exact IsometryEquiv.ext fun q => coord_injective (by rw [hw, h1]; rfl)

/-- The action is properly discontinuous. -/
theorem finite_group (c : Hyperbolic.UpperHalfSpace) (r : ℝ) :
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace |
      g ∈ group ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  set κ : ℝ := √(1 / 18) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by norm_num)
  have hκ2 : κ * κ = 1 / 18 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨o, ho⟩ := exists_coord_eq (x := κ • 1)
    (by simp; positivity)
    (by simp only [form, Fin.sum_univ_four, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linear_combination 12 * hκ2)
  set R := 2 * (dist c o + r) with hR
  refine Set.Finite.of_finite_image (f := fun g => coord (g o))
    (((finite_future (4 * Real.cosh R)).image fun v => κ • fun j => (v j : ℝ)).subset ?_) ?_
  · rintro _ ⟨g, ⟨⟨w, -, hw⟩, q, ⟨q', hq', rfl⟩, hq⟩, rfl⟩
    have h1 : coord (g o) = κ • fun j => (act ℤ w 1 j : ℝ) := by
      rw [hw, ho, map_smul, act_one]
    refine ⟨act ℤ w 1, ⟨sum_act_pos (by simp) (by simp [form]) w, by rw [form_act]; simp [form], ?_⟩,
      h1.symm⟩
    have h2 : dist (g o) o ≤ R := by
      have h3 := dist_triangle (g o) (g q') c
      have h4 := dist_triangle (g o) c o
      have h5 := dist_triangle o c q'
      rw [g.isometry.dist_eq] at h3
      rw [dist_comm o c, dist_comm c q'] at h5
      have := Metric.mem_closedBall.1 hq'
      have := Metric.mem_closedBall.1 hq
      linarith
    have h3 : Real.cosh (dist (g o) o) = (∑ j, act ℤ w 1 j : ℤ) / 4 := by
      rw [cosh_dist_eq_pairing, ← frame_coord, ← frame_coord, pairing_frame, h1, ho]
      simp only [Fin.sum_univ_four, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      push_cast
      linear_combination (9 / 2) * (act ℤ w 1 0 + act ℤ w 1 1 + act ℤ w 1 2 + act ℤ w 1 3 : ℝ) * hκ2
    have h4 : Real.cosh (dist (g o) o) ≤ Real.cosh R := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
      exact h2.trans (le_abs_self _)
    linarith
  · rintro g ⟨hg, -⟩ h ⟨hh, -⟩ heq
    have h1 := coord_injective heq
    have h2 : (h⁻¹ * g) o = o := by
      rw [IsometryEquiv.mul_apply, h1, IsometryEquiv.inv_apply_self]
    exact (inv_mul_eq_one.1 (eq_one_of_apply_eq (group.mul_mem (group.inv_mem hh) hg) h2)).symm

theorem det_act_real (w : List (Fin 4)) : LinearMap.det (act ℝ w) = (-1) ^ w.length := by
  have h : LinearMap.toMatrix' (act ℝ w) =
      (Int.castRingHom ℝ).mapMatrix (LinearMap.toMatrix' (act ℤ w)) := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix'_apply,
      LinearMap.toMatrix'_apply, ← comp_single (Int.castRingHom ℝ), map_act]
    rfl
  rw [← LinearMap.det_toMatrix', h, ← RingHom.map_det, LinearMap.det_toMatrix', det_act]
  simp

/-- The isometries preserve orientation. -/
theorem group_le : group ≤ orientationPreserving := by
  rintro g ⟨w, hw, hg⟩
  refine (det_linearOf_pos_iff g).1 ?_
  have h : linearOf g = frame.toLinearMap ∘ₗ act ℝ w ∘ₗ frame.symm.toLinearMap :=
    linearMap_ext_sheetVector fun p => by
      rw [linearOf_sheetVector, ← frame_coord, hg]
      rfl
  rw [h, LinearMap.det_conj, det_act_real, hw.neg_one_pow]
  exact one_pos

/-- **The orbit space** as a complete hyperbolic 3-manifold. -/
def model : CompleteStructure (MulAction.orbitRel.Quotient group Hyperbolic.UpperHalfSpace) where
  Γ := group
  free _ hg _ h := eq_one_of_apply_eq hg h
  properlyDiscontinuous := finite_group
  homeomorph := Homeomorph.refl _

end FurtherTheorems.FigureEight

end
