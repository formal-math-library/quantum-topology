/-
The hyperbolic plane and its polygons in the proofs on Montesinos knots, and the official ones.
-/
import Canon.Lemmas.Links3.Hyperbolic.FutureCone
import Canon.Lemmas.Montesinos.Polygon.Convex
import Canon.Published2.Hyperbolic.ConvexPolygon

/-!
# Polygons of the hyperbolic plane

The proofs on Montesinos knots describe the hyperbolic plane in three coordinates of which the last
one is time, with a form of signature `(2, 1)`.  Officially the time coordinate is the first one and
the signature is `(1, 2)`.  A cyclic permutation of the coordinates carries one description to the
other: points are sent to points, and convex polygons to convex polygons.

The polygons of the proofs have the additional property that the lines of two sides without a common
vertex do not meet.  This holds for every convex polygon without obtuse angles.

## Main definitions and results

* `Published2.Links.HyperbolicPolygon.toMinkowski`: the change of coordinates.
* `Published2.Links.HyperbolicPolygon.toMinkowski_mem_futureCone`: the points agree.
* `Published2.Links.HyperbolicPolygon.isConvexPolygon_iff`: the polygons of the proofs are the
  official ones in which sides without a common vertex lie on disjoint lines.
* `Published2.Links.HyperbolicPolygon.isConvexPolygon_iff_of_le`: without obtuse angles, the
  polygons agree.
-/

noncomputable section

open PolygonPlane Real

namespace Published2.Links.HyperbolicPolygon

/-- The change of coordinates from the plane of the proofs, where time is the last coordinate, to
Minkowski space, where it is the first one. -/
def toMinkowski : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.addRight (2 : Fin 3))

/-- The change of coordinates, written out. -/
theorem toMinkowski_apply (x : Fin 3 → ℝ) : toMinkowski x = ![x 2, x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

/-- The form of Minkowski space is the negative of the form of the proofs. -/
theorem form_toMinkowski (x y : Fin 3 → ℝ) :
    MinkowskiSpace.form 3 (toMinkowski x) (toMinkowski y) = -form x y := by
  rw [toMinkowski_apply, toMinkowski_apply, form_apply, MinkowskiSpace.form, Matrix.toBilin'_apply]
  simp [Fin.sum_univ_three, Matrix.diagonal_apply]
  ring

/-- **The points of the hyperbolic plane agree**: the timelike vectors of the future in the proofs
are those of the official future cone. -/
theorem toMinkowski_mem_futureCone {x : Fin 3 → ℝ} :
    toMinkowski x ∈ Published3.Hyperbolic.futureCone 2 ↔ x ∈ future := by
  show Hyperboloid.lorentzForm 2 (toMinkowski x) < 0 ∧ 0 < x 2 ↔ _
  rw [Published3.Hyperbolic.lorentzForm_eq_neg_form, form_toMinkowski, neg_neg]
  rfl

variable {r : ℕ} {α k : ZMod r → ℕ} {m v : ZMod r → Fin 3 → ℝ} {θ : ZMod r → ℝ}

/-- **Convex polygons.**  For every family of at least three lines and points, they are the sides
and the vertices of a convex polygon in the sense of the proofs exactly when they are so officially,
with the angles `k π / α`, and the lines of sides without a common vertex do not meet. -/
theorem isConvexPolygon_iff (hr : 3 ≤ r) : PolygonPlane.IsConvexPolygon α m v k ↔
    Hyperbolic.IsConvexPolygon (fun i => toMinkowski (m i)) (fun i => toMinkowski (v i))
      (fun i => k i * π / α i) ∧
    ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → form (m i) (m j) ≤ -1 := by
  have key (i : ZMod r) : k i * π / α i ∈ Set.Ioo 0 π ↔ 1 ≤ k i ∧ k i < α i := by
    constructor
    · rintro ⟨h0, h1⟩
      have hα : α i ≠ 0 := fun h => by simp [h] at h0
      have hk : k i ≠ 0 := fun h => by simp [h] at h0
      have hα' : (0 : ℝ) < α i := by exact_mod_cast Nat.pos_of_ne_zero hα
      rw [div_lt_iff₀ hα', mul_comm π, mul_lt_mul_iff_left₀ pi_pos] at h1
      exact ⟨Nat.one_le_iff_ne_zero.2 hk, by exact_mod_cast h1⟩
    · rintro ⟨h0, h1⟩
      have hk : (0 : ℝ) < k i := by exact_mod_cast h0
      have hα : (k i : ℝ) < α i := by exact_mod_cast h1
      have hα' := hk.trans hα
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hα', mul_comm π]
      exact mul_lt_mul_of_pos_right hα pi_pos
  constructor
  · intro h
    refine ⟨⟨hr, fun i => toMinkowski_mem_futureCone.2 (h.mem_future i), fun i => ?_, fun i => ?_,
      fun i j hj hj1 => ?_, fun i => ⟨(key i).2 (h.mem_Ioo i), ?_⟩⟩, h.far⟩
    · rw [form_toMinkowski, h.unit]
    · rw [form_toMinkowski, form_toMinkowski, h.orth_left, h.orth_right, neg_zero]
      exact ⟨rfl, rfl⟩
    · rw [form_toMinkowski, neg_lt_zero]
      exact h.pos i j hj hj1
    · rw [form_toMinkowski, h.angle, neg_neg]
  · rintro ⟨h, hfar⟩
    refine ⟨fun i => ?_, fun i => toMinkowski_mem_futureCone.1 (h.vertex_mem i), fun i => ?_,
      fun i => ?_, fun i j hj hj1 => ?_, fun i => (key i).1 (h.angle i).1, fun i => ?_, hfar⟩
    · simpa [form_toMinkowski] using h.normal_self i
    · simpa [form_toMinkowski] using (h.normal_vertex i).1
    · simpa [form_toMinkowski] using (h.normal_vertex i).2
    · simpa [form_toMinkowski] using h.convex i j hj hj1
    · rw [← (h.angle i).2, form_toMinkowski, neg_neg]

section Acute

variable
  (h : Hyperbolic.IsConvexPolygon (fun i => toMinkowski (m i)) (fun i => toMinkowski (v i)) θ)

include h

private theorem unit (i : ZMod r) : form (m i) (m i) = 1 := by
  simpa [form_toMinkowski] using h.normal_self i

private theorem left (i : ZMod r) : form (m i) (v i) = 0 := by
  simpa [form_toMinkowski] using (h.normal_vertex i).1

private theorem right (i : ZMod r) : form (m (i + 1)) (v i) = 0 := by
  simpa [form_toMinkowski] using (h.normal_vertex i).2

private theorem pos {i j : ZMod r} (hj : j ≠ i) (hj1 : j + 1 ≠ i) : 0 < form (m i) (v j) := by
  simpa [form_toMinkowski] using h.convex i j hj hj1

private theorem nonneg (i j : ZMod r) : 0 ≤ form (m i) (v j) := by
  by_cases h1 : j = i
  · rw [h1, left h]
  by_cases h2 : j + 1 = i
  · rw [← h2, right h]
  · exact (pos h h1 h2).le

/-- A vector on the lines of two neighbouring sides is a multiple of their common vertex. -/
private theorem exists_smul_vertex {i : ZMod r} {x : Fin 3 → ℝ} (h0 : form (m i) x = 0)
    (h1 : form (m (i + 1)) x = 0) : ∃ s : ℝ, x = s • v i := by
  have hne : cross (m i) (m (i + 1)) ≠ 0 := fun e => by
    have h' := form_cross_self (m i) (m (i + 1))
    have h'' := (h.angle i).2
    rw [form_toMinkowski] at h''
    rw [e, unit h, unit h, ← neg_sq, h''] at h'
    have := sin_pos_of_pos_of_lt_pi (h.angle i).1.1 (h.angle i).1.2
    simp at h'
    nlinarith [sin_sq_add_cos_sq (θ i)]
  obtain ⟨s, hs⟩ := exists_smul_cross hne h0 h1
  obtain ⟨t, ht⟩ := exists_smul_cross hne (left h i) (right h i)
  have ht0 : t ≠ 0 := fun e => by
    have := (toMinkowski_mem_futureCone.1 (h.vertex_mem i)).2
    simp [ht, e] at this
  exact ⟨s / t, by rw [ht, hs, smul_smul, div_mul_cancel₀ _ ht0]⟩

/-- The neighbours of a side meet it at angles that are not obtuse. -/
private theorem nonpos (hθ : ∀ i, θ i ≤ π / 2) (i : ZMod r) : form (m i) (m (i + 1)) ≤ 0 := by
  have h1 := (h.angle i).2
  rw [form_toMinkowski] at h1
  have h2 := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(h.angle i).1.1, pi_pos] : -(π / 2) ≤ θ i) (hθ i)
  linarith

/-- A point on the line of a side that lies beyond the end of this side is on the inner side of all
other lines but the next one, if there are no obtuse angles. -/
private theorem pos_of_beyond (hθ : ∀ i, θ i ≤ π / 2) {i : ZMod r} {z : Fin 3 → ℝ}
    (hz : z ∈ future) (h0 : form (m i) z = 0) (h1 : form (m (i + 1)) z < 0) {j : ZMod r}
    (hj : j ≠ i) (hj1 : j ≠ i + 1) : 0 < form (m j) z := by
  have hr := h.three_le
  have : Fact (1 < r) := ⟨by omega⟩
  have hi1 := add_one_ne_self i
  have hi2 := add_two_ne_self hr i
  have hp := toMinkowski_mem_futureCone.1 (h.vertex_mem i)
  have hq := toMinkowski_mem_futureCone.1 (h.vertex_mem (i + 1))
  have haq := pos h hi1 hi2
  have hcp := pos h hi2.symm (add_one_ne_self (i + 1)).symm
  have hab := nonpos h hθ i
  have hbc := nonpos h hθ (i + 1)
  -- the next line but one
  have h2 : 0 < form (m (i + 1 + 1)) z := by
    set x := form (m (i + 1)) z
    set t := -x * form (m i) (m (i + 1)) / form (m i) (v (i + 1)) with ht
    have ht0 : t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hab) haq.le
    obtain ⟨s, hs⟩ : ∃ s : ℝ, z - x • m (i + 1) - t • v (i + 1) = s • v i := by
      refine exists_smul_vertex h ?_ ?_
      · simp only [map_sub, map_smul, smul_eq_mul, h0, ht]
        field_simp
        ring
      · simp [unit h, left h, x]
    have hs' : z = x • m (i + 1) + t • v (i + 1) + s • v i := by
      rw [← hs]; module
    have e1 : form z z = x * x + t * form z (v (i + 1)) + s * form z (v i) := by
      conv_lhs => rw [hs', map_add, map_add, map_smul, map_smul, map_smul, ← hs', form_comm z]
      rfl
    have e2 : form (m (i + 1 + 1)) z =
        x * form (m (i + 1)) (m (i + 1 + 1)) + s * form (m (i + 1 + 1)) (v i) := by
      conv_lhs => rw [hs', map_add, map_add, map_smul, map_smul, map_smul, right h, form_comm,
        smul_zero, add_zero]
      rfl
    have hs0 : 0 < s := by
      by_contra hs0
      nlinarith [hz.1, mul_self_nonneg x, mul_nonneg_of_nonpos_of_nonpos ht0 (form_neg hz hq).le,
        mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hs0) (form_neg hz hp).le]
    rw [e2]
    nlinarith [mul_pos hs0 hcp, mul_nonneg_of_nonpos_of_nonpos h1.le hbc]
  rcases eq_or_ne j (i + 1 + 1) with rfl | hj2
  · exact h2
  -- the other lines, through a vertex `w` on them
  set w := v (j - 1) with hw
  have hw0 : form (m j) w = 0 := by
    simpa using right h (j - 1)
  have hw1 : 0 < form (m (i + 1)) w := pos h (fun e => hj2 (by rw [← e]; ring)) (by simpa using hj1)
  set c := form (m (i + 1)) z / form (m (i + 1)) w with hc
  have hc0 : c < 0 := div_neg_of_neg_of_pos h1 hw1
  set b := -c * form (m i) w / form (m i) (v (i + 1)) with hb
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) (nonneg h _ _)) haq.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, z - c • w - b • v (i + 1) = a • v i := by
    refine exists_smul_vertex h ?_ ?_
    · simp only [map_sub, map_smul, smul_eq_mul, h0, hb]
      field_simp
      ring
    · simp only [map_sub, map_smul, smul_eq_mul, left h, hc]
      field_simp
      ring
  have ha' : z = c • w + b • v (i + 1) + a • v i := by
    rw [← ha]; module
  have key (u : Fin 3 → ℝ) :
      form u z = c * form u w + b * form u (v (i + 1)) + a * form u (v i) := by
    conv_lhs => rw [ha', map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  have ha0 : 0 < a := by
    have := key (m (i + 1 + 1))
    rw [right h] at this
    by_contra ha0
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 ha0) (neg_nonpos.2 hcp.le),
      mul_nonneg (neg_nonneg.2 hc0.le) (nonneg h (i + 1 + 1) (j - 1))]
  rw [key, hw0]
  nlinarith [mul_pos ha0 (pos h hj.symm hj1.symm), mul_nonneg hb0 (nonneg h j (i + 1))]

/-- The polygon passed in the opposite sense. -/
private theorem reverse : Hyperbolic.IsConvexPolygon (fun i => toMinkowski (m (-i)))
    (fun i => toMinkowski (v (-i - 1))) (fun i => θ (-i - 1)) where
  three_le := h.three_le
  vertex_mem i := h.vertex_mem _
  normal_self i := h.normal_self _
  normal_vertex i := by
    have h1 := h.normal_vertex (-i - 1)
    rw [sub_add_cancel] at h1
    exact ⟨h1.2, by rw [neg_add']; exact h1.1⟩
  convex i j hj hj1 := h.convex _ _ (fun e => hj1 (by linear_combination -e))
    (fun e => hj (by linear_combination -e))
  angle i := by
    have h1 := h.angle (-i - 1)
    rw [sub_add_cancel, form_toMinkowski, form_comm, ← form_toMinkowski] at h1
    exact ⟨h1.1, by rw [neg_add']; exact h1.2⟩

/-- **Polygons without obtuse angles.**  In every official convex polygon without obtuse angles the
lines of two sides without a common vertex do not meet. -/
theorem form_le_neg_one (hθ : ∀ i, θ i ≤ π / 2) {i j : ZMod r} (hj : j ≠ i) (hj1 : j ≠ i + 1)
    (hi1 : i ≠ j + 1) : form (m i) (m j) ≤ -1 := by
  have hr := h.three_le
  have : Fact (1 < r) := ⟨by omega⟩
  have hp := toMinkowski_mem_futureCone.1 (h.vertex_mem i)
  have hq := toMinkowski_mem_futureCone.1 (h.vertex_mem j)
  have hjp : 0 < form (m j) (v i) := pos h hj.symm hj1.symm
  by_contra hc
  rcases lt_or_ge (form (m i) (m j)) 1 with hc1 | hc1
  · -- the lines meet in a point `z`
    obtain ⟨z, hz, hiz, hjz⟩ := exists_future_orthogonal (unit h i) (unit h j) (by nlinarith)
    have hz1 : 0 ≤ form (m (i + 1)) z := not_lt.1 fun hlt =>
      (pos_of_beyond h hθ hz hiz hlt hj hj1).ne' hjz
    have hz2 : 0 ≤ form (m (i - 1)) z := not_lt.1 fun hlt => by
      have := pos_of_beyond (reverse h) (fun i => hθ _) (i := -i) (j := -j) hz (by rwa [neg_neg])
        (by rwa [neg_add', neg_neg]) (fun e => hj (neg_injective e))
        (fun e => hi1 (by linear_combination e))
      rw [neg_neg] at this
      exact this.ne' hjz
    have hr1 : 0 < form (m (i + 1)) (v (i - 1)) :=
      pos h (fun e => add_two_ne_self hr (i - 1) (by rw [sub_add_cancel, e])) (by simp)
    have hr2 : 0 < form (m (i - 1)) (v i) :=
      pos h (fun e => add_one_ne_self (i - 1) (by rwa [sub_add_cancel]))
        (fun e => add_two_ne_self hr (i - 1) (by rw [sub_add_cancel, e]))
    have hr3 : 0 < form (m j) (v (i - 1)) :=
      pos h (fun e => hi1 (by rw [← e, sub_add_cancel])) (by rwa [sub_add_cancel, ne_comm])
    set a := form (m (i + 1)) z / form (m (i + 1)) (v (i - 1)) with ha
    have hi0 : form (m i) (v (i - 1)) = 0 := by simpa using right h (i - 1)
    obtain ⟨b, hb⟩ : ∃ b : ℝ, z - a • v (i - 1) = b • v i := by
      refine exists_smul_vertex h ?_ ?_
      · simp only [map_sub, map_smul, smul_eq_mul, hiz, hi0, mul_zero, sub_zero]
      · simp only [map_sub, map_smul, smul_eq_mul, ha]
        field_simp
        ring
    have hz' : z = a • v (i - 1) + b • v i := by
      rw [← hb]; module
    have key (u : Fin 3 → ℝ) : form u z = a * form u (v (i - 1)) + b * form u (v i) := by
      conv_lhs => rw [hz', map_add, map_smul, map_smul]
      rfl
    have ha0 : 0 ≤ a := div_nonneg hz1 hr1.le
    have hb0 : 0 ≤ b := by
      rw [key, left h, mul_zero, zero_add] at hz2
      exact nonneg_of_mul_nonneg_left hz2 hr2
    rw [key, add_eq_zero_iff_of_nonneg (mul_nonneg ha0 hr3.le) (mul_nonneg hb0 hjp.le),
      mul_eq_zero_iff_right hr3.ne', mul_eq_zero_iff_right hjp.ne'] at hjz
    simpa [hz', hjz.1, hjz.2] using hz.2
  · -- one of the two half-planes contains the other one
    have hy : form (m i - m j) (m i - m j) ≤ 0 := by
      simp only [map_sub, LinearMap.sub_apply, unit h, form_comm (m j) (m i)]
      linarith
    have h1 : form (m i - m j) (v i) < 0 := by
      simp only [map_sub, LinearMap.sub_apply, left h]
      linarith
    have h2 : 0 < form (m i - m j) (v j) := by
      simp only [map_sub, LinearMap.sub_apply, left h]
      linarith [pos h hj hi1.symm]
    have := form_mul_form_pos hy (fun e => by simp [e] at h1) hp hq
    nlinarith

end Acute

/-- **Convex polygons without obtuse angles.**  For every family of at least three lines and points
and all angles `k π / α ≤ π / 2`, the lines and points are the sides and the vertices of a convex
polygon with these angles in the sense of the proofs exactly when they are so officially. -/
theorem isConvexPolygon_iff_of_le (hr : 3 ≤ r) (hk : ∀ i, 2 * k i ≤ α i) :
    PolygonPlane.IsConvexPolygon α m v k ↔ Hyperbolic.IsConvexPolygon (fun i => toMinkowski (m i))
      (fun i => toMinkowski (v i)) (fun i => k i * π / α i) := by
  refine (isConvexPolygon_iff hr).trans (and_iff_left_of_imp fun h i j => form_le_neg_one h ?_)
  intro i
  have h1 : (2 : ℝ) * k i ≤ α i := by exact_mod_cast hk i
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  nlinarith [pi_pos]

end Published2.Links.HyperbolicPolygon
