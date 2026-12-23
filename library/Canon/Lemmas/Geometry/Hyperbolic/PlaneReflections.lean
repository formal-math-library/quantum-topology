/-
The isometries of hyperbolic 3-space are products of reflections in planes.
-/
import Canon.Geometry.Hyperbolic.RegularSimplex
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Reflections in the planes of hyperbolic 3-space

The planes of the upper half-space are the vertical planes and the hemispheres with centre on the
boundary.  The reflections in them, Euclidean reflections and inversions, preserve the hyperbolic
distance, and every bijection of the upper half-space that preserves it is a product of them.

## Main results

* `UpperHalfSpace.planeReflections`: the reflections in the planes.
* `UpperHalfSpace.hyperbolicDist_of_mem_planeReflections`: they preserve the distance.
* `UpperHalfSpace.mem_closure_planeReflections`: every isometry is a product of them.
-/

open EuclideanGeometry
open scoped RealInnerProductSpace

noncomputable section

namespace UpperHalfSpace

/-- The reflections in the planes of hyperbolic 3-space: the reflections in the vertical planes
`⟪x, n⟫ = d`, where `n` is a horizontal unit vector, and the inversions in the hemispheres with a
centre `c` on the boundary. -/
def planeReflections : Set (Equiv.Perm UpperHalfSpace) :=
  {γ | ∃ (n : EuclideanSpace ℝ (Fin 3)) (d : ℝ), n 2 = 0 ∧ ‖n‖ = 1 ∧
    ∀ p, (γ p).coe = p.coe - (2 * (⟪p.coe, n⟫ - d)) • n} ∪
  {γ | ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c 2 = 0 ∧ 0 < r ∧
    ∀ p, (γ p).coe = inversion c r p.coe}

/-- Two pairs of points have the same hyperbolic distance if the squares of their Euclidean
distances have the same ratio to the products of the heights. -/
theorem hyperbolicDist_eq_iff (p q p' q' : UpperHalfSpace) :
    hyperbolicDist p q = hyperbolicDist p' q' ↔
      ‖p.coe - q.coe‖ ^ 2 / (p.coe 2 * q.coe 2) =
        ‖p'.coe - q'.coe‖ ^ 2 / (p'.coe 2 * q'.coe 2) := by
  have h : ∀ a b : UpperHalfSpace, hyperbolicDist a b =
      2 * Real.arsinh (Real.sqrt (‖a.coe - b.coe‖ ^ 2 / (a.coe 2 * b.coe 2)) / 2) := fun a b => by
    rw [hyperbolicDist, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), div_div,
      mul_comm (Real.sqrt _) 2]
  have h0 : ∀ a b : UpperHalfSpace, 0 ≤ ‖a.coe - b.coe‖ ^ 2 / (a.coe 2 * b.coe 2) := fun a b =>
    div_nonneg (sq_nonneg _) (mul_pos a.height_pos b.height_pos).le
  rw [h, h, mul_right_inj' two_ne_zero, Real.arsinh_inj, div_left_inj' two_ne_zero,
    Real.sqrt_inj (h0 _ _) (h0 _ _)]

/-- The height of the inverse of a point in a hemisphere. -/
theorem inversion_apply_two {c : EuclideanSpace ℝ (Fin 3)} (hc : c 2 = 0) (r : ℝ)
    (p : UpperHalfSpace) : inversion c r p.coe 2 = (r / dist p.coe c) ^ 2 * p.coe 2 := by
  simp [inversion, hc]

/-- A point of the half-space is no boundary point. -/
theorem coe_ne_of_apply_two {c : EuclideanSpace ℝ (Fin 3)} (hc : c 2 = 0) (p : UpperHalfSpace) :
    p.coe ≠ c := fun h => p.height_pos.ne' (h ▸ hc)

/-- **The reflections in planes are isometries.** -/
theorem hyperbolicDist_of_mem_planeReflections {γ : Equiv.Perm UpperHalfSpace}
    (hγ : γ ∈ planeReflections) (p q : UpperHalfSpace) :
    hyperbolicDist (γ p) (γ q) = hyperbolicDist p q := by
  rw [hyperbolicDist_eq_iff]
  obtain ⟨n, d, hn, hn1, h⟩ | ⟨c, r, hc, hr, h⟩ := hγ
  · have hheight : ∀ x, (γ x).coe 2 = x.coe 2 := fun x => by simp [h, hn]
    have hdiff : (γ p).coe - (γ q).coe =
        (p.coe - q.coe) - (2 * ⟪p.coe - q.coe, n⟫) • n := by
      rw [h, h, inner_sub_left]
      module
    rw [hheight, hheight, hdiff]
    congr 1
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn1, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · have hp := coe_ne_of_apply_two hc p
    have hq := coe_ne_of_apply_two hc q
    have hp0 := dist_ne_zero.2 hp
    have hq0 := dist_ne_zero.2 hq
    have := p.height_pos.ne'
    have := q.height_pos.ne'
    rw [← dist_eq_norm, ← dist_eq_norm, h, h, dist_inversion_inversion hp hq,
      inversion_apply_two hc, inversion_apply_two hc]
    field_simp

/-- **The plane between two points**: the reflection in it exchanges them and fixes every point that
is as far from the one as from the other. -/
theorem exists_mem_planeReflections {x y : UpperHalfSpace} (hxy : x ≠ y) :
    ∃ γ ∈ planeReflections, γ x = y ∧
      ∀ p, hyperbolicDist p x = hyperbolicDist p y → γ p = p := by
  have hx := x.height_pos
  have hy := y.height_pos
  have hne : ‖x.coe - y.coe‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hxy (UpperHalfSpace.ext h))
  rcases eq_or_ne (x.coe 2) (y.coe 2) with h2 | h2
  · set n : EuclideanSpace ℝ (Fin 3) := ‖x.coe - y.coe‖⁻¹ • (x.coe - y.coe) with hn
    set d : ℝ := ⟪(1 / 2 : ℝ) • (x.coe + y.coe), n⟫ with hd
    have hn2 : n 2 = 0 := by simp [hn, h2]
    have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
    let f : UpperHalfSpace → UpperHalfSpace := fun p =>
      ⟨p.coe - (2 * (⟪p.coe, n⟫ - d)) • n, by
        show 0 < (p.coe - (2 * (⟪p.coe, n⟫ - d)) • n) 2
        simpa [hn2] using p.height_pos⟩
    have hf : Function.Involutive f := fun p => UpperHalfSpace.ext <| by
      show p.coe - (2 * (⟪p.coe, n⟫ - d)) • n -
        (2 * (⟪p.coe - (2 * (⟪p.coe, n⟫ - d)) • n, n⟫ - d)) • n = p.coe
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn1]
      simp only [conj_trivial]
      module
    refine ⟨hf.toPerm, Or.inl ⟨n, d, hn2, hn1, fun p => rfl⟩,
      UpperHalfSpace.ext ?_, fun p hp => UpperHalfSpace.ext ?_⟩
    · show x.coe - (2 * (⟪x.coe, n⟫ - d)) • n = y.coe
      have h : 2 * (⟪x.coe, n⟫ - d) = ‖x.coe - y.coe‖ := by
        have : 2 * (⟪x.coe, n⟫ - d) = ⟪x.coe - y.coe, n⟫ := by
          rw [hd, inner_smul_left, inner_add_left, inner_sub_left]
          simp only [conj_trivial]
          ring
        rw [this, hn, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [h, hn, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_sub_cancel]
    · show p.coe - (2 * (⟪p.coe, n⟫ - d)) • n = p.coe
      rw [hyperbolicDist_eq_iff, h2] at hp
      have h : ‖p.coe - x.coe‖ ^ 2 = ‖p.coe - y.coe‖ ^ 2 :=
        (div_left_inj' (mul_pos p.height_pos hy).ne').1 hp
      have h0 : ⟪p.coe, n⟫ - d = 0 := by
        rw [norm_sub_sq_real, norm_sub_sq_real] at h
        have : ⟪p.coe, x.coe - y.coe⟫ = ⟪(1 / 2 : ℝ) • (x.coe + y.coe), x.coe - y.coe⟫ := by
          rw [inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x.coe y.coe]
          simp only [conj_trivial]
          linarith
        rw [hd, hn, inner_smul_right, inner_smul_right, this, sub_self]
      rw [h0, mul_zero, zero_smul, sub_zero]
  · have h2' : y.coe 2 - x.coe 2 ≠ 0 := sub_ne_zero.2 h2.symm
    set c : EuclideanSpace ℝ (Fin 3) :=
      (y.coe 2 - x.coe 2)⁻¹ • (y.coe 2 • x.coe - x.coe 2 • y.coe) with hc
    set r : ℝ := Real.sqrt (x.coe 2 * y.coe 2) * ‖x.coe - y.coe‖ / |y.coe 2 - x.coe 2| with hr
    have hc2 : c 2 = 0 := by simp [hc, mul_comm]
    have hr0 : 0 < r := div_pos (mul_pos (Real.sqrt_pos.2 (mul_pos hx hy))
      (lt_of_le_of_ne (norm_nonneg _) hne.symm)) (abs_pos.2 h2')
    have hr2 : r ^ 2 = x.coe 2 * y.coe 2 * ‖x.coe - y.coe‖ ^ 2 / (y.coe 2 - x.coe 2) ^ 2 := by
      rw [hr, div_pow, mul_pow, Real.sq_sqrt (mul_pos hx hy).le, sq_abs]
    let f : UpperHalfSpace → UpperHalfSpace := fun p => ⟨inversion c r p.coe, by
      show 0 < inversion c r p.coe 2
      rw [inversion_apply_two hc2]
      exact mul_pos (pow_pos (div_pos hr0 (dist_pos.2 (coe_ne_of_apply_two hc2 p))) 2)
        p.height_pos⟩
    have hf : Function.Involutive f := fun p =>
      UpperHalfSpace.ext (inversion_inversion c hr0.ne' p.coe)
    refine ⟨hf.toPerm, Or.inr ⟨c, r, hc2, hr0, fun p => rfl⟩,
      UpperHalfSpace.ext ?_, fun p hp => UpperHalfSpace.ext ?_⟩
    · show inversion c r x.coe = y.coe
      have e1 : x.coe - c = (x.coe 2 / (y.coe 2 - x.coe 2)) • (y.coe - x.coe) := by
        rw [hc]
        have : x.coe = (y.coe 2 - x.coe 2)⁻¹ • ((y.coe 2 - x.coe 2) • x.coe) := by
          rw [smul_smul, inv_mul_cancel₀ h2', one_smul]
        rw [div_eq_inv_mul, mul_smul]
        nth_rewrite 1 [this]
        module
      have e2 : (r / dist x.coe c) ^ 2 = y.coe 2 / x.coe 2 := by
        rw [dist_eq_norm, e1, norm_smul, div_pow, hr2, mul_pow, Real.norm_eq_abs, sq_abs,
          norm_sub_rev y.coe x.coe]
        field_simp
      rw [inversion, e2, vsub_eq_sub, vadd_eq_add, e1, smul_smul]
      have e3 : y.coe 2 / x.coe 2 * (x.coe 2 / (y.coe 2 - x.coe 2)) =
          1 + x.coe 2 / (y.coe 2 - x.coe 2) := by
        field_simp
        ring
      rw [e3, add_smul, one_smul, ← e1]
      abel
    · show inversion c r p.coe = p.coe
      refine inversion_of_mem_sphere (Metric.mem_sphere.2 ?_)
      rw [hyperbolicDist_eq_iff] at hp
      have h : y.coe 2 * ‖p.coe - x.coe‖ ^ 2 = x.coe 2 * ‖p.coe - y.coe‖ ^ 2 := by
        have := p.height_pos.ne'
        field_simp at hp
        linarith
      refine (sq_eq_sq₀ dist_nonneg hr0.le).1 ?_
      have e : p.coe - c = (y.coe 2 - x.coe 2)⁻¹ •
          (y.coe 2 • (p.coe - x.coe) - x.coe 2 • (p.coe - y.coe)) := by
        have : p.coe = (y.coe 2 - x.coe 2)⁻¹ • ((y.coe 2 - x.coe 2) • p.coe) := by
          rw [smul_smul, inv_mul_cancel₀ h2', one_smul]
        nth_rewrite 1 [this]
        rw [hc]
        module
      have e' : ‖x.coe - y.coe‖ ^ 2 = ‖p.coe - x.coe‖ ^ 2 -
          2 * ⟪p.coe - x.coe, p.coe - y.coe⟫ + ‖p.coe - y.coe‖ ^ 2 := by
        rw [← norm_sub_sq_real, ← norm_neg]
        congr 2
        abel
      rw [dist_eq_norm, e, norm_smul, mul_pow, norm_sub_sq_real, norm_smul, norm_smul,
        inner_smul_left, inner_smul_right, hr2, e', Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, sq_abs, sq_abs, conj_trivial]
      field_simp
      linear_combination (y.coe 2 - x.coe 2) * h

/-- A point is determined by its distances from the four points `(0, 0, 1)`, `(0, 0, 2)`,
`(1, 0, 1)` and `(0, 1, 1)`. -/
theorem eq_of_hyperbolicDist_eq {p q : UpperHalfSpace}
    (h : ∀ a : UpperHalfSpace, a.coe ∈ ({!₂[0, 0, 1], !₂[0, 0, 2], !₂[1, 0, 1], !₂[0, 1, 1]} :
      Set (EuclideanSpace ℝ (Fin 3))) → hyperbolicDist p a = hyperbolicDist q a) : p = q := by
  have hp := p.height_pos
  have hq := q.height_pos
  have key : ∀ a : EuclideanSpace ℝ (Fin 3), 0 < a 2 →
      a ∈ ({!₂[0, 0, 1], !₂[0, 0, 2], !₂[1, 0, 1], !₂[0, 1, 1]} :
        Set (EuclideanSpace ℝ (Fin 3))) →
      q.coe 2 * ((p.coe 0 - a 0) ^ 2 + (p.coe 1 - a 1) ^ 2 + (p.coe 2 - a 2) ^ 2) =
        p.coe 2 * ((q.coe 0 - a 0) ^ 2 + (q.coe 1 - a 1) ^ 2 + (q.coe 2 - a 2) ^ 2) := by
    intro a ha hmem
    have h1 := (hyperbolicDist_eq_iff p ⟨a, ha⟩ q ⟨a, ha⟩).1 (h ⟨a, ha⟩ hmem)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three] at h1
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at h1
    have := ha.ne'
    field_simp at h1
    linarith
  have h0 := key !₂[0, 0, 1] (by simp) (by simp)
  have h1 := key !₂[0, 0, 2] (by simp) (by simp)
  have h2 := key !₂[1, 0, 1] (by simp) (by simp)
  have h3 := key !₂[0, 1, 1] (by simp) (by simp)
  simp at h0 h1 h2 h3
  have e2 : p.coe 2 = q.coe 2 := by linarith
  rw [e2] at h0 h2 h3
  have e0 : p.coe 0 = q.coe 0 := by
    refine mul_left_cancel₀ hq.ne' ?_
    linarith
  have e1 : p.coe 1 = q.coe 1 := by
    refine mul_left_cancel₀ hq.ne' ?_
    linarith
  ext i
  fin_cases i
  exacts [e0, e1, e2]

/-- **Every isometry of hyperbolic 3-space is a product of reflections in planes.** -/
theorem mem_closure_planeReflections {γ : Equiv.Perm UpperHalfSpace}
    (hγ : ∀ p q, hyperbolicDist (γ p) (γ q) = hyperbolicDist p q) :
    γ ∈ Subgroup.closure planeReflections := by
  have key : ∀ l : List UpperHalfSpace, ∃ ρ ∈ Subgroup.closure planeReflections,
      (∀ p q, hyperbolicDist ((ρ * γ) p) ((ρ * γ) q) = hyperbolicDist p q) ∧
        ∀ x ∈ l, (ρ * γ) x = x := by
    intro l
    induction l with
    | nil => exact ⟨1, one_mem _, by simpa using hγ, by simp⟩
    | cons x l ih =>
      obtain ⟨ρ, hρ, hd, hl⟩ := ih
      rcases eq_or_ne ((ρ * γ) x) x with hx | hx
      · exact ⟨ρ, hρ, hd, List.forall_mem_cons.2 ⟨hx, hl⟩⟩
      obtain ⟨σ, hσ, hσx, hfix⟩ := exists_mem_planeReflections hx
      refine ⟨σ * ρ, mul_mem (Subgroup.subset_closure hσ) hρ, fun p q => ?_,
        List.forall_mem_cons.2 ⟨hσx, fun p hp => ?_⟩⟩
      · exact (hyperbolicDist_of_mem_planeReflections hσ _ _).trans (hd p q)
      · have h := hd p x
        rw [hl p hp] at h
        exact (congrArg σ (hl p hp)).trans (hfix p h)
  obtain ⟨ρ, hρ, hd, hl⟩ := key [⟨!₂[0, 0, 1], by simp⟩, ⟨!₂[0, 0, 2], by simp⟩,
    ⟨!₂[1, 0, 1], by simp⟩, ⟨!₂[0, 1, 1], by simp⟩]
  have h1 : ρ * γ = 1 := Equiv.ext fun p => eq_of_hyperbolicDist_eq fun a ha => by
    have hmem : (ρ * γ) a = a := hl a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, UpperHalfSpace.ext_iff]
      simpa using ha)
    have h := hd p a
    rwa [hmem] at h
  rw [eq_inv_of_mul_eq_one_right h1]
  exact inv_mem hρ

end UpperHalfSpace

end
