/-
First properties of the straight simplices of the hyperboloid model.
-/
import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Straight simplices of the hyperboloid model

The straight simplex `Hyperboloid.straightSimplex v` of hyperbolic `n`-space is the central
projection of the affine simplex with the vertices `v` in Minkowski space.

## Main results

* `Hyperboloid.straightSimplex_vertex`, `Hyperboloid.straightSimplex_face`: vertices and faces.
* `Hyperboloid.straightSimplex_isometry`: isometries respect straight simplices.
* `Hyperboloid.mem_range_straightSimplex_iff`: the image is the convex hull of the vertices.
-/

open Matrix

namespace Hyperboloid

variable {n k : ℕ}

/-- The point with barycentric coordinates `t` lies on the ray of the combination `∑ tᵢ vᵢ`. -/
theorem exists_straightSimplex_eq_smul (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    ∃ c : ℝ, 0 < c ∧ (straightSimplex v t).1 = c • ∑ i, t i • (v i).1 := by
  refine ⟨_, (inv_nonneg.2 (Real.sqrt_nonneg _)).lt_of_ne fun h => ?_, rfl⟩
  have h0 := (straightSimplex v t).2.2
  have e : (straightSimplex v t).1 = _ • ∑ i, t i • (v i).1 := rfl
  rw [e, ← h, zero_smul] at h0
  exact lt_irrefl (0 : ℝ) h0

/-- A ray contains at most one point of hyperbolic space. -/
theorem eq_of_eq_smul {x y : sheet n} {c : ℝ} (hc : 0 < c) (h : x.1 = c • y.1) : x = y := by
  have e : lorentzForm n (c • y.1) = c * c * lorentzForm n y.1 := QuadraticMap.map_smul _ _ _
  rw [← h, x.2.1, y.2.1] at e
  have hc1 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 (by linarith [sq c])
  exact Subtype.ext (by rw [h, hc1, one_smul])

/-- The vertices of a straight simplex. -/
theorem straightSimplex_vertex (v : Fin (k + 1) → sheet n) (i : Fin (k + 1)) :
    straightSimplex v (stdSimplex.vertex i) = v i := by
  obtain ⟨c, hc, h⟩ := exists_straightSimplex_eq_smul v (stdSimplex.vertex i)
  refine eq_of_eq_smul hc (h.trans ?_)
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The faces of a straight simplex are the straight simplices with the remaining vertices. -/
theorem straightSimplex_face (v : Fin (k + 2) → sheet n) (i : Fin (k + 2))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    straightSimplex v (stdSimplex.map i.succAbove t) = straightSimplex (v ∘ i.succAbove) t := by
  obtain ⟨c, hc, h⟩ := exists_straightSimplex_eq_smul v (stdSimplex.map i.succAbove t)
  obtain ⟨d, hd, h'⟩ := exists_straightSimplex_eq_smul (v ∘ i.succAbove) t
  refine eq_of_eq_smul (div_pos hc hd) ?_
  have e : ∑ j, stdSimplex.map i.succAbove t j • (v j).1 = ∑ j, t j • (v (i.succAbove j)).1 :=
    SingularSimplex.affine_map (fun j => (v j).1) i.succAbove t
  rw [h', smul_smul, div_mul_cancel₀ _ hd.ne']
  exact h.trans (congrArg (c • ·) e)

/-- An isometry carries a straight simplex to the straight simplex with the images of the vertices,
point by point. -/
theorem straightSimplex_isometry {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : sheet n → sheet n}
    (hf : ∀ x, (f x).1 = g *ᵥ x.1) (v : Fin (k + 1) → sheet n) (t : stdSimplex ℝ (Fin (k + 1))) :
    f (straightSimplex v t) = straightSimplex (f ∘ v) t := by
  obtain ⟨c, hc, e⟩ := exists_straightSimplex_eq_smul v t
  obtain ⟨d, hd, e'⟩ := exists_straightSimplex_eq_smul (f ∘ v) t
  refine eq_of_eq_smul (div_pos hc hd) ?_
  rw [hf, e, e', smul_smul, div_mul_cancel₀ _ hd.ne', mulVec_smul, mulVec_sum]
  simp only [Function.comp_apply, hf, mulVec_smul]

/-- Every combination of the vertices with nonnegative coefficients, not all zero, lies on the ray
of a point of the straight simplex. -/
theorem exists_sum_eq_smul (v : Fin (k + 1) → sheet n) {c : Fin (k + 1) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : 0 < ∑ i, c i) :
    ∃ (t : stdSimplex ℝ (Fin (k + 1))) (b : ℝ), 0 < b ∧
      ∑ i, c i • (v i).1 = b • (straightSimplex v t).1 := by
  let t : stdSimplex ℝ (Fin (k + 1)) := ⟨fun i => (∑ i, c i)⁻¹ * c i,
    fun i => mul_nonneg (inv_nonneg.2 hs.le) (hc i), by
      rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']⟩
  obtain ⟨d, hd, e⟩ := exists_straightSimplex_eq_smul v t
  refine ⟨t, (∑ i, c i) * d⁻¹, mul_pos hs (inv_pos.2 hd), ?_⟩
  rw [e, smul_smul, inv_mul_cancel_right₀ hd.ne', Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_smul]
    exact congrArg (· • (v i).1) (mul_inv_cancel_left₀ hs.ne' (c i)).symm

/-- The image of a straight simplex is the hyperbolic convex hull of its vertices: a point of the
hyperboloid lies in it when it is a combination of the vertices with nonnegative coefficients. -/
theorem mem_range_straightSimplex_iff (v : Fin (k + 1) → sheet n) (x : sheet n) :
    x ∈ Set.range (straightSimplex v) ↔
      ∃ c : Fin (k + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ x.1 = ∑ i, c i • (v i).1 := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨c, hc, e⟩ := exists_straightSimplex_eq_smul v t
    exact ⟨fun i => c * t i, fun i => mul_nonneg hc.le (t.2.1 i), by
      simp only [e, Finset.smul_sum, mul_smul]⟩
  · rintro ⟨c, hc, e⟩
    have hs : 0 < ∑ i, c i := by
      refine (Finset.sum_nonneg fun i _ => hc i).lt_of_ne fun h => ?_
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h.symm
      have h1 := x.2.2
      rw [e, Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_smul]] at h1
      exact lt_irrefl (0 : ℝ) h1
    obtain ⟨t, b, hb, e'⟩ := exists_sum_eq_smul v hc hs
    exact ⟨t, (eq_of_eq_smul hb (e.trans e')).symm⟩

end Hyperboloid
