/-
The values of the straight simplices of the hyperboloid model.
-/
import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Lemmas.Links3.Hyperbolic.FutureCone

/-!
# The values of straight simplices

The value of `Hyperboloid.straightSimplex v` at a point with the barycentric coordinates `tᵢ` is the
point of the hyperboloid on the ray of `∑ tᵢ vᵢ`. It depends continuously on the vertices, and it is
natural for maps of the indices and for the linear maps that preserve hyperbolic space.
-/

open Hyperboloid

namespace Published3.Hyperbolic

variable {n k : ℕ}

/-- A point of the hyperboloid is determined by its ray. -/
theorem eq_of_smul_eq_smul {x y : sheet n} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : c • (x : Fin (n + 1) → ℝ) = d • (y : Fin (n + 1) → ℝ)) : x = y := by
  have h1 := congrArg (lorentzForm n) h
  rw [QuadraticMap.map_smul, QuadraticMap.map_smul, x.2.1, y.2.1, smul_eq_mul, smul_eq_mul,
    mul_neg_one, mul_neg_one, neg_inj] at h1
  obtain rfl : c = d := (mul_self_inj hc.le hd.le).1 h1
  exact Subtype.ext (smul_right_injective _ hc.ne' h)

/-- An affine combination of points of hyperbolic space is a future vector. -/
theorem sum_smul_mem_futureCone (v : Fin (k + 1) → sheet n) (t : stdSimplex ℝ (Fin (k + 1))) :
    ∑ i, t i • (v i : Fin (n + 1) → ℝ) ∈ futureCone n :=
  convex_futureCone.sum_mem (fun i _ => stdSimplex.zero_le t i) (stdSimplex.sum_eq_one t)
    fun i _ => sheet_subset_futureCone (v i).2

/-- An affine combination of the vertices is a positive multiple of the value of the straight
simplex. -/
theorem exists_sum_eq_smul (v : Fin (k + 1) → sheet n) (t : stdSimplex ℝ (Fin (k + 1))) :
    ∃ c : ℝ, 0 < c ∧ ∑ i, t i • (v i : Fin (n + 1) → ℝ) =
      c • (Hyperboloid.straightSimplex v t : Fin (n + 1) → ℝ) := by
  have h : 0 < √(-lorentzForm n (∑ i, t i • (v i : Fin (n + 1) → ℝ))) :=
    Real.sqrt_pos.2 (neg_pos.2 (sum_smul_mem_futureCone v t).1)
  refine ⟨_, h, ?_⟩
  change _ = _ • (_ • _)
  rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- A point of hyperbolic space on the ray of an affine combination of the vertices is the value of
the straight simplex. -/
theorem straightSimplex_eq_of_sum_eq_smul {v : Fin (k + 1) → sheet n}
    {t : stdSimplex ℝ (Fin (k + 1))} {x : sheet n} {c : ℝ} (hc : 0 < c)
    (h : ∑ i, t i • (v i : Fin (n + 1) → ℝ) = c • (x : Fin (n + 1) → ℝ)) :
    Hyperboloid.straightSimplex v t = x := by
  obtain ⟨d, hd, h1⟩ := exists_sum_eq_smul v t
  exact eq_of_smul_eq_smul hd hc (h1.symm.trans h)

/-- The vertices of a straight simplex. -/
theorem straightSimplex_vertex_eq (v : Fin (k + 1) → sheet n) (i : Fin (k + 1)) :
    Hyperboloid.straightSimplex v (stdSimplex.vertex i) = v i := by
  refine straightSimplex_eq_of_sum_eq_smul one_pos ?_
  rw [one_smul, Finset.sum_eq_single i] <;> simp +contextual

/-- The faces of a straight simplex, and its composites with all affine maps of standard simplices
that carry vertices to vertices, are straight simplices. -/
theorem straightSimplex_map_eq {m : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    Hyperboloid.straightSimplex v (stdSimplex.map f t) =
      Hyperboloid.straightSimplex (v ∘ f) t := by
  obtain ⟨c, hc, h⟩ := exists_sum_eq_smul (v ∘ f) t
  refine straightSimplex_eq_of_sum_eq_smul hc (Eq.trans ?_ h)
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]

/-- The linear maps that preserve hyperbolic space carry straight simplices to straight simplices.
-/
theorem map_straightSimplex_eq (g : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) (φ : sheet n → sheet n)
    (hφ : ∀ x, (φ x : Fin (n + 1) → ℝ) = g x) (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    φ (Hyperboloid.straightSimplex v t) = Hyperboloid.straightSimplex (φ ∘ v) t := by
  obtain ⟨c, hc, h⟩ := exists_sum_eq_smul v t
  refine (straightSimplex_eq_of_sum_eq_smul hc ?_).symm
  rw [hφ, ← map_smul, ← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Function.comp_apply, hφ]

/-- The value of a straight simplex depends continuously on its vertices. -/
theorem continuous_straightSimplex :
    Continuous fun p : (Fin (k + 1) → sheet n) × stdSimplex ℝ (Fin (k + 1)) =>
      Hyperboloid.straightSimplex p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : (Fin (k + 1) → sheet n) × stdSimplex ℝ (Fin (k + 1)) =>
      ∑ i, p.2 i • (p.1 i : Fin (n + 1) → ℝ) := continuous_finsetSum _ fun i _ => by
    have h1 : Continuous fun p : (Fin (k + 1) → sheet n) × stdSimplex ℝ (Fin (k + 1)) => p.2 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : (Fin (k + 1) → sheet n) × stdSimplex ℝ (Fin (k + 1)) =>
        (p.1 i : Fin (n + 1) → ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    exact h1.smul h2
  exact ((continuous_lorentzForm.comp h).neg.sqrt.inv₀ fun p =>
    (Real.sqrt_pos.2 (neg_pos.2 (sum_smul_mem_futureCone p.1 p.2).1)).ne').smul h

end Published3.Hyperbolic
