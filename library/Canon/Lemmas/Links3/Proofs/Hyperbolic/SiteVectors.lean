/-
Points at infinity of hyperbolic space on the rays of Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Published3.Hyperbolic.LightCone

/-!
# Rays of null Hermitian matrices

The proofs about systems of sites write the vectors of Minkowski space as Hermitian matrices.  Under
the official identification `Published3.HyperboloidModel.hermitian` the point at infinity of a null
matrix is the official one of its vector.

## Main results

* `Published3.Links.SiteVectors.idealPoint_eq_nullPoint`: the points at infinity.
-/

open Hyperbolic.SiteCells Hyperboloid Matrix Published3.HyperboloidModel

noncomputable section

namespace Published3.Links.SiteVectors

variable {v : Fin 4 → ℝ} {x : Space}

/-- The entries of the matrix of a vector. -/
theorem entries (h : (hermitian v : Matrix (Fin 2) (Fin 2) ℂ) = toMatrix x) :
    v 0 + v 3 = x.1 ∧ v 0 - v 3 = x.2.1 ∧ v 1 = x.2.2.re ∧ v 2 = x.2.2.im := by
  have h0 : (v 0 + v 3 : ℂ) = x.1 := congrFun (congrFun h 0) 0
  have h1 : (v 0 - v 3 : ℂ) = x.2.1 := congrFun (congrFun h 1) 1
  have h2 : (v 1 + v 2 * Complex.I : ℂ) = x.2.2 := congrFun (congrFun h 0) 1
  refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, ?_, ?_⟩ <;> rw [← h2] <;> simp

/-- **The point at infinity on a ray.**  The point at infinity of a null matrix is the official
ideal point of its vector. -/
theorem idealPoint_eq_nullPoint (h : (hermitian v : Matrix (Fin 2) (Fin 2) ℂ) = toMatrix x)
    (hv : v ∈ lightCone 3) : idealPoint ⟨v, hv⟩ = nullPoint x := by
  obtain ⟨h0, h1, h2, h3⟩ := entries h
  rw [idealPoint, nullPoint]
  by_cases hx : x.2.1 = 0
  · rw [if_pos hx, if_pos (by linarith)]
  · rw [if_neg hx, if_neg fun e => hx (by linarith)]
    refine congrArg OnePoint.some (Complex.ext ?_ ?_)
    · rw [Complex.div_ofReal_re, ← h1, ← h2]
    · rw [Complex.div_ofReal_im, ← h1, ← h3]

end Published3.Links.SiteVectors
