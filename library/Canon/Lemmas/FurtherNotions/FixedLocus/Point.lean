/-
Integrals over fixed loci as products over the vertices, and the vertices that are points.
-/
import Canon.Lemmas.FurtherNotions.FixedLocus.EvenClasses
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.FurtherNotions.FixedLocus

/-!
# Fixed loci as products, and vertices that are points

The space of the fixed maps of one shape is a product with a factor for each vertex, and so is the
class under the integral.  The factor of a vertex that is a point of the components that are not
contracted is a product of weights.

## Main results

* `FurtherNotions.FixedLocus.integral_eq_prod_integral`: the integral over a fixed locus.
* `FurtherNotions.FixedLocus.branches_bipartite`: the weights of the tangent lines in a bipartite graph.
* `FurtherNotions.FixedLocus.integral_vertexClass_point`: a vertex that is a point.
-/

open Finset FurtherTheory GromovWitten StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherNotions.FixedLocus

open StableNodalCurve (Moduli)

/-- The integral over a fixed locus is a product of integrals over the spaces of its vertices. -/
theorem integral_eq_prod_integral {V E r : ℕ} (g : Fin V → ℕ) (w : Fin V → Fin r → ℂ)
    (ends : Fin E → Bool → Fin V × Fin r) (l : Fin E → Fin r → ℤ) (d : Fin E → ℕ)
    (a : Fin V → List ℕ) (x : Fin V → List ℂ) : integral g w ends l d a x =
      (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
        (∏ i, DeligneMumford.integral (g i)
          (numPoints (g i) (branches w ends d x i).length (a i).length)
          (vertexClass (g i) (w i) (branches w ends d x i) (a i)).1) / ∏ e, (d e : ℂ) :=
  congrArg (fun y => _ * y / _) (productIntegral_prod _ _ _)

/-- The weights of the tangent lines where each cover joins a vertex of one kind to a vertex of
another kind. -/
theorem branches_bipartite {K : Type*} [Field K] {A B E r : ℕ} (w : Fin (A + B) → Fin r → K)
    (f : Fin E → Fin A × Fin B) (t : Fin r) (d : Fin E → ℕ) (x : Fin (A + B) → List K)
    (i : Fin (A + B)) : branches w
      (fun j s => (finSumFinEquiv (bif s then .inr (f j).2 else .inl (f j).1), t)) d x i =
        x i ++ ((List.finRange E).filter fun j => .inl (f j).1 = finSumFinEquiv.symm i ∨
          .inr (f j).2 = finSumFinEquiv.symm i).map fun j => w i t / d j := by
  refine congrArg (x i ++ ·) ?_
  induction List.finRange E with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, ih]
    obtain ⟨u | u, rfl⟩ := finSumFinEquiv.surjective i
    · by_cases h : (f j).1 = u <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, h]
    · by_cases h : (f j).2 = u <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, h]

/-- In genus zero the Hodge bundle is zero. -/
theorem dualHodgeClass_zero {n : ℕ} (hn : 2 < n) (w : ℂ) : dualHodgeClass 0 n w = 1 := by
  rw [dualHodgeClass, (existsUnique_hodgeClasses 0 n).unique
    (existsUnique_hodgeClasses 0 n).choose_spec.1 (isHodgeClasses_hodgeClass 0 n), zero_add,
    sum_range_one, hodgeClass_zero (by omega)]
  simp

/-- The integral of a constant over the point `M̄_{0,3}`. -/
theorem integral_algebraMap {n : ℕ} (hn : n = 3) (c : ℂ) :
    DeligneMumford.integral 0 n (algebraMap ℂ (evenRing (Moduli 0 n)) c).1 = c := by
  subst hn
  rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, map_smul]
  exact (congrArg (c • ·) (integralFacts_of_isDeligneMumford
    DeligneMumford.isDeligneMumford_data).integral_one).trans (mul_one c)

/-- **A vertex that is a point** of components that are not contracted. -/
theorem integral_vertexClass_point {r : ℕ} (w : Fin r → ℂ) {z : List ℂ} (hz : z ≠ []) {a : List ℕ}
    (h : ¬2 < 2 * 0 + z.length + a.length) :
    DeligneMumford.integral 0 (numPoints 0 z.length a.length) (vertexClass 0 w z a).1 =
      (∏ t, w t) ^ (z.length - 1 : ℤ) * (if z.length + a.length = 1 then z.sum
        else if z.length = 1 then 1 else z.sum⁻¹) * ∏ j : Fin a.length, (-z.sum) ^ a[j] := by
  have hN : numPoints 0 z.length a.length = 3 := by
    have := List.length_pos_iff.2 hz
    rw [numPoints, if_pos ⟨rfl, this.ne'⟩]
    omega
  rw [vertexClass, mapClass, prod_eq_one fun t _ => dualHodgeClass_zero (by omega) _, curveClass,
    if_neg h]
  simp only [markClass, if_neg h, ← map_pow, ← map_prod, mul_one, ← map_mul]
  exact integral_algebraMap hN _

end FurtherNotions.FixedLocus
