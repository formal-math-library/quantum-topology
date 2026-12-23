/-
The matrices that the proofs attach to the sides of ideal triangles, and the official ones.
-/
import Canon.Lemmas.Teichmuller.ShearExistence
import Canon.Published2.ShearCocycle

/-!
# The gluing matrices of shear coordinates

The official version attaches a matrix to every pair of sides of the faces, the gluing matrix
`Published2.ShearCocycle.gluingMatrix`.  The proofs attach one to every single side,
`Teichmuller.shearCocycle`, once a side has been chosen on every edge.  Each version determines the
other one: for all triangles, all coordinates, all choices and all sides, and as matrices in
`SL(2, ℝ)`, not only up to the sign, which the hyperbolic plane does not see.

* The value of the proofs at a chosen side is a power of the official side rotation.  The value at
  any other side is the gluing matrix between this side and a side from `0` to `∞`.
* The gluing matrix of two sides, glued or not, is the quotient of the value at the first side, for
  a choice without this side, and the value at the second one, for a choice with it.

The sides of the ideal triangle are numbered from the one between `∞` and `-1` in the proofs and
from the one between `0` and `∞` in the official version, so that the side `k` of the proofs is the
side `k + 1`.

The two versions differ only where there is no shear coordinate: the formula of the proofs can also
be read at real numbers that are not positive, where the proofs never use it, and there its matrix
is not the one of any coordinate (`Published2.Links.ShearCocycle.exists_shearInversion_eq_iff`).

## Main results

* `Published2.Links.ShearCocycle.shearCocycle_mul_inv`: the two versions determine each other.
* `Published2.Links.ShearCocycle.shearCocycle_mul_inv_of_side_eq`: the transition across an edge.
-/

noncomputable section

namespace Published2.Links.ShearCocycle

open Teichmuller Published2.ShearCocycle
open scoped MatrixGroups

/-- The matrix of the inversion of the proofs, for any real number. -/
theorem coe_shearInversion (t : ℝ) :
    (shearInversion t : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -Real.exp (Real.log t / 2); (Real.exp (Real.log t / 2))⁻¹,
        Real.exp (Real.log t / 2) - (Real.exp (Real.log t / 2))⁻¹ * t] := by
  rw [shearInversion, shearAffine, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, dil_apply, trans_apply, neg_neg, Real.exp_neg]
  change !![0, -1; 1, 1] * _ = _
  simp
  ring

/-- The inversion `z ↦ -x / z` of the proofs has the official matrix. -/
theorem shearInversion_eq (x : {x : ℝ // 0 < x}) :
    shearInversion x = UpperHalfPlane.shearMatrix x := by
  have h : Real.exp (Real.log x / 2) = √(x : ℝ) := by
    rw [← Real.log_sqrt x.2.le, Real.exp_log (Real.sqrt_pos.2 x.2)]
  have hx : √(x : ℝ) - (√(x : ℝ))⁻¹ * x = 0 := by
    rw [sub_eq_zero, eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.2 x.2).ne', Real.mul_self_sqrt x.2.le]
  refine Subtype.ext ?_
  rw [coe_shearInversion, h, hx]
  rfl

/-- The formula of the proofs for the inversion gives the matrix of a shear coordinate at the
positive numbers and at no other real number. -/
theorem exists_shearInversion_eq_iff (t : ℝ) :
    (∃ x, shearInversion t = UpperHalfPlane.shearMatrix x) ↔ 0 < t := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ht => ⟨⟨t, ht⟩, shearInversion_eq ⟨t, ht⟩⟩⟩
  have h : Real.exp (Real.log t / 2) - (Real.exp (Real.log t / 2))⁻¹ * t = 0 := by
    have := congrFun (congrFun (congrArg Subtype.val hx) 1) 1
    rwa [coe_shearInversion] at this
  rw [sub_eq_zero, eq_inv_mul_iff_mul_eq₀ (Real.exp_pos _).ne'] at h
  exact h ▸ mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- The inversion across an edge is its own inverse, up to sign. -/
theorem shearMatrix_inv (x : {x : ℝ // 0 < x}) :
    (UpperHalfPlane.shearMatrix x)⁻¹ = -UpperHalfPlane.shearMatrix x := by
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv]
  simp [UpperHalfPlane.shearMatrix, Matrix.adjugate_fin_two]

/-- The rotation that brings the side `k` of the proofs to the line from `0` to `∞` is the official
one, for which this side has the number `k + 1`, with a sign. -/
theorem triRot_eq (k : Fin 3) :
    triRot k = (-1) ^ ((k + 1 : Fin 3) : ℕ) * (sideRotation ^ ((k + 1 : Fin 3) : ℕ))⁻¹ := by
  fin_cases k
  · refine Subtype.ext ?_
    change !![0, -1; 1, 1] = ((-1) ^ 1 * (sideRotation ^ 1)⁻¹ : SL(2, ℝ)).1
    rw [pow_one, pow_one, neg_one_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_inv]
    simp [sideRotation, Matrix.adjugate_fin_two]
  · refine Subtype.ext ?_
    change !![-1, -1; 1, 0] = ((-1) ^ 2 * (sideRotation ^ 2)⁻¹ : SL(2, ℝ)).1
    rw [neg_one_sq, one_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_pow,
      sq]
    simp [sideRotation, Matrix.adjugate_fin_two]
  · simp [triRot]

variable {F E : Type*} (side : F → Fin 3 → E) (x : E → {x : ℝ // 0 < x})

open scoped Classical in
/-- **The two versions determine each other.**  Let `c` be the matrices of the proofs, for the
choices `prim` of a side on every edge, and let `G` be the official gluing matrices, for the
numbering in which the side `k` of the proofs is the side `k + 1`.

The value of `c` at a side is given by the side rotation, if the side is the chosen one of its edge,
and by the gluing matrix between this side and a side with the number `0` otherwise.  The gluing
matrix of any two sides is given by the values of `c` at these sides, for any choice without the
first one and any choice with the second one. -/
theorem shearCocycle_mul_inv :
    let c := shearCocycle side (fun e => x e)
    let G := gluingMatrix (fun f k => side f (k - 1)) x
    (∀ prim f k, c prim f k = (-1) ^ ((k + 1 : Fin 3) : ℕ) *
      if prim (side f k) = (f, k) then sideRotation ^ ((k + 1 : Fin 3) : ℕ)
      else G (f, k + 1) (f, 0)) ∧
    ∀ prim prim' f k f' k', prim (side f k) ≠ (f, k) → prim' (side f' k') = (f', k') →
      G (f, k + 1) (f', k' + 1) = (-1) ^ ((k + 1 : Fin 3) : ℕ) * (-1) ^ ((k' + 1 : Fin 3) : ℕ) *
        (c prim f k * (c prim' f' k')⁻¹) := by
  intro c G
  have hc : ∀ prim f k, c prim f k = (-1) ^ ((k + 1 : Fin 3) : ℕ) *
      if prim (side f k) = (f, k) then sideRotation ^ ((k + 1 : Fin 3) : ℕ)
      else G (f, k + 1) (f, 0) := fun prim f k => by
    have h : (triRot k)⁻¹ =
        (-1) ^ ((k + 1 : Fin 3) : ℕ) * sideRotation ^ ((k + 1 : Fin 3) : ℕ) := by
      rw [triRot_eq, mul_inv_rev, inv_inv, ← inv_pow, inv_neg, inv_one]
      exact (((Commute.one_right _).neg_right).pow_right _).eq
    simp only [c, shearCocycle]
    rw [h, mul_assoc]
    split_ifs with hp
    · rw [mul_one]
    · simp [G, gluingMatrix, shearInversion_eq]
  refine ⟨hc, fun prim prim' f k f' k' h h' => ?_⟩
  rw [hc, hc, if_neg h, if_pos h']
  rcases neg_one_pow_eq_or SL(2, ℝ) ((k + 1 : Fin 3) : ℕ) with e | e <;>
    rcases neg_one_pow_eq_or SL(2, ℝ) ((k' + 1 : Fin 3) : ℕ) with e' | e' <;>
    rw [e, e'] <;> simp [G, gluingMatrix]

/-- **The transition across an edge.**  Let `(f, k)` and `(f', k')` be the two sides of an edge, one
of which is the chosen one.  Then the quotient of their matrices in the proofs is the official
gluing matrix of the two sides, up to sign. -/
theorem shearCocycle_mul_inv_of_side_eq {prim : E → F × Fin 3} {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (h : side f k = side f' k')
    (hp : prim (side f k) = (f, k) ∨ prim (side f k) = (f', k')) :
    let c := shearCocycle side (fun e => x e) prim
    let g := c f k * (c f' k')⁻¹
    let G := gluingMatrix (fun f k => side f (k - 1)) x (f, k + 1) (f', k' + 1)
    g = G ∨ g = -G := by
  intro c g G
  obtain ⟨hc, hG⟩ := shearCocycle_mul_inv side x
  have hs (k : Fin 3) := neg_one_pow_eq_or SL(2, ℝ) ((k + 1 : Fin 3) : ℕ)
  rcases hp with hp | hp
  · have h' : prim (side f' k') ≠ (f', k') := by rwa [← h, hp]
    simp only [g, c, hc]
    rw [if_pos hp, if_neg h']
    rcases hs k with e | e <;> rcases hs k' with e' | e' <;> rw [e, e'] <;>
      simp [G, gluingMatrix, h, shearMatrix_inv, mul_assoc]
  · rw [show G = _ from hG prim prim f k f' k' (hp ▸ hne.symm) (h ▸ hp)]
    rcases hs k with e | e <;> rcases hs k' with e' | e' <;> rw [e, e'] <;> simp [g, c]

end Published2.Links.ShearCocycle
