/-
The almost complex structure of a vector field of length one on the product of the line and a space.
-/
import Canon.InstantonFloer.Cobordism
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.Webs.SliceAlgebra

/-!
# The almost complex structure of a vector field

A vector field `f` of length one on a space with a metric `G` gives an almost complex structure of
the product with the line, which carries `∂/∂t` to `f`.  It is an isometry of the product metric and
induces the orientation, and it acts on 1-forms like the complex structure of pairs of a function
and a 1-form that belongs to `f`.

## Main results

* `SingularInstanton.transpose_mul_fieldStructure`: it is an isometry.
* `SingularInstanton.isPositive_fieldStructure`: it induces the orientation.
* `SingularInstanton.applyMatrix_fieldStructure`: **the complex structure of pairs.**
-/

open scoped Matrix Quaternion
open InstantonWeb.Dolbeault (fieldStructure fieldStructure_mul_self)

noncomputable section

namespace SingularInstanton

/-- The structure acts on 1-forms by the complex structure of pairs of a function and a 1-form. -/
theorem applyMatrix_fieldStructure (g : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (u : Pair) :
    applyMatrix (fun x => -(fieldStructure (g x) (v · x))ᵀ) u = complexStructure g v u := by
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_)
  · simp [applyMatrix, complexStructure, fieldStructure]
  · simp only [applyMatrix, complexStructure, fieldStructure, starTwo, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, neg_neg, Pi.neg_apply,
      cross_apply, Fin.sum_univ_three]
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> module

/-- A vector field divided by its length has length one. -/
theorem dotProduct_unitField {g : Gram} {v : Fin 3 → ℍ[ℝ] → ℝ} {x : ℍ[ℝ]} (hG : (g x).PosDef)
    (hv : ∃ a, v a x ≠ 0) : (unitField g v · x) ⬝ᵥ g x *ᵥ (unitField g v · x) = 1 := by
  have h1 : ∑ b, ∑ c, g x b c * v b x * v c x = (v · x) ⬝ᵥ g x *ᵥ (v · x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : 0 < (v · x) ⬝ᵥ g x *ᵥ (v · x) :=
    hG.dotProduct_mulVec_pos fun h => hv.elim fun a ha => ha (congrFun h a)
  have h3 : (unitField g v · x) = (√((v · x) ⬝ᵥ g x *ᵥ (v · x)))⁻¹ • (v · x) :=
    funext fun a => by simp [unitField, h1, div_eq_inv_mul]
  rw [h3, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']

variable {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ} (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1)
include hG hf

/-- **The structure is an isometry** of the product metric. -/
theorem transpose_mul_fieldStructure :
    (fieldStructure G f)ᵀ * productGram G * fieldStructure G f = productGram G := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  have h1 : (fieldStructure G f)ᵀ * productGram G = -(productGram G * fieldStructure G f) := by
    ext μ ν
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3), Fin.sum_univ_three]
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
      simp only [Matrix.of_apply, Matrix.transpose_apply, Fin.cons_zero, Fin.cons_succ, cross_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply, fieldStructure, productGram,
        Fin.cases_zero, Fin.cases_succ]
    · simp
    · fin_cases j <;> simp [h10, h20, h21] <;> ring
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp [h10, h20, h21] <;> ring
  rw [h1, Matrix.neg_mul, Matrix.mul_assoc, fieldStructure_mul_self hG hf, Matrix.mul_neg,
    Matrix.mul_one, neg_neg]

/-- **The structure induces the orientation.** -/
theorem isPositive_fieldStructure : IsPositive (fieldStructure G f) := by
  intro w
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  let c : Fin 3 → ℝ := fun k => w k.succ
  have h1 (k : Fin 3) : (fieldStructure G f *ᵥ w) k.succ =
      w 0 * f k + (√G.det)⁻¹ * ((G *ᵥ f) ⨯₃ (G *ᵥ c)) k := by
    simp only [fieldStructure, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3),
      Fin.sum_univ_three, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, cross_apply]
    fin_cases k <;> simp [c, h10, h20, h21] <;> ring
  have h2 (k : Fin 3) : (fieldStructure G f *ᵥ Pi.single 0 1) k.succ = f k := by
    simp [fieldStructure]
  have e : (Matrix.of ![Pi.single 0 1, fieldStructure G f *ᵥ Pi.single 0 1, w,
      fieldStructure G f *ᵥ w]).det =
        (√G.det)⁻¹ * ((f ⬝ᵥ G *ᵥ f) * (c ⬝ᵥ G *ᵥ c) - (f ⬝ᵥ G *ᵥ c) * (c ⬝ᵥ G *ᵥ f)) := by
    generalize fieldStructure G f *ᵥ Pi.single 0 1 = x at h2
    generalize fieldStructure G f *ᵥ w = y at h1
    generalize G *ᵥ f = p at h1
    generalize G *ᵥ c = q at h1
    have k0 := h1 0
    have k1 := h1 1
    have k2 := h1 2
    have l0 := h2 0
    have l1 := h2 1
    have l2 := h2 2
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, dotProduct, Fin.succAbove, cross_apply, c] at *
    grind
  have h3 : c ⬝ᵥ G *ᵥ f = f ⬝ᵥ G *ᵥ c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have h4 : 0 ≤ (c - (f ⬝ᵥ G *ᵥ c) • f) ⬝ᵥ G *ᵥ (c - (f ⬝ᵥ G *ᵥ c) • f) :=
    hG.posSemidef.dotProduct_mulVec_nonneg _
  rw [e, hf, h3]
  refine mul_nonneg (by positivity) ?_
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hf, h3, smul_eq_mul] at h4
  linarith

end SingularInstanton
