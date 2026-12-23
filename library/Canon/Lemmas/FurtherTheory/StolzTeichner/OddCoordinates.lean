import Canon.Lemmas.FurtherTheory.StolzTeichner.Coordinates
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Products of odd coordinates

Two different odd coordinates of a superdomain anticommute, and their product is not zero.
-/

open TopologicalSpace

noncomputable section

namespace FurtherTheory

theorem ι_mul_ι_ne_zero {q : ℕ} {i j : Fin q} (h : i ≠ j) :
    ExteriorAlgebra.ι ℂ (Pi.single i 1 : Fin q → ℂ) * ExteriorAlgebra.ι ℂ (Pi.single j 1) ≠ 0 := by
  intro h0
  let d : (Fin q → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ := (Matrix.detRowAlternating (n := Fin 2)).compLinearMap
    (LinearMap.pi ![LinearMap.proj i, LinearMap.proj j])
  have e := ExteriorAlgebra.liftAlternating_apply_ιMulti (R := ℂ)
    (Pi.single 2 d : ∀ n, (Fin q → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) ![Pi.single i 1, Pi.single j 1]
  rw [ExteriorAlgebra.ιMulti_apply] at e
  simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, h0, map_zero, Pi.single_eq_same] at e
  simpa [h] using e.trans (Matrix.det_fin_two _)

theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} (h : v = -v) : v = 0 :=
  (smul_eq_zero.1 ((two_smul ℂ v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left two_ne_zero

namespace CSManifold

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

theorem oddCoord_mul_comm (i j : Fin q) :
    (oddCoord i * oddCoord j : (superDomain p q W).functions ⊤) = -(oddCoord j * oddCoord i) := by
  rw [((superDomain p q W).functions ⊤).odd_comm _ _ (parity_oddCoord i), parity_oddCoord, neg_mul]

theorem oddCoord_mul_ne_zero (w : W) {i j : Fin q} (h : i ≠ j) :
    (oddCoord i * oddCoord j : (superDomain p q W).functions ⊤) ≠ 0 := fun h0 =>
  ι_mul_ι_ne_zero h (congrFun (congrArg Subtype.val h0) ⟨w.1, w, trivial, rfl⟩)

theorem oddCoord_ne_zero (w : W) (i : Fin q) :
    (oddCoord i : (superDomain p q W).functions ⊤) ≠ 0 := fun h0 => by
  have h : (Pi.single i 1 : Fin q → ℂ) = 0 := ExteriorAlgebra.ι_leftInverse.injective
    ((congrFun (congrArg Subtype.val h0) ⟨w.1, w, trivial, rfl⟩).trans (map_zero _).symm)
  simpa using congrFun h i

end CSManifold

end FurtherTheory

end
