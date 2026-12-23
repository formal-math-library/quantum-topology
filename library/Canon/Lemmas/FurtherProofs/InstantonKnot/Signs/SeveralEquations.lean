/-
Signs of operators with further equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Operators with further equations

Let an operator be onto with a kernel of dimension `k`.  With `k` further equations it becomes
invertible if they are independent on the kernel.  The sign of this operator changes with the
orientation which the equations give to the kernel.

## Main definition

* `FurtherProofs.InstantonKnot.frameSign φ`: the orientation of `φ` in the chosen basis.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.sign_eq_sign_det_mul`: two systems of equations.
* `FurtherProofs.InstantonKnot.Orientation.signOf_eq_mul_sign_det`: the sign of a problem with
  conditions.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z} {k : ℕ}
  {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} {x : Fin k → E}

/-- **The signs of two systems of equations** on the same operator, the first of which is positive
on the solutions `x`. -/
theorem Orientation.sign_eq_sign_det_mul {p q : ℕ} {S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hp : p = 0) (hq : k = q) (hS : corner S = D z) (hSi : S.IsInvertible) (hS' : corner S' = D z)
    (hSi' : S'.IsInvertible) (hx : ∀ j, D z (x j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) :
    o.sign z S' = SignType.sign (Matrix.of fun i j => (S' (x j, 0)).2 (Fin.cast hq i)).det *
      o.sign z S := by
  subst hp hq
  have hc {R : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hR : corner R = D z)
      (x : E × (Fin 0 → ℝ)) : (R x).1 = D z x.1 := by
    rw [← hR, show x = (x.1, 0) from Prod.ext rfl (Subsingleton.elim _ _)]
    rfl
  have h1 (x : E × (Fin 0 → ℝ)) : (S' x).1 = (S x).1 := (hc hS' x).trans (hc hS x).symm
  have h2 : S' - S ∈ approximable _ _ := by
    convert comp_mem_approximable (.inr ℝ F (Fin k → ℝ)) (mem_approximable_of_finiteDimensional
      (.snd ℝ F (Fin k → ℝ) ∘L (S' - S)) (.inr inferInstance)) using 1
    exact ContinuousLinearMap.ext fun x => Prod.ext (sub_eq_zero.2 (h1 x)) rfl
  let C : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := .snd ℝ F _ ∘L S' ∘L S.inverse ∘L .inr ℝ F _
  have hC (x : E × (Fin 0 → ℝ)) (y : Fin k → ℝ) (hx : S x = (0, y)) : (S' x).2 = C y := by
    have h3 : S.inverse (0, y) = x := hx ▸ hSi.inverse_apply_self x
    exact congrArg (fun x => (S' x).2) h3.symm
  rw [o.sign_eq_mul_relSign hS hS' hSi hSi', mul_comm]
  refine congrArg (· * _) ((sign_eq_relSign hSi hSi' h2).trans
    ((WeakSpaces.relSign_eq_sign_det hSi hSi' h1 hC).trans ?_))
  have h3 : (Matrix.of fun i j => (S' (x j, 0)).2 (Fin.cast rfl i)) =
      LinearMap.toMatrix' (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) *
        Matrix.of fun i j => (S (x j, 0)).2 i := by
    ext i j
    exact (congrFun (hC (x j, 0) _ (Prod.ext ((hc hS _).trans (hx j)) rfl)) i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) _) i).symm
  rw [h3, Matrix.det_mul, LinearMap.det_toMatrix', sign_mul, sign_pos h0, mul_one]

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  (φ : Basis (Fin k) ℝ Φ)

/-- The orientation of the basis `φ` in the chosen basis. -/
def frameSign : ℤ := SignType.sign (((finBasis ℝ Φ).reindex
  (finCongr (finrank_eq_card_basis φ |>.trans (Fintype.card_fin k)))).det φ)

theorem frameSign_mul_self : frameSign φ * frameSign φ = 1 := by
  have h := (((finBasis ℝ Φ).reindex (finCongr (finrank_eq_card_basis φ |>.trans
    (Fintype.card_fin k)))).isUnit_det φ).ne_zero
  rcases h.lt_or_gt with h | h <;> simp [frameSign, h]

/-- **The sign of a problem with conditions** and no parameters. -/
theorem Orientation.signOf_eq_mul_sign_det {L : Unit × E →L[ℝ] F × Φ}
    (hL : .fst ℝ F Φ ∘L L ∘L .inr ℝ Unit E = D z) (hLi : L.IsInvertible) (hS : corner S = D z)
    (hSi : S.IsInvertible) (hx : ∀ j, D z (x j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) :
    o.signOf z L = frameSign φ * SignType.sign (φ.det fun j => (L ((), x j)).2) * o.sign z S := by
  have hk := finrank_eq_card_basis φ |>.trans (Fintype.card_fin k)
  rw [signOf, o.sign_eq_sign_det_mul finrank_zero_of_subsingleton hk.symm hS hSi
    ((corner_bordered L).trans hL) (isInvertible_bordered hLi) hx h0, frameSign, ← SignType.coe_mul,
    ← sign_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix]
  congr 4

end FurtherProofs.InstantonKnot
