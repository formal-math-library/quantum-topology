/-
Identities in a ribbon Hopf algebra with a decomposed R-matrix: the elements of the two curls.
-/
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.SweedlerRMatrix

/-!
# The elements of the curls in a ribbon Hopf algebra

Let `R = ∑ j, s j ⊗ t j` be a universal R-matrix of a Hopf algebra `H`, with Drinfeld element
`u = ∑ S(t) s`.  This file collects the identities that evaluate the two curls in the graphical
calculus of Kauffman and Radford: `∑ s S(t) = S(u)`, `(∑ t S²(s)) u = 1`, and, for a ribbon
element `v` with balancing element `G = u v⁻¹`, the identities `G S(u) = v` and
`u⁻¹ G = v⁻¹`.

For closed computations with these identities the file also records two units of Sweedler's
four-dimensional Hopf algebra, the group-like generator `g` (its own inverse; the square of the
antipode is the conjugation by `g`) and the unipotent unit `1 + x`, and lists the eight pure
tensors whose sum is the two-tensor `Hopf.Sweedler.rTensor a` (twice the triangular R-matrix
`R_a`), as two families of legs.
-/

namespace Hopf

open HopfAlgebra TensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]


variable {ι : Type*} [Fintype ι] {s t : ι → H} {R : H ⊗[k] H} {v : H}

/-- `∑ S(t) s = u` for `R = ∑ s ⊗ t` with Drinfeld element `u`. -/
theorem sum_antipode_mul_eq (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    ∑ j, antipode k (t j) * s j = drinfeldElement k R := by
  rw [drinfeldElement_eq, hR, map_sum]
  simp

/-- `∑ s S(t) = S(u)` for a universal R-matrix `R = ∑ s ⊗ t` with Drinfeld element `u`. -/
theorem sum_mul_antipode_eq (hu : IsUniversalRMatrix k R) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    ∑ j, s j * antipode k (t j) = antipode k (drinfeldElement k R) := by
  have h1 := congrArg (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H) hu.map_antipode
  rw [hR] at h1
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply] at h1
  rw [← h1, ← sum_antipode_mul_eq hR, map_sum]
  simp [antipode_mul_antidistrib]

/-- `∑ t S²(s) = u⁻¹` for a universal R-matrix `R = ∑ s ⊗ t` with Drinfeld element `u`: the sum
is a left inverse of `u`. -/
theorem sum_mul_antipode_antipode_mul_drinfeld (hu : IsUniversalRMatrix k R)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    (∑ j, t j * antipode k (antipode k (s j))) * drinfeldElement k R = 1 := by
  have h1 := hu.drinfeldInvMap_mul_drinfeldMap
  rw [← drinfeldElement_eq] at h1
  rw [← h1, hR, map_sum]
  simp

/-- The antipode fixes the inverse of a ribbon element. -/
theorem antipode_inverse_ribbon (hv : IsRibbonElement k R v) :
    antipode k (Ring.inverse v) = Ring.inverse v := by
  have h1 : antipode k (Ring.inverse v) * v = 1 := by
    nth_rewrite 2 [← hv.antipode_eq]
    rw [← antipode_mul_antidistrib, Ring.mul_inverse_cancel v hv.isUnit_ribbon, antipode_one]
  calc antipode k (Ring.inverse v)
      = antipode k (Ring.inverse v) * (v * Ring.inverse v) := by
        rw [Ring.mul_inverse_cancel v hv.isUnit_ribbon, mul_one]
    _ = Ring.inverse v := by rw [← mul_assoc, h1, one_mul]

/-- `G S(u) = v` in a ribbon Hopf algebra with balancing element `G = u v⁻¹`. -/
theorem balancing_mul_antipode_drinfeld (hv : IsRibbonElement k R v) :
    balancingElement k R v * antipode k (drinfeldElement k R) = v := by
  have hp := hv.isPivotalElem_balancingElement
  have hc := ringInverse_central hv.isUnit_ribbon hv.central
  have h1 := hp.mul_antipode_cancel
  have h2 : antipode k (balancingElement k R v) =
      Ring.inverse v * antipode k (drinfeldElement k R) := by
    rw [balancingElement, antipode_mul_antidistrib, antipode_inverse_ribbon hv]
  rw [h2, ← mul_assoc, ← hc, mul_assoc] at h1
  calc balancingElement k R v * antipode k (drinfeldElement k R)
      = v * (Ring.inverse v *
          (balancingElement k R v * antipode k (drinfeldElement k R))) := by
        rw [← mul_assoc v, Ring.mul_inverse_cancel v hv.isUnit_ribbon, one_mul]
    _ = v := by rw [h1, mul_one]

/-- `u⁻¹ G = v⁻¹` in a ribbon Hopf algebra: a left inverse of `u` times `G = u v⁻¹` is `v⁻¹`. -/
theorem inverse_drinfeld_mul_balancing {w : H} (hw : w * drinfeldElement k R = 1) :
    w * balancingElement k R v = Ring.inverse v := by
  rw [balancingElement, ← mul_assoc, hw, one_mul]

/-- A sum over the functions on a one-point type is a sum over their values. -/
theorem sum_fun_fin_one {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (φ : (Fin 1 → ι) → M) : ∑ f, φ f = ∑ j, φ fun _ => j := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
  congr 1
  funext i
  rw [Subsingleton.elim i default]
  rfl

end Hopf

namespace Hopf

open TensorProduct

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- The group-like generator `g` of Sweedler's Hopf algebra, as a unit: `g * g = 1`. -/
def gUnit : (Sweedler R)ˣ := ⟨g, g, g_mul_g, g_mul_g⟩

/-- The unit `Hopf.Sweedler.gUnit` is the generator `g`. -/
@[simp] theorem coe_gUnit : ((gUnit : (Sweedler R)ˣ) : Sweedler R) = g := rfl

/-- The inverse of the unit `Hopf.Sweedler.gUnit` is `g` itself. -/
@[simp] theorem coe_gUnit_inv : ((gUnit⁻¹ : (Sweedler R)ˣ) : Sweedler R) = g := rfl

/-- The unipotent unit `1 + x` of Sweedler's Hopf algebra, with inverse `1 - x`.  It has infinite
order when the ground ring has characteristic zero, and it does not commute with `g`. -/
def xUnit : (Sweedler R)ˣ :=
  ⟨1 + x, 1 - x, by ext <;> simp, by ext <;> simp⟩

/-- The unit `Hopf.Sweedler.xUnit` is `1 + x`. -/
@[simp] theorem coe_xUnit : ((xUnit : (Sweedler R)ˣ) : Sweedler R) = 1 + x := rfl

/-- The inverse of the unit `Hopf.Sweedler.xUnit` is `1 - x`. -/
@[simp] theorem coe_xUnit_inv : ((xUnit⁻¹ : (Sweedler R)ˣ) : Sweedler R) = 1 - x := rfl

/-- The first legs of the eight pure tensors of `Hopf.Sweedler.rTensor a`. -/
def rLegFst (a : R) : Fin 8 → Sweedler R := ![1, 1, g, -g, a • x, a • x, -(a • gx), a • gx]

/-- The second legs of the eight pure tensors of `Hopf.Sweedler.rTensor a`. -/
def rLegSnd : Fin 8 → Sweedler R := ![1, g, 1, g, x, gx, x, gx]

/-- The tensor `Hopf.Sweedler.rTensor a` is the sum of its eight pure tensors. -/
theorem rTensor_eq_sum (a : R) : rTensor a = ∑ j, rLegFst a j ⊗ₜ[R] rLegSnd j := by
  simp only [rTensor, rLegFst, rLegSnd, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [TensorProduct.neg_tmul, TensorProduct.smul_tmul', smul_add, smul_sub]
  abel

/-- The tensor `Hopf.Sweedler.rMatrix h a` is the sum of eight pure tensors. -/
theorem rMatrix_eq_sum (h a : R) : rMatrix h a = ∑ j, (h • rLegFst a j) ⊗ₜ[R] rLegSnd j := by
  rw [rMatrix, rTensor_eq_sum, Finset.smul_sum]
  simp [TensorProduct.smul_tmul']

end Sweedler

end Hopf
