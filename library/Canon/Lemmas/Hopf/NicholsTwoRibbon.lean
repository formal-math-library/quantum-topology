/-
Nichols' Hopf algebra `E(2)` as a unimodular ribbon Hopf algebra.
-/
import Canon.Hopf.Integral
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.NicholsTwo

/-!
# Nichols' Hopf algebra `E(2)` is a unimodular ribbon Hopf algebra

Over a commutative ring `k` in which `2` is invertible, Nichols' Hopf algebra `E(2)` with the
universal R-matrix `R_s` is a ribbon Hopf algebra with ribbon element `1 - s xy` and balancing
element `c`; it is unimodular, and the coordinate along `xy` is a left integral on it.  These
are the data of the Hennings algorithm, and `E(2)` stores its elements by coordinates, so that
the algorithm can be run on it.

## Main results

* `Hopf.NicholsTwo.isRibbonElement_rMatrix`, `Hopf.NicholsTwo.balancingElement_rMatrix`.
* `Hopf.NicholsTwo.isUnimodular`, `Hopf.NicholsTwo.isLeftIntegralOn_coeffXYLin`.
* `Hopf.NicholsTwo.exists_isRibbonElement_sum`: the ribbon structure in terms of the eight legs
  of `R_s`.
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace NicholsTwo

variable {k : Type*} [CommRing k]

/-- `E(2)` with the R-matrix `R_s` is a ribbon Hopf algebra with ribbon element `1 - s xy`. -/
theorem isRibbonElement_rMatrix {h : k} (hh : 2 * h = 1) (s : k) :
    IsRibbonElement k (rMatrix h s) ((1 : NicholsTwo k) - s • xy) where
  isUnit := isUnit_rMatrix hh s
  mul_comul := rMatrix_mul_comul h s
  comul_fst := rTensor_comul_rMatrix hh s
  comul_snd := lTensor_comul_rMatrix hh s
  isUnit_ribbon :=
    ⟨⟨1 - s • xy, 1 + s • xy,
      by rw [one_sub_smul_xy_mul, one_add_smul_xy_mul_one_sub],
      one_add_smul_xy_mul_one_sub s⟩, rfl⟩
  central := one_sub_smul_xy_mul s
  sq := by
    rw [drinfeldElement, mul'_comm_lTensor_antipode_rMatrix hh, antipode_c_sub_smul_cxy,
      c_sub_smul_cxy_mul_self]
  antipode_eq := by simp
  counit_eq := by simp
  comul_mul := by
    rw [comm_mul_rMatrix hh]
    exact comul_one_sub_smul_xy_mul s

/-- The balancing element `u v⁻¹` of the ribbon Hopf algebra `(E(2), R_s, 1 - s xy)` is the
group-like element `c`. -/
theorem balancingElement_rMatrix {h : k} (hh : 2 * h = 1) (s : k) :
    balancingElement k (rMatrix h s) ((1 : NicholsTwo k) - s • xy) = c := by
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • xy) = 1 + s • xy :=
    Ring.inverse_unit (⟨1 - s • xy, 1 + s • xy,
      by rw [one_sub_smul_xy_mul, one_add_smul_xy_mul_one_sub],
      one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  rw [balancingElement, drinfeldElement, mul'_comm_lTensor_antipode_rMatrix hh, hinv]
  ext <;> simp

/-- `E(2)` is unimodular: its left and its right integrals are the multiples of
`xy + cxy`. -/
theorem isUnimodular : IsUnimodular k (NicholsTwo k) := by
  intro Λ
  constructor
  · intro hΛ a
    rw [eq_smul_integral_of_forall_mul hΛ, smul_mul_assoc, integral_mul, smul_comm]
  · intro hΛ a
    have h1 := congrArg coeffX (hΛ x)
    have h2 := congrArg coeffCX (hΛ x)
    have h3 := congrArg coeffXY (hΛ x)
    have h4 := congrArg coeffCXY (hΛ x)
    have h5 := congrArg coeffXY (hΛ y)
    have h6 := congrArg coeffCXY (hΛ y)
    have h7 := congrArg coeffXY (hΛ c)
    simp at h1 h2 h3 h4 h5 h6 h7
    have hΛ' : Λ = Λ.coeffXY • (xy + cxy) := by
      ext <;> simp [h1, h2, h3, h4, h5, h6, h7]
    rw [hΛ', mul_smul_comm, mul_integral, smul_comm]

/-- The coordinate along `xy` is a left integral on `E(2)`. -/
theorem isLeftIntegralOn_coeffXYLin :
    IsLeftIntegralOn k (coeffXYLin : NicholsTwo k →ₗ[k] k) :=
  rid_lTensor_coeffXYLin_comul

/-- The ribbon structure of `E(2)` in terms of the eight legs of `R_s`: the sum of the legs has
a ribbon element whose balancing element is `c`. -/
theorem exists_isRibbonElement_sum {h : k} (hh : 2 * h = 1) (s : k) :
    ∃ v : NicholsTwo k,
      IsRibbonElement k (∑ j, (h • rLegFst s j) ⊗ₜ[k] rLegSnd j) v ∧
        ((cUnit : (NicholsTwo k)ˣ) : NicholsTwo k) =
          balancingElement k (∑ j, (h • rLegFst s j) ⊗ₜ[k] rLegSnd j) v := by
  rw [← rMatrix_eq_sum]
  exact ⟨_, isRibbonElement_rMatrix hh s, (balancingElement_rMatrix hh s).symm⟩

end NicholsTwo

end Hopf
