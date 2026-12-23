/-
Linear forms that vanish on a power of the augmentation ideal.
-/
import Canon.Hopf.Dual
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Maps

/-!
# Linear forms that vanish on a power of the augmentation ideal

The augmentation ideal of a commutative bialgebra `H` is the kernel of its counit.  It is the ideal
of the unit of the affine monoid `G` with the functions `H`.

## Main results

* `Hopf.Dual.mul_apply_eq_zero_of_mem_pow`: if `f` vanishes on the `m`-th power of the augmentation
  ideal and `g` on the `n`-th one, then their convolution vanishes on the power `m + n`.
* `HopfAlgebra.PointDerivation.toForm_eq_zero_of_mem_sq`: a tangent vector at the unit vanishes on
  the square of the augmentation ideal.
-/

open TensorProduct

namespace Hopf.Dual

variable {k H : Type*} [CommRing k] [CommRing H] [Bialgebra k H]

/-- The comultiplication maps a power of the ideal of the unit of `G` to a power of that of `G × G`,
so a convolution of forms that vanish on powers of the ideal of the unit does so too. -/
theorem mul_apply_eq_zero_of_mem_pow {f g : Hopf.Dual k H} {m n : ℕ}
    (hf : ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ m, f a = 0)
    (hg : ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n, g a = 0) :
    ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ (m + n), (f * g) a = 0 := by
  set I := RingHom.ker (Bialgebra.counitAlgHom k H)
  let L : Ideal (H ⊗[k] H) := I.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
  let R : Ideal (H ⊗[k] H) := I.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
  have hε : Function.Surjective (Bialgebra.counitAlgHom k H) := fun c =>
    ⟨algebraMap k H c, by simp⟩
  have h1 : I.map (Bialgebra.comulAlgHom k H) ≤ L ⊔ R := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have ha : Coalgebra.counit (R := k) a = 0 := ha
    rw [Ideal.mem_comap, ← Algebra.TensorProduct.map_ker (Bialgebra.counitAlgHom k H)
      (Bialgebra.counitAlgHom k H) hε hε, RingHom.mem_ker]
    change TensorProduct.map Coalgebra.counit Coalgebra.counit (Coalgebra.comul a) = 0
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul, ha, TensorProduct.tmul_zero]
  let F : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ
    TensorProduct.map (Hopf.Dual.linearEquiv k H f) (Hopf.Dual.linearEquiv k H g)
  have hL : ∀ z ∈ L ^ m, ∀ w, F (w * z) = 0 := by
    intro z hz
    rw [← Ideal.map_pow] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
      | tmul x y =>
        have h : f (x * a) = 0 := hf _ (Ideal.mul_mem_left _ _ ha)
        change F ((x ⊗ₜ y) * (a ⊗ₜ 1)) = 0
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change f (x * a) * g (y * 1) = 0
        rw [h, zero_mul]
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [mul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => intro w; rw [smul_eq_mul, ← mul_assoc, hx]
  have hR : ∀ z ∈ R ^ n, ∀ w, F (w * z) = 0 := by
    intro z hz
    rw [← Ideal.map_pow] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
      | tmul x y =>
        have h : g (y * a) = 0 := hg _ (Ideal.mul_mem_left _ _ ha)
        change F ((x ⊗ₜ y) * (1 ⊗ₜ a)) = 0
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change f (x * 1) * g (y * a) = 0
        rw [h, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [mul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => intro w; rw [smul_eq_mul, ← mul_assoc, hx]
  intro a ha
  have h2 : Coalgebra.comul (R := k) a ∈ L ^ m ⊔ R ^ n := by
    refine Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono h1 _ ?_)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (Bialgebra.comulAlgHom k H) ha
  obtain ⟨z, hz, w, hw, h⟩ := Submodule.mem_sup.1 h2
  change F (Coalgebra.comul a) = 0
  rw [← h, map_add, ← one_mul z, ← one_mul w, hL z hz, hR w hw, add_zero]

end Hopf.Dual

namespace HopfAlgebra.PointDerivation

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A tangent vector at the unit vanishes on the square of the ideal of the unit. -/
theorem toForm_eq_zero_of_mem_sq (ξ : PointDerivation k H) {a : H}
    (ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ 2) : toForm k H ξ a = 0 := by
  rw [pow_two] at ha
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    have hx : Coalgebra.counit (R := k) x = 0 := hx
    have hy : Coalgebra.counit (R := k) y = 0 := hy
    rw [toForm_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]

end HopfAlgebra.PointDerivation
