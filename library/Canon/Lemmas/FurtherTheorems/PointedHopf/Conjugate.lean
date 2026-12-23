import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Conjugating a map of bialgebras by a character

A character `f` of a Hopf algebra `H` is invertible for the convolution.  So a bialgebra map `π`
from `H` to a commutative bialgebra `B` has a conjugate `φ = f⁻¹ * π * f`, which is again a
bialgebra map.

## Main statements

* `FurtherTheorems.PointedHopf.exists_conj_bialgHom`: the conjugate.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace FurtherTheorems.PointedHopf

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The inverse of a character. -/
def charInv (f : H →ₐ[k] k) : H →ₐ[k] k :=
  AlgHom.ofLinearMap (f.toLinearMap ∘ₗ antipode k) (by simp) fun x y => by
    simp [antipode_mul_antidistrib, mul_comm]

/-- A character with values in the scalars of an algebra. -/
def charTo (B : Type*) [CommRing B] [Algebra k B] (f : H →ₐ[k] k) : WithConv (H →ₐ[k] B) :=
  toConv ((Algebra.ofId k B).comp f)

/-- A character is a left inverse of its inverse. -/
theorem charTo_mul_inv (B : Type*) [CommRing B] [Algebra k B] (f : H →ₐ[k] k) :
    charTo B f * charTo B (charInv f) = 1 := by
  refine WithConv.ext (AlgHom.ext fun x => ?_)
  have h := congrArg (algebraMap k B ∘ f) (sum_mul_antipode_eq_algebraMap_counit (ℛ k x))
  simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes] at h
  refine Eq.trans (AlgHom.convMul_apply _ _ x) ?_
  rw [← (ℛ k x).eq, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]
  exact h

/-- A character is a right inverse of its inverse. -/
theorem charTo_inv_mul (B : Type*) [CommRing B] [Algebra k B] (f : H →ₐ[k] k) :
    charTo B (charInv f) * charTo B f = 1 := by
  refine WithConv.ext (AlgHom.ext fun x => ?_)
  have h := congrArg (algebraMap k B ∘ f) (sum_antipode_mul_eq_algebraMap_counit (ℛ k x))
  simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes] at h
  refine Eq.trans (AlgHom.convMul_apply _ _ x) ?_
  rw [← (ℛ k x).eq, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]
  exact h

/-- The coproduct followed by two maps is the convolution of the maps into the two factors. -/
theorem map_comp_comul {B : Type*} [CommRing B] [Algebra k B] (f g : H →ₐ[k] B) :
    (Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom k H) =
      (toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp f) *
        toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp g)).ofConv := by
  refine AlgHom.ext fun x => ?_
  refine Eq.trans ?_ (AlgHom.convMul_apply _ _ x).symm
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (ℛ k x).eq, map_sum, map_sum]
  simp

/-- The conjugate of a map by a character. -/
def conj {B : Type*} [CommRing B] [Algebra k B] (f : H →ₐ[k] k) (π : H →ₐ[k] B) :
    WithConv (H →ₐ[k] B) :=
  charTo B (charInv f) * (toConv π * charTo B f)

/-- The conjugate of a composite. -/
theorem comp_conj {B C : Type*} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (f : H →ₐ[k] k) (π : H →ₐ[k] B) (g : B →ₐ[k] C) :
    g.comp (conj f π).ofConv = (conj f (g.comp π)).ofConv := by
  have hc : ∀ f' : H →ₐ[k] k, toConv (g.comp (charTo B f').ofConv) = charTo C f' := fun f' =>
    WithConv.ext (AlgHom.ext fun x => g.commutes _)
  simp only [conj, AlgHom.comp_convMul_distrib, hc, toConv_ofConv]

/-- **The conjugate of a bialgebra map by a character is a bialgebra map.** -/
theorem exists_conj_bialgHom {B : Type*} [CommRing B] [Bialgebra k B] (π : H →ₐc[k] B)
    (f : H →ₐ[k] k) : ∃ φ : H →ₐc[k] B,
      charTo B f * toConv (φ : H →ₐ[k] B) = toConv (π : H →ₐ[k] B) * charTo B f := by
  let φ := conj f (π : H →ₐ[k] B)
  have hcounit : (Bialgebra.counitAlgHom k B).comp φ.ofConv = Bialgebra.counitAlgHom k H := by
    have hπ : toConv ((Bialgebra.counitAlgHom k B).comp (π : H →ₐ[k] B)) =
        (1 : WithConv (H →ₐ[k] k)) := WithConv.ext (AlgHom.ext fun x => by simp)
    rw [comp_conj, conj, hπ, one_mul, charTo_inv_mul]
    rfl
  have hcomul : (Algebra.TensorProduct.map φ.ofConv φ.ofConv).comp (Bialgebra.comulAlgHom k H) =
      (Bialgebra.comulAlgHom k B).comp φ.ofConv := by
    have hπ : toConv ((Bialgebra.comulAlgHom k B).comp (π : H →ₐ[k] B)) =
        toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp (π : H →ₐ[k] B)) *
          toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp
            (π : H →ₐ[k] B)) := by
      rw [← toConv_ofConv (toConv _ * toConv _), ← map_comp_comul]
      congr 1
      exact AlgHom.ext fun x => by simp
    rw [map_comp_comul, comp_conj, comp_conj, comp_conj, conj, conj, conj, hπ]
    simp only [toConv_ofConv, mul_assoc]
    rw [← mul_assoc (charTo _ f) (charTo _ (charInv f)), charTo_mul_inv, one_mul]
  refine ⟨BialgHom.ofAlgHom φ.ofConv hcounit hcomul, ?_⟩
  change charTo B f * (charTo B (charInv f) * (toConv _ * charTo B f)) = _
  rw [← mul_assoc, charTo_mul_inv, one_mul]

end FurtherTheorems.PointedHopf

end
