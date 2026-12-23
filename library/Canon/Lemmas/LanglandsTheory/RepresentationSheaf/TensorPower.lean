import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.PowerGroup
import Mathlib.RingTheory.PiTensorProduct

/-!
# The powers of an affine group and the tensor powers of its functions

The power `Gⁿ` of an affine group `G = Spec H` is represented by the `n`-th tensor power of `H`.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsTheory.PowerGroup
open scoped TensorProduct

namespace SatakeTheory

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **The power `Gⁿ` is represented by the tensor power of `H`**, naturally: the tuple `g` goes to
`x₁ ⊗ ⋯ ⊗ xₙ ↦ g₁(x₁) ⋯ gₙ(xₙ)`. -/
theorem exists_tensorPower_equiv (n : ℕ) :
    ∃ e : ∀ R : CommAlgCat.{u} k, (powerGroup k H n).obj R ≃ ((⨂[k] _ : Fin n, H) →ₐ[k] R),
      (∀ (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R) (x : Fin n → H),
        e R g (PiTensorProduct.tprod k x) = ∏ i, (g i).1.ofConv (x i)) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) x,
        e S ((powerGroup k H n).map f x) = f.hom.comp (e R x) := by
  let lift (R : CommAlgCat.{u} k) (φ : Fin n → (H →ₐ[k] R)) : (⨂[k] _ : Fin n, H) →ₐ[k] R :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra k (Fin n) R).compLinearMap fun i => (φ i).toLinearMap)
      (by simp) (fun x y => by simp [Finset.prod_mul_distrib])
  have hlift (R : CommAlgCat.{u} k) (φ : Fin n → (H →ₐ[k] R)) (x : Fin n → H) :
      lift R φ (PiTensorProduct.tprod k x) = ∏ i, φ i (x i) :=
    (PiTensorProduct.lift.tprod x).trans (by simp)
  let single (i : Fin n) : H →ₐ[k] ⨂[k] _ : Fin n, H :=
    PiTensorProduct.singleAlgHom (A := fun _ : Fin n => H) i
  have hsingle (R : CommAlgCat.{u} k) (φ : Fin n → (H →ₐ[k] R)) (i : Fin n) :
      (lift R φ).comp (single i) = φ i := AlgHom.ext fun a => by
    refine (hlift R φ (Pi.mulSingle i a)).trans ?_
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one]) (by simp),
      Pi.mulSingle_eq_same]
  refine ⟨fun R =>
    { toFun := fun g : Fin n → HopfAlgebra.Points k H R => lift R fun i => pointsEquiv k H R (g i)
      invFun := fun φ => show Fin n → HopfAlgebra.Points k H R from
        fun i => (pointsEquiv k H R).symm (φ.comp (single i))
      left_inv := fun g => funext fun i => (pointsEquiv k H R).injective ?_
      right_inv := fun φ => PiTensorProduct.algHom_ext fun i => ?_ }, fun R g x => hlift R _ x,
    fun R S f g => PiTensorProduct.algHom_ext fun i => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact hsingle R _ i
  · exact (hsingle R _ i).trans (Equiv.apply_symm_apply _ _)
  · change Fin n → HopfAlgebra.Points k H R at g
    exact (hsingle S _ i).trans
      (congrArg f.hom.comp (hsingle R (fun i => pointsEquiv k H R (g i)) i)).symm

end SatakeTheory
