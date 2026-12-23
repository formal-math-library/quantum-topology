/-
Universal R-matrices and ribbon elements pushed along a map of Hopf algebras.
-/
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrix

/-!
# R-matrices and ribbon elements along a map of Hopf algebras

Let `f : A → B` be a homomorphism of algebras between two Hopf algebras over `k` that commutes
with the coproducts and the antipodes.  The image `(f ⊗ f) R` of a universal R-matrix `R` of
`A` satisfies the two hexagon identities in `B`, and its Drinfeld element is the image of the
one of `R`.  When moreover `(f ⊗ f) R` intertwines the coproduct of `B` with the opposite one,
it is a universal R-matrix of `B`; and when the image `f v` of a ribbon element `v` is central
in `B` and `f` commutes with the counits, `f v` is a ribbon element for it, with balancing
element the image of the balancing element.

## Main results

* `Hopf.drinfeldElement_map`: the Drinfeld element of `(f ⊗ f) R`.
* `Hopf.IsUniversalRMatrix.map`, `Hopf.IsRibbonElement.map`: the image of a universal R-matrix,
  of a ribbon element.
* `Hopf.balancingElement_map`: the balancing element of the images.
-/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k A B : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  (f : A →ₐ[k] B)

/-- The flip of two-tensors commutes with `f ⊗ f`. -/
theorem comm_map (X : A ⊗[k] A) :
    TensorProduct.comm k B B (Algebra.TensorProduct.map f f X) =
      Algebra.TensorProduct.map f f (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- The embedding `R ↦ R₁₂` commutes with `f`. -/
theorem leg12_map (X : A ⊗[k] A) :
    leg12 k (Algebra.TensorProduct.map f f X) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f (leg12 k X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp [leg12]

/-- The embedding `R ↦ R₁₃` commutes with `f`. -/
theorem leg13_map (X : A ⊗[k] A) :
    leg13 k (Algebra.TensorProduct.map f f X) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f (leg13 k X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp [leg13]

/-- The embedding `R ↦ R₂₃` commutes with `f`. -/
theorem leg23_map (X : A ⊗[k] A) :
    leg23 k (Algebra.TensorProduct.map f f X) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f (leg23 k X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp [leg23]

section Comul

variable (hΔ : ∀ a : A, Coalgebra.comul (R := k) (f a) =
  Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) a))

include hΔ in
/-- The coproduct on the first leg commutes with `f`. -/
theorem comul_rTensor_map (X : A ⊗[k] A) :
    (Coalgebra.comul (R := k) (A := B)).rTensor B (Algebra.TensorProduct.map f f X) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f
        ((Coalgebra.comul (R := k) (A := A)).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hΔ,
      Algebra.TensorProduct.map_tmul]

include hΔ in
/-- The coproduct on the second leg commutes with `f`. -/
theorem assoc_symm_comul_lTensor_map (X : A ⊗[k] A) :
    (TensorProduct.assoc k B B B).symm
        ((Coalgebra.comul (R := k) (A := B)).lTensor B (Algebra.TensorProduct.map f f X)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f
        ((TensorProduct.assoc k A A A).symm
          ((Coalgebra.comul (R := k) (A := A)).lTensor A X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hΔ]
    generalize Coalgebra.comul (R := k) b = Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul c d => simp

end Comul

section Antipode

variable (hS : ∀ a : A, antipode k (f a) = f (antipode k a))

include hS in
/-- The Drinfeld element of the image of a two-tensor is the image of its Drinfeld element. -/
theorem drinfeldElement_map (X : A ⊗[k] A) :
    drinfeldElement k (Algebra.TensorProduct.map f f X) = f (drinfeldElement k X) := by
  unfold drinfeldElement
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [hS]

include hS in
/-- The balancing element of the images of a two-tensor and of an invertible element is the
image of their balancing element. -/
theorem balancingElement_map (X : A ⊗[k] A) {v : A} (hv : IsUnit v) :
    balancingElement k (Algebra.TensorProduct.map f f X) (f v) =
      f (balancingElement k X v) := by
  obtain ⟨u, rfl⟩ := hv
  have h : Ring.inverse (f (u : A)) = f ((u⁻¹ : Aˣ) : A) := by
    have h1 : f (u : A) = ((Units.map (f : A →* B) u : Bˣ) : B) := rfl
    rw [h1, Ring.inverse_unit]
    rfl
  rw [balancingElement, balancingElement, drinfeldElement_map f hS, Ring.inverse_unit, h,
    map_mul]

end Antipode

variable {R : A ⊗[k] A} {v : A}

/-- The image `(f ⊗ f) R` of a universal R-matrix under a homomorphism of algebras `f` that
commutes with the coproducts is a universal R-matrix as soon as it intertwines the coproduct
with the opposite coproduct. -/
theorem IsUniversalRMatrix.map (hR : IsUniversalRMatrix k R)
    (hΔ : ∀ a : A, Coalgebra.comul (R := k) (f a) =
      Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) a))
    (hcomm : ∀ x : B, Algebra.TensorProduct.map f f R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k B B (Coalgebra.comul (R := k) x) * Algebra.TensorProduct.map f f R) :
    IsUniversalRMatrix k (Algebra.TensorProduct.map f f R) where
  isUnit := hR.isUnit.map (Algebra.TensorProduct.map f f)
  mul_comul := hcomm
  comul_fst := by
    rw [comul_rTensor_map f hΔ, hR.comul_fst, map_mul, leg13_map, leg23_map]
  comul_snd := by
    rw [assoc_symm_comul_lTensor_map f hΔ, hR.comul_snd, map_mul, leg13_map, leg12_map]

/-- The image `f v` of a ribbon element under a homomorphism of algebras `f` that commutes with
the coproducts, the counits and the antipodes is a ribbon element for `(f ⊗ f) R` as soon as
`(f ⊗ f) R` intertwines the coproduct with the opposite coproduct and `f v` is central. -/
theorem IsRibbonElement.map (hv : IsRibbonElement k R v)
    (hΔ : ∀ a : A, Coalgebra.comul (R := k) (f a) =
      Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) a))
    (hε : ∀ a : A, Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a)
    (hS : ∀ a : A, antipode k (f a) = f (antipode k a))
    (hcomm : ∀ x : B, Algebra.TensorProduct.map f f R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k B B (Coalgebra.comul (R := k) x) * Algebra.TensorProduct.map f f R)
    (hcentral : ∀ x : B, f v * x = x * f v) :
    IsRibbonElement k (Algebra.TensorProduct.map f f R) (f v) where
  toIsUniversalRMatrix := hv.toIsUniversalRMatrix.map f hΔ hcomm
  isUnit_ribbon := hv.isUnit_ribbon.map f
  central := hcentral
  sq := by rw [drinfeldElement_map f hS, hS, ← map_mul, ← map_mul, hv.sq]
  antipode_eq := by rw [hS, hv.antipode_eq]
  counit_eq := by rw [hε, hv.counit_eq]
  comul_mul := by
    rw [hΔ, comm_map, ← map_mul, ← map_mul, hv.comul_mul, Algebra.TensorProduct.map_tmul]

end Hopf
