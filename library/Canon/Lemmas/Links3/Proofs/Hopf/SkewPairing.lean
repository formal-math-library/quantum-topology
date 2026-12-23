import Canon.Lemmas.Hopf.FRT.Pairing
import Canon.Published3.Hopf.SkewPairing
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Skew pairings of a bialgebra with itself

A bilinear form on a bialgebra that turns products into convolution products is a skew pairing of
the bialgebra with itself, and the matrix representation that it makes of a comultiplicative matrix
is the representation on the comodule with these coefficients.

## Main results

* `Published3.Links.SkewPairing.isPairing_iff`: the two notions of a pairing are the same.
* `Published3.Links.SkewPairing.toMatrix_comoduleRep`: the representation on a comodule, in a basis.
* `Published3.Links.SkewPairing.exists_toMatrix_comoduleRep`: every comultiplicative matrix comes
  from a comodule, and its representation is the one on that comodule.
-/

open TensorProduct Coalgebra

namespace Published3.Links.SkewPairing

variable {k A : Type*} [CommRing k] [Ring A] [Bialgebra k A] {r : A →ₗ[k] A →ₗ[k] k}

/-- **A pairing of a bialgebra with itself is a skew pairing.**  The two notions have the same four
laws. -/
theorem isPairing_iff : Bialgebra.IsPairing r ↔ IsSkewPairing r :=
  ⟨fun h => ⟨h.mul_left, fun a b b' => h.mul_right a b' b, h.one_left, h.one_right⟩,
    fun h => ⟨h.one_left, h.one_right, h.mul_left, fun a b b' => h.mul_right a b' b⟩⟩

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ A}

/-- In a basis of a comodule the representation given by a pairing is the matrix representation of
the matrix of coefficients. -/
theorem toMatrix_comoduleRep (hr : Bialgebra.IsPairing r) (hX : Bialgebra.IsComatrix (k := k) X)
    {M : Type*} [AddCommGroup M] [Module k M] (e : Module.Basis κ k M) (P : RightComodule k A M)
    (hP : ∀ j, P.coact (e j) = ∑ i, e i ⊗ₜ[k] X i j) (x : A) :
    LinearMap.toMatrix e e ((isPairing_iff.1 hr).comoduleRep P x) = hr.rep hX x := by
  ext i j
  have h : (isPairing_iff.1 hr).comoduleRep P x (e j) = ∑ i, r x (X i j) • e i := by
    change TensorProduct.rid k M ((r x).lTensor M (P.coact (e j))) = _
    simp [hP]
  rw [LinearMap.toMatrix_apply, h]
  simp [Finsupp.single_apply]

/-- A comultiplicative matrix `X` is the matrix of coefficients of a comodule, with the coaction
`e j ↦ ∑ i, e i ⊗ X i j` on the coordinate vectors. -/
theorem exists_rightComodule (hX : Bialgebra.IsComatrix (k := k) X) :
    ∃ P : RightComodule k A (κ → k),
      ∀ j, P.coact (Pi.single j 1) = ∑ i, (Pi.single i 1 : κ → k) ⊗ₜ[k] X i j := by
  let c : (κ → k) →ₗ[k] (κ → k) ⊗[k] A :=
    (Pi.basisFun k κ).constr k fun j => ∑ i, (Pi.single i 1 : κ → k) ⊗ₜ[k] X i j
  have hc : ∀ j, c (Pi.single j 1) = ∑ i, (Pi.single i 1 : κ → k) ⊗ₜ[k] X i j := fun j => by
    rw [← Pi.basisFun_apply]
    exact (Pi.basisFun k κ).constr_basis k _ j
  refine ⟨⟨c, ?_, ?_⟩, hc⟩
  · refine (Pi.basisFun k κ).ext fun j => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, hc, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, hX.comul_apply, sum_tmul, tmul_sum, LinearEquiv.coe_coe, assoc_tmul]
    exact Finset.sum_comm
  · refine (Pi.basisFun k κ).ext fun j => ?_
    simp [hc, hX.counit_apply]

/-- **The representation given by a pairing and a comultiplicative matrix is the representation on a
comodule.**  The comodule is the one whose matrix of coefficients is `X`. -/
theorem exists_toMatrix_comoduleRep (hr : Bialgebra.IsPairing r)
    (hX : Bialgebra.IsComatrix (k := k) X) :
    ∃ P : RightComodule k A (κ → k),
      (∀ j, P.coact (Pi.single j 1) = ∑ i, (Pi.single i 1 : κ → k) ⊗ₜ[k] X i j) ∧
        ∀ x, LinearMap.toMatrix' ((isPairing_iff.1 hr).comoduleRep P x) = hr.rep hX x := by
  obtain ⟨P, hP⟩ := exists_rightComodule hX
  exact ⟨P, hP, fun x => by
    simpa using toMatrix_comoduleRep hr hX (Pi.basisFun k κ) P (by simpa using hP) x⟩

end Published3.Links.SkewPairing
