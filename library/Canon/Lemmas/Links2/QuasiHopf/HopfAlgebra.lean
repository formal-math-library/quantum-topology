/-
The antipode of a Hopf algebra, as an antipode of a quasi-bialgebra.
-/
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Hopf algebras as quasi-bialgebras with an antipode

A Hopf algebra is a quasi-bialgebra with associator `1`, and its antipode `S` gives the antipode
`(S, 1, 1)` of this quasi-bialgebra.
-/

namespace Published2.QuasiHopf

open TensorProduct Hopf.AdicQuasiBialgebra

universe u v

/-- A bialgebra over `k` as a quasi-bialgebra over `k`, with associator `1`. -/
noncomputable def baseOfBialgebra (k : Type u) [CommRing k] (H : Type v) [Ring H]
    [Bialgebra k H] : Hopf.QuasiBialgebra k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  comul_associator h := by
    rw [Units.val_one, mul_one, one_mul]
    exact Coalgebra.coassoc_symm_apply (R := k) h
  pentagon := by
    simp only [Units.val_one, _root_.map_one, mul_one, one_mul]
    rfl
  counit_comul h := by
    have h1 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
        (Bialgebra.comulAlgHom k H h) = 1 ⊗ₜ[k] h :=
      Coalgebra.rTensor_counit_comul (R := k) h
    rw [h1]
    simp
  comul_counit h := by
    have h1 : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
        (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 :=
      Coalgebra.lTensor_counit_comul (R := k) h
    rw [h1]
    simp
  counit_associator := by simp

/-- The antipode `S` of a Hopf algebra gives the antipode `(S, 1, 1)` of the quasi-bialgebra with
associator `1`. -/
theorem isAntipode_baseOfBialgebra (k : Type u) (H : Type v) [CommRing k] [Ring H]
    [HopfAlgebra k H] : (baseOfBialgebra k H).IsAntipode (HopfAlgebra.antipode k) 1 1 := by
  refine ⟨HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, fun a => ?_,
    fun a => ?_, ?_, ?_⟩
  · have h : Hopf.mulInsertTwo (HopfAlgebra.antipode k) (1 : H) LinearMap.id =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H :=
      TensorProduct.ext' fun x y => by simp
    rw [h]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · have h : Hopf.mulInsertTwo LinearMap.id (1 : H) (HopfAlgebra.antipode k) =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H :=
      TensorProduct.ext' fun x y => by simp
    rw [h]
    exact (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · refine (Hopf.mulInsertThree_tmul LinearMap.id 1 (HopfAlgebra.antipode k) 1 LinearMap.id
      (1 : H) 1 1).trans ?_
    simp
  · refine (congrArg _ (congrArg Units.val inv_one)).trans
      ((Hopf.mulInsertThree_tmul (HopfAlgebra.antipode k) 1 LinearMap.id 1
        (HopfAlgebra.antipode k) (1 : H) 1 1).trans ?_)
    simp

end Published2.QuasiHopf
