/-
The transfer of bicentral elements along Morita contexts in terms of the two pairings.
-/
import Canon.FurtherTheorems.SeparableFrobenius.TransferElement

/-!
# The transferred element in terms of the pairings

For a Morita context `f = (M, N, ε, η)` between `A` and `B` and a bicentral element `∑ xᵢ ⊗ yᵢ` of
`A ⊗ A`, the transferred element is the only element of `B ⊗ B` whose products with
`η⁻¹ (m ⊗ n) ⊗ η⁻¹ (m' ⊗ n')` are the sums `∑ η⁻¹ (m xᵢ ⊗ n') ⊗ η⁻¹ (m' yᵢ ⊗ n)`
(`FurtherTheorems.SeparableFrobenius.coe_transferElement_eq_iff`).
-/

universe u

open CategoryTheory Morita MulOpposite Bimodule

open scoped TensorProduct

namespace FurtherTheorems.SeparableFrobenius

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} (f : Context A B)
  (e : {e : A.carrier ⊗[k] A.carrier // Frobenius.IsBicentralElement e})

/-- The transferred map of bimodules is the one that belongs to the transferred element. -/
theorem transferMap_eq (s t : (f.M ≫ f.N).carrier) :
    transferMap f e.2 s t = (f.unit.inv s ⊗ₜ f.unit.inv t) * (transferElement f e).1 := by
  have h := transferMap_smul f e.2 (f.unit.inv s) 1 (f.unit.inv t) 1
    (f.unit.hom (1 : B.carrier)) (f.unit.hom (1 : B.carrier))
  rw [← Algebra.TensorProduct.one_def, mul_one] at h
  refine Eq.trans ?_ h
  have h₁ (s : (f.M ≫ f.N).carrier) : (f.M ≫ f.N).str.lsmul (f.unit.inv s : B.carrier)
      ((f.M ≫ f.N).str.rsmul (op 1) (f.unit.hom (1 : B.carrier))) = s := by
    rw [op_one, map_one, Module.End.one_apply, ← Alg2.map_lsmul, Alg2.id_lsmul_apply, mul_one,
      Alg2.inv_hom_apply]
  rw [h₁, h₁]

/-- The transferred element is characterised by its products with
`η⁻¹ (m ⊗ n) ⊗ η⁻¹ (m' ⊗ n')`. -/
theorem coe_transferElement_eq_iff (E : B.carrier ⊗[k] B.carrier) :
    (transferElement f e).1 = E ↔ ∀ (m m' : f.M.carrier) (n n' : f.N.carrier),
      (f.pairB m n ⊗ₜ f.pairB m' n') * E =
        TensorProduct.map (sandwich f m n') (sandwich f m' n) e := by
  constructor
  · rintro rfl m m' n n'
    exact (transferMap_eq f e _ _).symm
  · intro h
    have key (s t : (f.M ≫ f.N).carrier) :
        transferMap f e.2 s t = (f.unit.inv s ⊗ₜ f.unit.inv t) * E := by
      induction s using Tensor.induction_on with
      | zero => simp
      | add s s' h h' =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, add_mul, h, h']
      | tmul m n =>
        induction t using Tensor.induction_on with
        | zero => simp
        | add t t' h h' => simp only [map_add, TensorProduct.tmul_add, add_mul, h, h']
        | tmul m' n' => exact (h m m' n n').symm
    refine (key _ _).trans ?_
    rw [Alg2.hom_inv_apply]
    exact one_mul E

end FurtherTheorems.SeparableFrobenius
