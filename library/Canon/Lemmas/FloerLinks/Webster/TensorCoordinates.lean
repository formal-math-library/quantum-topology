/-
Lemmas only: the specialised coordinates of the integral form of a tensor product.
-/
import Canon.Lemmas.FloerLinks.Webster.ClassTensorGram
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.PiTensorProduct.Snoc
import Canon.Lemmas.QuantumGroup.TensorLowerFormula

/-!
# The specialised coordinates of a tensor of the integral form

Bases of Lusztig's forms of the factors give a basis of the integral form of the tensor product,
and with images `β J` of these basis tensors every integral tensor has a specialisation
`∑ J, c_J(q) β J`.

## Main results

* `FloerLinks.Webster.specTensor_add`, `FloerLinks.Webster.specTensor_smul`
* `FloerLinks.Webster.specTensor_snocTensor`: the specialisation of a tensor with a last
  factor added.
-/

universe u

open QuantumGroup QuantumGroup.RestrictedUq QuantumGroup.IntegrableModule
open QuantumGroup.IntegrableModule.RootForm

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type*} {C : CartanDatum I} {l : ℕ} {lam : Fin l → I → ℕ} {N : Fin l → ℕ}
  (e : ∀ m, Module.Basis (Fin (N m)) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
  {k : Type u} [CommRing k] (q : kˣ) {M : Type*} [AddCommGroup M] [Module k M]
  (β : (∀ m, Fin (N m)) → M)

open Classical in
/-- The specialisation of a tensor in the images of the basis tensors; a coordinate outside
`ℤ[q, q⁻¹]` counts as zero. -/
def specTensor (z : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) : M :=
  ∑ J, (if h : (Basis.piTensorProduct e).repr z J ∈ laurentSubalgebra ℤ ℚ then
    specializationHom k q ⟨_, h⟩ else 0) • β J

variable {e}

/-- A tensor with given integral coordinates. -/
theorem specTensor_eq {z : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    {c : (∀ m, Fin (N m)) → laurentSubalgebra ℤ ℚ}
    (hc : ∀ J, (Basis.piTensorProduct e).repr z J = c J) :
    specTensor e q β z = ∑ J, specializationHom k q (c J) • β J := by
  refine Finset.sum_congr rfl fun J _ => congrArg (· • β J) ?_
  rw [dif_pos (hc J ▸ (c J).2)]
  exact congrArg _ (Subtype.ext (hc J))

variable (hspan : ∀ m, Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (e m)) =
  integralForm C (lam m))
include hspan

/-- An integral tensor has integral coordinates. -/
theorem exists_coordinates {z : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    (hz : z ∈ Carrier.piTensorIntegralForm C lam) :
    ∃ c : (∀ m, Fin (N m)) → laurentSubalgebra ℤ ℚ,
      ∀ J, (Basis.piTensorProduct e).repr z J = c J :=
  ⟨fun J => ⟨_, repr_mem_of_mem_span _ ((span_range_piTensorBasis C lam e hspan).symm ▸ hz) J⟩,
    fun _ => rfl⟩

/-- The specialisation adds on integral tensors. -/
theorem specTensor_add {y z : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    (hy : y ∈ Carrier.piTensorIntegralForm C lam) (hz : z ∈ Carrier.piTensorIntegralForm C lam) :
    specTensor e q β (y + z) = specTensor e q β y + specTensor e q β z := by
  obtain ⟨c, hc⟩ := exists_coordinates hspan hy
  obtain ⟨c', hc'⟩ := exists_coordinates hspan hz
  rw [specTensor_eq q β hc, specTensor_eq q β hc', specTensor_eq q β (c := c + c') fun J => by
    rw [map_add, Finsupp.add_apply, hc J, hc' J]; rfl, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, map_add, add_smul]

/-- The specialisation of an integral multiple. -/
theorem specTensor_smul (a : laurentSubalgebra ℤ ℚ)
    {z : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    (hz : z ∈ Carrier.piTensorIntegralForm C lam) :
    specTensor e q β (a • z) = specializationHom k q a • specTensor e q β z := by
  obtain ⟨c, hc⟩ := exists_coordinates hspan hz
  rw [specTensor_eq q β hc, specTensor_eq q β (c := fun J => a * c J) fun J => by
    rw [← algebraMap_smul (RatFunc ℚ) a z, map_smul, Finsupp.smul_apply, hc J, smul_eq_mul,
      MulMemClass.coe_mul]
    rfl, Finset.smul_sum]
  simp only [map_mul, smul_smul]

omit hspan in
/-- The specialisation of zero. -/
theorem specTensor_zero : specTensor e q β 0 = 0 := by
  rw [specTensor_eq q β (c := 0) fun J => by simp]
  simp

section Snoc

omit hspan

variable {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {N : Fin (l + 1) → ℕ}
  (e : ∀ m, Module.Basis (Fin (N m)) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))

/-- The coordinates of a tensor with a last factor added are products. -/
theorem repr_snocTensor (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) (J : ∀ m, Fin (N m)) :
    (Basis.piTensorProduct e).repr
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) J =
      (Basis.piTensorProduct fun m : Fin l => e m.castSucc).repr x (fun m => J m.castSucc) *
        (e (Fin.last l)).repr y (J (Fin.last l)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, PiTensorProduct.snocTensor_tprod,
      Basis.piTensorProduct_repr_tprod_apply,
      Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_castSucc]
    congr 2
    · exact Finset.prod_congr rfl fun m _ => by rw [Fin.snoc_castSucc]
    · rw [Fin.snoc_last]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, ha, hb, add_mul]

/-- A tensor of integral tensors with a last factor added is integral. -/
theorem snocTensor_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)}
    (hx : x ∈ Carrier.piTensorIntegralForm C fun m : Fin l => lam m.castSucc)
    {y : IntegrableModule.RootForm C (lam (Fin.last l))} (hy : y ∈ integralForm C (lam (Fin.last l))) :
    PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y ∈
      Carrier.piTensorIntegralForm C lam := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [PiTensorProduct.snocTensor_tprod]
    refine tprod_mem_piTensorIntegralForm C lam fun m => ?_
    cases m using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hy
    | cast m => rw [Fin.snoc_castSucc]; exact hv m
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c ha

/-- An operator on the last factor of a tensor with a last factor added. -/
theorem factorEnd_last_snocTensor
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam (Fin.last l))))
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    factorEnd C lam (Fin.last l) f
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x (f y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    rw [PiTensorProduct.snocTensor_tprod, PiTensorProduct.snocTensor_tprod, factorEnd_tprod,
      Fin.snoc_last, Fin.update_snoc_last]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- `F_i` on all factors of a tensor with a last factor added. -/
theorem lowerGen_snocTensor_last (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    lowerGen C lam (l + 1) i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (lowerGen C (fun m => lam m.castSucc) l i x) (opKInv C (lam (Fin.last l)) i y) +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opF C (lam (Fin.last l)) i y) := by
  rw [lowerGen_succ C lam i (Nat.lt_succ_self l), LinearMap.add_apply, Module.End.mul_apply,
    show (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l from rfl,
    factorEnd_last_snocTensor, factorEnd_last_snocTensor, lowerGen_snocTensor C lam i le_rfl]

variable {e} {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- **The specialisation of a tensor with a last factor added** is the product of those of its
parts, for images of basis tensors that are products. -/
theorem specTensor_snocTensor (g : (Fin (N (Fin.last l)) → k) →ₗ[k] Y)
    (β : (∀ m : Fin l, Fin (N m.castSucc)) → X)
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)}
    {c : (∀ m : Fin l, Fin (N m.castSucc)) → laurentSubalgebra ℤ ℚ}
    (hc : ∀ J, (Basis.piTensorProduct fun m : Fin l => e m.castSucc).repr x J = c J)
    {y : IntegrableModule.RootForm C (lam (Fin.last l))}
    {d : Fin (N (Fin.last l)) → laurentSubalgebra ℤ ℚ}
    (hd : ∀ s, (e (Fin.last l)).repr y s = d s) :
    specTensor e q (fun J => g (Pi.single (J (Fin.last l)) 1) ⊗ₜ[k] β fun m => J m.castSucc)
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      g (fun s => specializationHom k q (d s)) ⊗ₜ[k]
        specTensor (fun m : Fin l => e m.castSucc) q β x := by
  rw [specTensor_eq q _ (c := fun J => c (fun m => J m.castSucc) * d (J (Fin.last l))) fun J => by
    rw [repr_snocTensor, hc, hd, MulMemClass.coe_mul], specTensor_eq q β hc,
    ← (Fin.snocEquiv fun m => Fin (N m)).sum_comp, Fintype.sum_prod_type, TensorProduct.tmul_sum]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [pi_eq_sum_univ' fun s => specializationHom k q (d s), map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, TensorProduct.smul_tmul, smul_smul, map_mul, mul_comm, TensorProduct.tmul_smul]

end Snoc

end FloerLinks.Webster
