import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.SweedlerPowerTrace
import Canon.Published.Hopf.CyclicShift

/-!
# The cyclic shift of invariant tensors, for comodules and for representations

Let `H` be an involutory Hopf algebra. A comodule over `H` with a basis is a comatrix `M` over `H`,
and `Hopf.cyclicOperator` shifts the factors of the invariant vectors of its tensor powers. If a
Hopf algebra `A` is paired with `H`, for instance the dual of `H`, then `A` acts on the comodule,
and `Published.Hopf.cyclicShiftOnInvariants` shifts the factors of the invariants of the tensor
powers of this representation. In coordinates the two operators are equal.

## Main definitions

* `Published.Links.CyclicOperator.IsPairing`: pairings of Hopf algebras.
* `Published.Links.CyclicOperator.invariantsEquiv`: the invariants of a representation in
  coordinates.

## Main results

* `Published.Links.CyclicOperator.cyclicOperator_invariantsEquiv`: the two operators agree.
* `Published.Links.CyclicOperator.isPairing_dual`, `Published.Links.CyclicOperator.exists_dualRep`:
  if `H` is finite and free, this covers all comodules with a finite basis.
* `Published.Links.CyclicOperator.isPairing_eval`,
  `Published.Links.CyclicOperator.exists_isComatrix`: if `A` is finite and free, this covers all
  representations with a finite basis.
-/

namespace Published.Links.CyclicOperator

open Coalgebra HopfAlgebra Module
open scoped TensorProduct

variable {k A H V ι : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V]

/-- A pairing of Hopf algebras `A` and `H`, in which the coproduct of `A` is dual to the product of
`H` and the counit of `A` to the unit of `H`, and which separates the elements of `H`. -/
structure IsPairing (β : A →ₗ[k] Dual k H) : Prop where
  /-- The coproduct of `A` is dual to the product of `H`. -/
  apply_mul : ∀ a x y,
    β a (x * y) = TensorProduct.dualDistrib k H H (TensorProduct.map β β (comul a)) (x ⊗ₜ y)
  /-- The counit of `A` is dual to the unit of `H`. -/
  apply_one : ∀ a, β a 1 = counit a
  /-- Only zero is paired to zero with all elements of `A`. -/
  eq_zero : ∀ x, (∀ a, β a x = 0) → x = 0

variable {β : A →ₗ[k] Dual k H} (hβ : IsPairing β)

include hβ in
/-- The value of an element of `A` at a product, by a representation of its coproduct. -/
theorem IsPairing.apply_mul_eq_sum (a : A) (x y : H) : β a (x * y) =
    ∑ s ∈ (ℛ k a).index, β ((ℛ k a).left s) x * β ((ℛ k a).right s) y := by
  rw [hβ.apply_mul, ← (ℛ k a).eq, map_sum, map_sum, LinearMap.sum_apply]
  rfl

variable {M : Matrix ι ι H} (b : Basis ι k V)
  {ρ : A →ₐ[k] End k V} [Fintype ι] (hρ : ∀ a j, ρ a (b j) = ∑ i, β a (M i j) • b i)

include hβ hρ in
/-- In the basis of the tensor power, an element acts by its pairing with the comatrix of the
tensor power. -/
theorem tensorPowerRep_basis (a : A) : ∀ (n : ℕ) (q : Fin n → ι),
    Hopf.tensorPowerRep ρ n a (PiTensorProduct.tprod k fun l => b (q l)) =
      ∑ p, β a (Hopf.comatrixPow M n p q) • PiTensorProduct.tprod k fun l => b (p l)
  | 0, q => by
    have h : β a (Hopf.comatrixPow M 0 default q) = counit (R := k) a := hβ.apply_one a
    rw [Hopf.tensorPowerRep_zero_apply, Fintype.sum_unique, h, Subsingleton.elim q default]
    rfl
  | n + 1, q => by
    have e (f : Fin n → ι) (i : ι) : (fun l => b (Fin.snoc (α := fun _ => ι) f i l)) =
        Fin.snoc (α := fun _ => V) (fun l => b (f l)) (b i) := by
      ext l
      cases l using Fin.lastCases <;> simp
    induction q using Fin.snocCases with
    | _ q j =>
    rw [e, Hopf.tensorPowerRep_succ_apply, Hopf.tensorRep_eq_sum,
      ← (Hopf.snocEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, tensorPowerRep_basis _ n, hρ]
    have h (x : Fin n → ι) (y : ι) : Hopf.snocEquiv n (x, y) = Fin.snoc x y := rfl
    simp only [h, e, Hopf.comatrixPow_snoc, hβ.apply_mul_eq_sum, ← Hopf.lastFactorEquiv_tmul,
      ← map_smul, ← map_sum]
    congr 1
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hβ hρ in
/-- The coordinates of the image of a tensor under an element of `A`. -/
theorem equivFun_tensorPowerRep (a : A) {n : ℕ} (x : ⨂[k]^n V) (p : Fin n → ι) :
    (Basis.piTensorProduct fun _ => b).equivFun (Hopf.tensorPowerRep ρ n a x) p =
      β a (∑ q, (Basis.piTensorProduct fun _ => b).equivFun x q • Hopf.comatrixPow M n p q) := by
  classical
  set B := Basis.piTensorProduct fun _ : Fin n => b with hB
  have h (q : Fin n → ι) : Hopf.tensorPowerRep ρ n a (B q) =
      ∑ p, β a (Hopf.comatrixPow M n p q) • B p := by
    simpa [hB] using tensorPowerRep_basis hβ b hρ a n q
  conv_lhs => rw [← B.sum_equivFun x]
  simp only [map_sum, map_smul, h, Finset.sum_apply, Pi.smul_apply, B.equivFun_self, smul_eq_mul]
  simp

include hβ hρ in
/-- A tensor is invariant under `A` exactly when its coordinates are an invariant vector of the
comatrix of the tensor power. -/
theorem mem_invariants_iff {n : ℕ} (x : ⨂[k]^n V) :
    x ∈ RefAgreement.Hopf.invariants (Hopf.tensorPowerRep ρ n) ↔
      (Basis.piTensorProduct fun _ => b).equivFun x ∈
        Hopf.invariantVectors k (Hopf.comatrixPow M n) := by
  set B := Basis.piTensorProduct fun _ : Fin n => b with hB
  have h (a : A) : Hopf.tensorPowerRep ρ n a x = counit (R := k) a • x ↔
      ∀ p, β a (∑ q, B.equivFun x q • Hopf.comatrixPow M n p q - B.equivFun x p • 1) = 0 := by
    rw [← B.equivFun.injective.eq_iff, funext_iff]
    refine forall_congr' fun p => ?_
    rw [hB, equivFun_tensorPowerRep hβ b hρ, map_sub, sub_eq_zero, map_smul, map_smul, hβ.apply_one,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  exact (forall_congr' h).trans ⟨fun h p => sub_eq_zero.1 (hβ.eq_zero _ fun a => h a p),
    fun h a p => by rw [h p, sub_self, map_zero]⟩

/-- The coordinates of the invariants of `V^{⊗n}` are the invariant vectors of the comatrix of the
tensor power. -/
noncomputable def invariantsEquiv (n : ℕ) :
    RefAgreement.Hopf.invariants (Hopf.tensorPowerRep ρ n) ≃ₗ[k]
      Hopf.invariantVectors k (Hopf.comatrixPow M n) :=
  (Basis.piTensorProduct fun _ => b).equivFun.ofSubmodules _ _ <| by
    ext y
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearEquiv.coe_coe,
      mem_invariants_iff hβ b hρ, LinearEquiv.apply_symm_apply]

/-- The coordinates of the shift of a tensor. -/
theorem equivFun_cyclicShift {r : ℕ} (x : ⨂[k]^(r + 1) V) :
    (Basis.piTensorProduct fun _ => b).equivFun (Hopf.cyclicShift k V (r + 1) x) =
      (Basis.piTensorProduct fun _ => b).equivFun x ∘ Hopf.shiftEquiv r := by
  have h : (Basis.piTensorProduct fun _ => b).equivFun.toLinearMap ∘ₗ
      (Hopf.cyclicShift k V (r + 1)).toLinearMap = LinearMap.funLeft k k (Hopf.shiftEquiv r) ∘ₗ
        (Basis.piTensorProduct fun _ : Fin (r + 1) => b).equivFun.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => funext fun q => ?_)
    have hq (i : Fin (r + 1)) : Hopf.shiftEquiv r q (finRotate (r + 1) i) = q i :=
      congrArg q ((finRotate (r + 1)).symm_apply_apply i)
    simpa [-finRotate_apply, Hopf.cyclicShift_tprod, hq] using
      Equiv.prod_comp (finRotate (r + 1)) fun i => b.repr (f i) (Hopf.shiftEquiv r q i)
  exact LinearMap.congr_fun h x

variable [DecidableEq ι]

/-- **The cyclic operators agree.** Let the matrices of a representation `ρ` of `A` be paired with a
comatrix `M` over `H`. The coordinates of the invariant tensors carry
`Published.Hopf.cyclicShiftOnInvariants` on the invariants of the `r + 1`-st tensor power of `ρ` to
`Hopf.cyclicOperator` on the invariant vectors of the `r + 1`-st tensor power of `M`. -/
theorem cyclicOperator_invariantsEquiv (hM : Hopf.IsComatrix k M) (hH : Hopf.IsInvolutory k H)
    (hA : Hopf.IsInvolutory k A) (r : ℕ)
    (x : RefAgreement.Hopf.invariants (Hopf.tensorPowerRep ρ (r + 1))) :
    Hopf.cyclicOperator hM hH r (invariantsEquiv hβ b hρ (r + 1) x) =
      invariantsEquiv hβ b hρ (r + 1) (Hopf.cyclicShiftOnInvariants hA ρ (r + 1) x) :=
  Subtype.ext (equivFun_cyclicShift b x.1).symm

/-! ### Comodules over a finite free Hopf algebra -/

section Comodule

variable [Module.Free k H] [Module.Finite k H]

variable (k H) in
/-- The dual of a finite free Hopf algebra `H` is paired with `H`. -/
theorem isPairing_dual :
    IsPairing (A := Hopf.Dual k H) (Hopf.Dual.linearEquiv k H).toLinearMap where
  apply_mul f x y := (Hopf.Dual.dualDistrib_comul_tmul k H f x y).symm
  apply_one _ := rfl
  eq_zero x h := (Module.forall_dual_apply_eq_zero_iff k x).1 fun f =>
    h ((Hopf.Dual.linearEquiv k H).symm f)

omit [Module.Free k H] [Module.Finite k H] in
/-- Every comatrix over `H` is paired with the matrices of a representation of the dual of `H`. -/
theorem exists_dualRep (hM : Hopf.IsComatrix k M) :
    ∃ ρ : Hopf.Dual k H →ₐ[k] End k (ι → k), ∀ f j, ρ f (Pi.basisFun k ι j) =
      ∑ i, Hopf.Dual.linearEquiv k H f (M i j) • Pi.basisFun k ι i := by
  let L : Hopf.Dual k H →ₗ[k] Matrix ι ι k :=
    { toFun f := Matrix.of fun i j => f (M i j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨(Matrix.toLinAlgEquiv' (R := k) (n := ι)).toAlgHom.comp (AlgHom.ofLinearMap L ?_ ?_),
    fun f j => ?_⟩
  · ext i j
    exact (hM.counit_eq i j).trans Matrix.one_apply.symm
  · intro f g
    ext i j
    exact Hopf.Dual.mul_apply f g _ _ _ (hM.comul_eq i j)
  · ext i
    have h : L f i j = f (M i j) := rfl
    simp [h, Pi.single_apply]

end Comodule

/-! ### Representations of a finite free Hopf algebra -/

section Representation

variable [Module.Free k A] [Module.Finite k A]

variable (k A) in
/-- A finite free Hopf algebra is paired with its dual by evaluation. -/
theorem isPairing_eval :
    IsPairing (H := Hopf.Dual k A) (Hopf.Dual.linearEquiv k A).toLinearMap.flip where
  apply_mul a f g := by
    refine (Hopf.Dual.mul_apply f g _ _ _ (ℛ k a).eq.symm).trans ?_
    rw [← (ℛ k a).eq, map_sum, map_sum, LinearMap.sum_apply]
    rfl
  apply_one _ := rfl
  eq_zero f h := Hopf.Dual.ext h

/-- The matrices of every representation of `A` in a finite basis are paired with a comatrix over
the dual of `A`. -/
theorem exists_isComatrix (ρ : A →ₐ[k] End k V) :
    ∃ M : Matrix ι ι (Hopf.Dual k A), Hopf.IsComatrix k M ∧
      ∀ a j, ρ a (b j) = ∑ i, (Hopf.Dual.linearEquiv k A).toLinearMap.flip a (M i j) • b i := by
  let M : Matrix ι ι (Hopf.Dual k A) := Matrix.of fun i j =>
    (Hopf.Dual.linearEquiv k A).symm (b.coord i ∘ₗ ρ.toLinearMap.flip (b j))
  have h (a : A) (j : ι) : ρ a (b j) = ∑ i, M i j a • b i := (b.sum_repr (ρ a (b j))).symm
  refine ⟨M, ⟨fun i j => ?_, fun i j => ?_⟩, h⟩
  · refine (Hopf.Dual.comul_eq_iff k A _ _).2 fun x y => ?_
    have e : M i j (x * y) = b.coord i (ρ x (ρ y (b j))) := by
      rw [← Module.End.mul_apply, ← map_mul]
      rfl
    rw [e, h y, map_sum, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, Hopf.Dual.dualDistrib_tmul, smul_eq_mul, mul_comm]
    rfl
  · have e : counit (R := k) (M i j) = b.coord i (ρ 1 (b j)) := rfl
    rw [e, map_one, Module.End.one_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

end Representation

end Published.Links.CyclicOperator
