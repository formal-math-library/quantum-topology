import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.SplitAlgebra
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.Maschke
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The components of a cocommutative Hopf algebra at its group-like elements

Let `H` be a finite-dimensional cocommutative Hopf algebra over a field `k` such that all residue
fields of the commutative algebra `H*` are `k`.  The idempotents of `H*` at the group-like
elements cut `H` into components; the component at `1` is a Hopf subalgebra, stable under
conjugation by group-like elements, and the component at `g` is its translate by `g`.
-/

noncomputable section

open Coalgebra TensorProduct

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The dual algebra of a cocommutative coalgebra is commutative. -/
instance instCommRingDual [Coalgebra.IsCocomm k H] : CommRing (Hopf.Dual k H) :=
  { (inferInstance : Ring (Hopf.Dual k H)) with
    mul_comm := fun f g => mul_comm (G := WithConv (H →ₗ[k] k)) f g }

/-- The group-like elements of a finite-dimensional coalgebra form a finite set. -/
instance instFiniteGroupLike [FiniteDimensional k H] : Finite (GroupLike k H) :=
  (linearIndep_groupLikeVal (R := k) (A := H)).finite

/-- Evaluation of linear forms at a group-like element is a character of the dual algebra. -/
def evalPoint (g : GroupLike k H) : Hopf.Dual k H →ₐ[k] k :=
  AlgHom.ofLinearMap
    { toFun := fun f => f (g : H)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((Hopf.Dual.one_apply (g : H)).trans g.2.counit_eq_one)
    fun f f' => by
      change (f * f') (g : H) = f (g : H) * f' (g : H)
      rw [Hopf.Dual.mul_apply_eq_dualDistrib, g.2.comul_eq_tmul_self, Hopf.Dual.dualDistrib_tmul]

/-- The value of the character at a group-like element. -/
@[simp]
theorem evalPoint_apply (g : GroupLike k H) (f : Hopf.Dual k H) : evalPoint g f = f (g : H) := rfl

variable [FiniteDimensional k H]

/-- Every character of the dual algebra is the evaluation at a unique group-like element. -/
theorem evalPoint_bijective : Function.Bijective (evalPoint : GroupLike k H → _) := by
  constructor
  · intro g h hgh
    refine GroupLike.val_injective ((Module.evalEquiv k H).injective (LinearMap.ext fun f => ?_))
    exact DFunLike.congr_fun hgh ((Hopf.Dual.linearEquiv k H).symm f)
  · intro φ
    set x := (Module.evalEquiv k H).symm
      (φ.toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k H).symm.toLinearMap)
    have hx : ∀ f : Hopf.Dual k H, f x = φ f := fun f => by
      have h := Module.apply_evalEquiv_symm_apply (R := k) (M := H)
        (Hopf.Dual.linearEquiv k H f)
        (φ.toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k H).symm.toLinearMap)
      exact h.trans (congrArg φ ((Hopf.Dual.linearEquiv k H).symm_apply_apply f))
    refine ⟨⟨x, ?_, ?_⟩, AlgHom.ext fun f => hx f⟩
    · rw [← Hopf.Dual.one_apply (R := k) x, hx, map_one]
    · refine (Module.evalEquiv k (H ⊗[k] H)).injective (LinearMap.ext fun F => ?_)
      obtain ⟨t, rfl⟩ := (Hopf.Dual.dualDistribEquiv k H).surjective F
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply,
        Hopf.Dual.dualDistribEquiv_apply]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
      | tmul f f' =>
        rw [← Hopf.Dual.mul_apply_eq_dualDistrib, Hopf.Dual.dualDistrib_tmul, hx, hx, hx, map_mul]

/-- The endomorphism `a ↦ ∑ f(a₁) a₂` of a form `f`. -/
def component (f : Hopf.Dual k H) : H →ₗ[k] H :=
  Hopf.evalLeft (Hopf.Dual.linearEquiv k H f)

omit [FiniteDimensional k H] in
/-- The endomorphism of a form, for a given expression of the comultiplication. -/
theorem component_eq_sum (f : Hopf.Dual k H) {a : H} {ι : Type*} (s : Finset ι) (l r : ι → H)
    (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) : component f a = ∑ i ∈ s, f (l i) • r i :=
  Hopf.evalLeft_eq_sum _ s l r h

omit [FiniteDimensional k H] in
/-- Comultiplication commutes with the endomorphism of a form, acting on the first factor. -/
theorem comul_component (f : Hopf.Dual k H) (a : H) :
    comul (component f a) = (component f).rTensor H (comul (R := k) a) := by
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ
      (Hopf.Dual.linearEquiv k H f).rTensor (H ⊗[k] H)
  have h1 : ∀ t : H ⊗[k] H, comul (R := k)
      (TensorProduct.lid k H ((Hopf.Dual.linearEquiv k H f).rTensor H t)) =
        F ((comul (R := k)).lTensor H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => simp [F]
  have h2 : ∀ t : H ⊗[k] H, (component f).rTensor H t =
      F (TensorProduct.assoc k H H H ((comul (R := k)).rTensor H t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, component, Hopf.evalLeft_apply]
      generalize comul (R := k) x = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
      | tmul p q => simp [F, smul_tmul']
  rw [h2, Coalgebra.coassoc_apply, component, Hopf.evalLeft_apply, h1]

omit [FiniteDimensional k H] in
/-- The endomorphism of a product of forms is the composite. -/
theorem component_mul (f f' : Hopf.Dual k H) (a : H) :
    component f' (component f a) = component (f * f') a := by
  rw [component, component, component, ← LinearMap.comp_apply, Hopf.evalLeft_comp_evalLeft]
  congr 2
  ext x
  change f' (component f x) = (f * f') x
  rw [component_eq_sum f _ _ _ (ℛ k x).eq, map_sum, Hopf.Dual.mul_apply f f' _ _ _ (ℛ k x).eq.symm]
  simp

omit [FiniteDimensional k H] in
/-- The endomorphism of the unit of the dual algebra is the identity. -/
theorem component_one (a : H) : component (1 : Hopf.Dual k H) a = a :=
  LinearMap.congr_fun (Hopf.evalLeft_counit (k := k) (H := H)) a

omit [FiniteDimensional k H] in
/-- The endomorphism of a form on a group-like element. -/
theorem component_groupLike (f : Hopf.Dual k H) (g : GroupLike k H) :
    component f (g : H) = f (g : H) • (g : H) := by
  rw [component_eq_sum f {()} (fun _ => (g : H)) (fun _ => (g : H))
    (by simp [g.2.comul_eq_tmul_self])]
  simp

/-- A family of idempotent forms indexed by the group-like elements, each `1` at its own element
and multiplicative in the sense of a grading by the group. -/
structure IsComponentFamily [Fintype (GroupLike k H)] (e : GroupLike k H → Hopf.Dual k H) :
    Prop where
  /-- The forms are complete orthogonal idempotents. -/
  complete : CompleteOrthogonalIdempotents e
  /-- Each form is `1` at its own group-like element. -/
  apply_self : ∀ g, e g (g : H) = 1
  /-- Each form vanishes at the other group-like elements. -/
  apply_of_ne : ∀ g h, h ≠ g → e g (h : H) = 0
  /-- The forms make a grading by the group on products. -/
  apply_mul : ∀ γ a b, e γ (a * b) = ∑ α, e α a * e (α⁻¹ * γ) b
  /-- The form of the unit is invariant under the antipode. -/
  apply_antipode : ∀ a, e 1 (HopfAlgebra.antipode k a) = e 1 a

/-- **The component idempotents exist** when all residue fields of the dual algebra are the base
field. -/
theorem exists_isComponentFamily [Coalgebra.IsCocomm k H] [Fintype (GroupLike k H)]
    (hsplit : ∀ m : Ideal (Hopf.Dual k H),
      m.IsMaximal → Function.Surjective (algebraMap k (Hopf.Dual k H ⧸ m))) :
    ∃ e : GroupLike k H → Hopf.Dual k H, IsComponentFamily e := by
  classical
  let p := Equiv.ofBijective (evalPoint : GroupLike k H → _) evalPoint_bijective
  let _ : Fintype (Hopf.Dual k H →ₐ[k] k) := Fintype.ofEquiv _ p
  obtain ⟨d, hd, hdval⟩ := exists_characterIdempotents hsplit
  let e : GroupLike k H → Hopf.Dual k H := fun g => d (p g)
  have he : CompleteOrthogonalIdempotents e := (CompleteOrthogonalIdempotents.equiv p).2 hd
  have heval : ∀ g h : GroupLike k H, e g (h : H) = if h = g then 1 else 0 := fun g h => by
    have hv := hdval (p h) (p g)
    simp only [p.injective.eq_iff] at hv
    simpa [p, e] using hv
  refine ⟨e, he, fun g => by simp [heval], fun g h hne => by simp [heval, hne], fun γ a b => ?_, ?_⟩
  · set t : Hopf.Dual k H ⊗[k] Hopf.Dual k H := ∑ α, e α ⊗ₜ[k] e (α⁻¹ * γ) with ht
    have ht' : IsIdempotentElem t := by
      rw [ht, IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single α]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, (he.idem α).eq, (he.idem _).eq]
      · intro β _ hne
        rw [Algebra.TensorProduct.tmul_mul_tmul, he.ortho (Ne.symm hne), zero_tmul]
      · simp
    have hc : IsIdempotentElem (Hopf.Dual.comul k H (e γ)) := by
      rw [IsIdempotentElem, ← Hopf.Dual.comul_mul, (he.idem γ).eq]
    have hlift : ∀ (g h : GroupLike k H) (u : Hopf.Dual k H ⊗[k] Hopf.Dual k H),
        Algebra.TensorProduct.lift (evalPoint g) (evalPoint h) (fun _ _ => Commute.all _ _) u =
          Hopf.Dual.dualDistrib k H u ((g : H) ⊗ₜ[k] (h : H)) := fun g h u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s u hs hu => simp only [map_add, LinearMap.add_apply, hs, hu]
      | tmul f f' => simp
    have heq : Hopf.Dual.comul k H (e γ) = t := by
      refine eq_of_forall_algHom_tensor hsplit hsplit hc ht' fun φ ψ => ?_
      obtain ⟨g, rfl⟩ := evalPoint_bijective.2 φ
      obtain ⟨h, rfl⟩ := evalPoint_bijective.2 ψ
      rw [hlift, hlift, Hopf.Dual.dualDistrib_comul_tmul, ← GroupLike.val_mul, heval, ht,
        map_sum, LinearMap.sum_apply, Finset.sum_eq_single g]
      · simp [heval, eq_inv_mul_iff_mul_eq]
      · intro α _ hne
        simp [heval, Ne.symm hne]
      · simp
    rw [← Hopf.Dual.dualDistrib_comul_tmul, heq, ht, map_sum, LinearMap.sum_apply]
    simp
  · have hmul : ∀ f f' : Hopf.Dual k H, Hopf.Dual.antipode k H (f * f') =
        Hopf.Dual.antipode k H f * Hopf.Dual.antipode k H f' := fun f f' => by
      ext x
      rw [Hopf.Dual.antipode_apply, Hopf.Dual.mul_apply_eq_dualDistrib, Hopf.comul_antipode,
        Coalgebra.comm_comul, Hopf.Dual.mul_apply_eq_dualDistrib]
      generalize comul (R := k) x = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s u hs hu => simp only [map_add, hs, hu]
      | tmul p q => simp [Hopf.Dual.antipode_apply]
    have heq : Hopf.Dual.antipode k H (e 1) = e 1 := by
      refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ (he.idem 1)
        (isNilpotent_of_forall_algHom hsplit fun φ => ?_)
      · rw [IsIdempotentElem, ← hmul, (he.idem 1).eq]
      · obtain ⟨g, rfl⟩ := evalPoint_bijective.2 φ
        rw [evalPoint_apply, Hopf.Dual.sub_apply, Hopf.Dual.antipode_apply, ← GroupLike.val_inv,
          heval, heval]
        simp
    intro a
    conv_rhs => rw [← heq]
    rw [Hopf.Dual.antipode_apply]

namespace IsComponentFamily

variable [Fintype (GroupLike k H)] {e : GroupLike k H → Hopf.Dual k H} (he : IsComponentFamily e)

include he
omit [FiniteDimensional k H]

/-- The components of a product. -/
theorem component_mul_elem (γ : GroupLike k H) (a b : H) :
    component (e γ) (a * b) = ∑ α, component (e α) a * component (e (α⁻¹ * γ)) b := by
  have h : ∑ p ∈ (ℛ k a).index ×ˢ (ℛ k b).index,
      ((ℛ k a).left p.1 * (ℛ k b).left p.2) ⊗ₜ[k] ((ℛ k a).right p.1 * (ℛ k b).right p.2) =
        comul (R := k) (a * b) := by
    rw [Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k b).eq, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [component_eq_sum _ _ _ _ h]
  simp only [component_eq_sum _ _ _ _ (ℛ k a).eq, component_eq_sum _ _ _ _ (ℛ k b).eq,
    Finset.sum_mul_sum, smul_mul_smul_comm, he.apply_mul, Finset.sum_smul, Finset.sum_product]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The component of a group-like element. -/
theorem component_point [DecidableEq (GroupLike k H)] (γ g : GroupLike k H) :
    component (e γ) (g : H) = if g = γ then (g : H) else 0 := by
  rw [component_groupLike]
  split_ifs with h
  · rw [h, he.apply_self, one_smul]
  · rw [he.apply_of_ne γ g h, zero_smul]

/-- Right translation by a group-like element translates the components. -/
theorem component_mul_point (γ g : GroupLike k H) (a : H) :
    component (e γ) (a * (g : H)) = component (e (γ * g⁻¹)) a * (g : H) := by
  classical
  rw [he.component_mul_elem, Finset.sum_eq_single (γ * g⁻¹)]
  · rw [he.component_point, if_pos (by group)]
  · intro α _ hne
    rw [he.component_point, if_neg, mul_zero]
    exact fun h => hne (by rw [h]; group)
  · simp

/-- Left translation by a group-like element translates the components. -/
theorem component_point_mul (γ g : GroupLike k H) (a : H) :
    component (e γ) ((g : H) * a) = (g : H) * component (e (g⁻¹ * γ)) a := by
  classical
  rw [he.component_mul_elem, Finset.sum_eq_single g]
  · rw [he.component_point, if_pos rfl]
  · intro α _ hne
    rw [he.component_point, if_neg (Ne.symm hne), zero_mul]
  · simp

/-- Distinct components are independent. -/
theorem component_component [DecidableEq (GroupLike k H)] (α β : GroupLike k H) (a : H) :
    component (e β) (component (e α) a) = if α = β then component (e α) a else 0 := by
  rw [component_mul]
  split_ifs with h
  · rw [h, (he.complete.idem β).eq]
  · rw [he.complete.ortho h, component, map_zero, map_zero, LinearMap.zero_apply]

/-- An element is the sum of its components. -/
theorem sum_component (a : H) : ∑ γ, component (e γ) a = a := by
  conv_rhs => rw [← component_one (k := k) a, ← he.complete.complete]
  simp [component]

/-- **The component at the identity**, a subalgebra. -/
def identityComponent : Subalgebra k H where
  carrier := {a | component (e 1) a = a}
  add_mem' {a b} ha hb := (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
  mul_mem' {a b} (ha : component (e 1) a = a) (hb : component (e 1) b = b) := by
    classical
    change component (e 1) (a * b) = a * b
    rw [he.component_mul_elem, Finset.sum_eq_single 1]
    · rw [ha, inv_one, one_mul, hb]
    · intro α _ hne
      rw [← ha, he.component_component, if_neg (Ne.symm hne), zero_mul]
    · simp
  algebraMap_mem' c := by
    change component (e 1) (algebraMap k H c) = algebraMap k H c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← GroupLike.val_one (R := k) (A := H),
      component_groupLike, he.apply_self, one_smul]

/-- The component at the identity of any element lies in the subalgebra. -/
theorem component_one_mem (a : H) : component (e 1) a ∈ he.identityComponent := by
  classical
  exact (he.component_component 1 1 a).trans (if_pos rfl)

/-- The component at the identity is a Hopf subalgebra. -/
theorem isHopfSubalgebra [Coalgebra.IsCocomm k H] :
    HopfAlgebra.IsHopfSubalgebra he.identityComponent where
  comul_mem a (ha : component (e 1) a = a) := by
    have hr : ∀ b : H, (component (e 1)).lTensor H (comul (R := k) b) =
        comul (component (e 1) b) := fun b => by
      rw [← Coalgebra.comm_comul k (component (e 1) b), comul_component]
      conv_lhs => rw [← Coalgebra.comm_comul k b]
      generalize comul (R := k) b = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s u hs hu => simp only [map_add, hs, hu]
      | tmul p q => simp
    have h : comul (R := k) a = TensorProduct.map (component (e 1)) (component (e 1))
        (comul (R := k) a) := by
      conv_lhs => rw [← ha, comul_component, ← ha, ← hr]
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    rw [h]
    generalize comul (R := k) a = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add s u hs hu =>
      rw [map_add]
      exact Subalgebra.add_mem _ hs hu
    | tmul p q =>
      exact ⟨⟨_, he.component_one_mem p⟩ ⊗ₜ ⟨_, he.component_one_mem q⟩, rfl⟩
  antipode_mem a (ha : component (e 1) a = a) := by
    change component (e 1) (HopfAlgebra.antipode k a) = HopfAlgebra.antipode k a
    have hS : comul (R := k) (HopfAlgebra.antipode k a) = ∑ i ∈ (ℛ k a).index,
        HopfAlgebra.antipode k ((ℛ k a).left i) ⊗ₜ[k]
          HopfAlgebra.antipode k ((ℛ k a).right i) := by
      rw [Hopf.comul_antipode, Coalgebra.comm_comul, ← (ℛ k a).eq, map_sum]
      simp
    rw [component_eq_sum _ _ _ _ hS.symm]
    simp only [he.apply_antipode]
    conv_rhs => rw [← ha, component_eq_sum _ _ _ _ (ℛ k a).eq, map_sum]
    simp only [map_smul]

/-- Conjugation by a group-like element preserves the component at the identity. -/
theorem conj_mem (g : GroupLike k H) {a : H} (ha : a ∈ he.identityComponent) :
    (g : H) * a * ((g⁻¹ : GroupLike k H) : H) ∈ he.identityComponent := by
  change component (e 1) _ = _
  rw [he.component_mul_point, he.component_point_mul]
  have h : g⁻¹ * (1 * g⁻¹⁻¹) = 1 := by group
  rw [h, show component (e 1) a = a from ha]

end IsComponentFamily

end GarsideBaxter.FiniteGeneration
