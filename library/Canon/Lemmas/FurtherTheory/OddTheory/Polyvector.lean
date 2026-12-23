/-
The exterior algebra of two copies of a complex vector space.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Polyvectors of two copies of a space

The exterior algebra of `V × V`.  A pair of vectors, one from each copy, gives an element of even
degree, so products of such pairs do not depend on an order, and a change of basis multiplies the
product of the pairs of a basis by the square of the determinant.

## Main definitions

* `FurtherTheory.OddTheory.Polyvector V`: the exterior algebra of `V × V`.
* `FurtherTheory.OddTheory.box v w`: the product of `v` in the first copy with `w` in the second.
* `FurtherTheory.OddTheory.boxes v`: the product of the elements `box (v k) (v k)`.
* `FurtherTheory.OddTheory.push f`: the map of a linear map.
-/

open Module

noncomputable section

namespace FurtherTheory.OddTheory

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {κ κ' : Type*}

/-- The exterior algebra of two copies of a vector space. -/
abbrev Polyvector (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ :=
  ExteriorAlgebra ℂ (V × V)

/-- A vector of the first copy. -/
def fstVec : V →ₗ[ℂ] Polyvector V :=
  ExteriorAlgebra.ι ℂ ∘ₗ LinearMap.inl ℂ V V

/-- A vector of the second copy. -/
def sndVec : V →ₗ[ℂ] Polyvector V :=
  ExteriorAlgebra.ι ℂ ∘ₗ LinearMap.inr ℂ V V

/-- The product of two vectors commutes with everything. -/
theorem ι_mul_ι_mem_center (a b : V × V) :
    ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b ∈ Subalgebra.center ℂ (Polyvector V) := by
  have swap : ∀ a b : V × V, ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b =
      -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) := fun a b =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι c =>
    rw [← mul_assoc, swap c a, neg_mul, mul_assoc, swap c b, mul_neg, neg_neg, mul_assoc]
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

/-- The product of a vector of the first copy with one of the second. -/
def box : V →ₗ[ℂ] V →ₗ[ℂ] Subalgebra.center ℂ (Polyvector V) :=
  LinearMap.mk₂ ℂ (fun v w => ⟨fstVec v * sndVec w, ι_mul_ι_mem_center _ _⟩)
    (fun v v' w => Subtype.ext (by
      show fstVec (v + v') * sndVec w = fstVec v * sndVec w + fstVec v' * sndVec w
      rw [map_add, add_mul]))
    (fun c v w => Subtype.ext (by
      show fstVec (c • v) * sndVec w = c • (fstVec v * sndVec w)
      rw [map_smul, smul_mul_assoc]))
    (fun v w w' => Subtype.ext (by
      show fstVec v * sndVec (w + w') = fstVec v * sndVec w + fstVec v * sndVec w'
      rw [map_add, mul_add]))
    fun c v w => Subtype.ext (by
      show fstVec v * sndVec (c • w) = c • (fstVec v * sndVec w)
      rw [map_smul, mul_smul_comm])

theorem coe_box (v w : V) : (box v w : Polyvector V) = fstVec v * sndVec w :=
  rfl

theorem fstVec_mul_self (v : V) : fstVec v * fstVec v = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem sndVec_mul_self (v : V) : sndVec v * sndVec v = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Two pairs with the same first vector have product zero. -/
theorem box_mul_box_left (v w w' : V) : box v w * box v w' = 0 := by
  refine Subtype.ext ?_
  have h := Subalgebra.mem_center_iff.1 (box v w).2 (fstVec v)
  show (box v w : Polyvector V) * (box v w' : Polyvector V) = 0
  rw [coe_box v w', ← mul_assoc, ← h, coe_box, ← mul_assoc, fstVec_mul_self, zero_mul, zero_mul]

/-- Two pairs with the same second vector have product zero. -/
theorem box_mul_box_right (v v' w : V) : box v w * box v' w = 0 := by
  refine Subtype.ext ?_
  have h := Subalgebra.mem_center_iff.1 (box v' w).2 (sndVec w)
  show (box v w : Polyvector V) * (box v' w : Polyvector V) = 0
  rw [coe_box v w, mul_assoc, h, coe_box, mul_assoc, sndVec_mul_self, mul_zero, mul_zero]

section Alternating

variable {A : Type*} [CommRing A] [Algebra ℂ A] (B : V →ₗ[ℂ] V →ₗ[ℂ] A)
  (hB : ∀ v w w', B v w * B v w' = 0) [Fintype κ]

/-- The product of the values of a bilinear map, as an alternating map of its first arguments. -/
def prodAlternating (w : κ → V) : V [⋀^κ]→ₗ[ℂ] A :=
  { (MultilinearMap.mkPiAlgebra ℂ κ A).compLinearMap fun k => B.flip (w k) with
    map_eq_zero_of_eq' := fun v i j hv hij => by
      classical
      show ∏ k, B (v k) (w k) = 0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc, hv, hB, zero_mul] }

theorem prodAlternating_apply (w v : κ → V) :
    prodAlternating B hB w v = ∏ k, B (v k) (w k) :=
  rfl

include hB in
/-- A change of the first arguments by a matrix multiplies the product by the determinant. -/
theorem prod_sum_smul [DecidableEq κ] (w v : κ → V) (a : Matrix κ κ ℂ) :
    ∏ k, B (∑ j, a k j • v j) (w k) = a.det • ∏ k, B (v k) (w k) := by
  let f := (prodAlternating B hB w).compLinearMap (Fintype.linearCombination ℂ v)
  let g : (κ → ℂ) [⋀^κ]→ₗ[ℂ] A :=
    (LinearMap.toSpanSingleton ℂ A (∏ k, B (v k) (w k))).compAlternatingMap
      Matrix.detRowAlternating
  have h : f = g := by
    refine Module.Basis.ext_alternating (Pi.basisFun ℂ κ) fun σ hσ => ?_
    let τ : Equiv.Perm κ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
    change f (Pi.basisFun ℂ κ ∘ τ) = g (Pi.basisFun ℂ κ ∘ τ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    have h₁ : f (Pi.basisFun ℂ κ) = ∏ k, B (v k) (w k) := by
      show ∏ k, B (Fintype.linearCombination ℂ v (Pi.basisFun ℂ κ k)) (w k) = _
      simp [Fintype.linearCombination_apply, Pi.single_apply]
    have h₂ : g (Pi.basisFun ℂ κ) = (Pi.basisFun ℂ κ).det (Pi.basisFun ℂ κ) •
        ∏ k, B (v k) (w k) := by
      rw [Pi.basisFun_det]
      rfl
    rw [h₁, h₂, Module.Basis.det_self, one_smul]
  exact AlternatingMap.congr_fun h a

end Alternating

section Boxes

variable [Fintype κ] [Fintype κ']

/-- The product of the pairs of the vectors of a family. -/
def boxes (v : κ → V) : Subalgebra.center ℂ (Polyvector V) :=
  ∏ k, box (v k) (v k)

/-- A change of the vectors by a matrix multiplies the product by the square of the
determinant. -/
theorem boxes_sum_smul [DecidableEq κ] (v : κ → V) (a : Matrix κ κ ℂ) :
    boxes (fun k => ∑ j, a k j • v j) = a.det ^ 2 • boxes v := by
  rw [boxes, prod_sum_smul box box_mul_box_left]
  have h := prod_sum_smul box.flip (fun v w w' => by
    rw [LinearMap.flip_apply, LinearMap.flip_apply, box_mul_box_right]) v v a
  simp only [LinearMap.flip_apply] at h
  rw [h, smul_smul, ← sq, boxes]

/-- The product for a linearly dependent family is zero. -/
theorem boxes_eq_zero {v : κ → V} (hv : ¬ LinearIndependent ℂ v) : boxes v = 0 :=
  (prodAlternating box box_mul_box_left v).map_linearDependent v hv

theorem boxes_sumElim (v : κ → V) (w : κ' → V) :
    boxes (Sum.elim v w) = boxes v * boxes w :=
  Fintype.prod_sum_type _

theorem boxes_comp_equiv (e : κ' ≃ κ) (v : κ → V) : boxes (v ∘ e) = boxes v :=
  Equiv.prod_comp e fun k => box (v k) (v k)

theorem boxes_of_isEmpty [IsEmpty κ] (v : κ → V) : boxes v = 1 :=
  Finset.prod_of_isEmpty _

end Boxes

section Push

/-- The map of a linear map on polyvectors. -/
def push (f : V →ₗ[ℂ] W) : Polyvector V →ₐ[ℂ] Polyvector W :=
  ExteriorAlgebra.map (f.prodMap f)

theorem push_ι (f : V →ₗ[ℂ] W) (a : V × V) :
    push f (ExteriorAlgebra.ι ℂ a) = ExteriorAlgebra.ι ℂ (f a.1, f a.2) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem push_fstVec (f : V →ₗ[ℂ] W) (v : V) : push f (fstVec v) = fstVec (f v) :=
  (push_ι f _).trans (by simp [fstVec])

theorem push_sndVec (f : V →ₗ[ℂ] W) (v : V) : push f (sndVec v) = sndVec (f v) :=
  (push_ι f _).trans (by simp [sndVec])

theorem push_id (x : Polyvector V) : push LinearMap.id x = x := by
  rw [push, LinearMap.prodMap_id, ExteriorAlgebra.map_id]
  rfl

theorem push_push (g : W →ₗ[ℂ] U) (f : V →ₗ[ℂ] W) (x : Polyvector V) :
    push g (push f x) = push (g ∘ₗ f) x :=
  DFunLike.congr_fun (ExteriorAlgebra.map_comp_map _ _) x

theorem push_boxes [Fintype κ] (f : V →ₗ[ℂ] W) (v : κ → V) :
    push f (boxes v) = boxes (f ∘ v) := by
  classical
  suffices h : ∀ s : Finset κ, push f (∏ k ∈ s, box (v k) (v k) : Subalgebra.center ℂ _) =
      (∏ k ∈ s, box (f (v k)) (f (v k)) : Subalgebra.center ℂ _) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact map_one _
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, MulMemClass.coe_mul, map_mul, ih,
      MulMemClass.coe_mul, coe_box, map_mul, push_fstVec, push_sndVec, coe_box]

end Push

section Top

variable [Fintype κ] {v : κ → V}

/-- The vectors of the span of a family are killed by the product of its pairs. -/
theorem boxes_mul_ι {a : V × V} (h₁ : a.1 ∈ Submodule.span ℂ (Set.range v))
    (h₂ : a.2 ∈ Submodule.span ℂ (Set.range v)) :
    (boxes v : Polyvector V) * ExteriorAlgebra.ι ℂ a = 0 := by
  classical
  have key : ∀ f : V →ₗ[ℂ] Polyvector V, (∀ x, (box x x : Polyvector V) * f x = 0) →
      ∀ x ∈ Submodule.span ℂ (Set.range v), (boxes v : Polyvector V) * f x = 0 := by
    intro f hf x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [boxes, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm, MulMemClass.coe_mul,
        mul_assoc, hf, mul_zero]
    | zero => rw [map_zero, mul_zero]
    | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, mul_smul_comm, hx, smul_zero]
  have e : ExteriorAlgebra.ι ℂ a = fstVec a.1 + sndVec a.2 := by
    rw [fstVec, sndVec, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    simp
  have e₁ := key fstVec (fun x => by
    rw [← Subalgebra.mem_center_iff.1 (box x x).2 (fstVec x), coe_box, ← mul_assoc,
      fstVec_mul_self, zero_mul]) _ h₁
  have e₂ := key sndVec (fun x => by rw [coe_box, mul_assoc, sndVec_mul_self, mul_zero]) _ h₂
  rw [e, mul_add, e₁, e₂, add_zero]

/-- After multiplication with the product of the pairs of a family, maps may be changed by its
span. -/
theorem boxes_mul_push {f g : W →ₗ[ℂ] V}
    (h : ∀ x, f x - g x ∈ Submodule.span ℂ (Set.range v)) (x : Polyvector W) :
    (boxes v : Polyvector V) * push f x = (boxes v : Polyvector V) * push g x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, mul_add, mul_add, hx, hy]
  | ι_mul x a hx =>
    have hc := fun y => Subalgebra.mem_center_iff.1 (boxes v).2 y
    have e : (boxes v : Polyvector V) * push f (ExteriorAlgebra.ι ℂ a) =
        (boxes v : Polyvector V) * push g (ExteriorAlgebra.ι ℂ a) := by
      rw [← sub_eq_zero, ← mul_sub, push_ι, push_ι, ← map_sub]
      exact boxes_mul_ι (h a.1) (h a.2)
    change _ * push f (ExteriorAlgebra.ι ℂ a * x) = _ * push g (ExteriorAlgebra.ι ℂ a * x)
    rw [map_mul, map_mul, ← mul_assoc, e, ← hc, mul_assoc, hx, ← mul_assoc, hc, mul_assoc]

end Top

section Contraction

open CliffordAlgebra (contractLeft involute)

/-- Contraction by a functional is a derivation up to sign. -/
theorem contractLeft_mul (d : Dual ℂ (V × V)) (x y : Polyvector V) :
    contractLeft d (x * y) = contractLeft d x * y + involute x * contractLeft d y := by
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_algebraMap,
      zero_mul, zero_add, AlgHom.commutes]
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul]
    abel
  | ι_mul a v ha =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, ha, CliffordAlgebra.contractLeft_ι_mul,
      map_mul, CliffordAlgebra.involute_ι, sub_mul, smul_mul_assoc, mul_add, neg_mul, neg_mul,
      mul_assoc, mul_assoc]
    abel

theorem contractLeft_involute (d : Dual ℂ (V × V)) (x : Polyvector V) :
    contractLeft d (involute x) = -involute (contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero, neg_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  | ι_mul a v ha =>
    rw [map_mul, CliffordAlgebra.involute_ι, neg_mul, map_neg, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, ha, map_sub, map_smul, map_mul,
      CliffordAlgebra.involute_ι, mul_neg, neg_mul]

theorem contractLeft_push (f : V →ₗ[ℂ] W) (d : Dual ℂ (W × W)) (x : Polyvector V) :
    contractLeft d (push f x) = push f (contractLeft (d ∘ₗ f.prodMap f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | ι_mul a v ha =>
    have h : push f (CliffordAlgebra.ι 0 v) = CliffordAlgebra.ι 0 (f.prodMap f v) := push_ι f v
    rw [map_mul, h, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, ha,
      map_sub, map_smul, map_mul, h]
    rfl

/-- The products of pairs of functionals act on polyvectors by contraction. -/
def contract : Subalgebra.center ℂ (Polyvector (Dual ℂ V)) →ₐ[ℂ] Module.End ℂ (Polyvector V) :=
  (ExteriorAlgebra.lift ℂ ⟨contractLeft ∘ₗ
    (LinearMap.snd ℂ V V).dualMap.coprod (LinearMap.fst ℂ V V).dualMap, fun _ =>
      LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft _ x⟩).comp
    (Subalgebra.val _)

theorem contract_box (d d' : Dual ℂ V) (x : Polyvector V) :
    contract (box d d') x =
      contractLeft (d ∘ₗ LinearMap.snd ℂ V V) (contractLeft (d' ∘ₗ LinearMap.fst ℂ V V) x) := by
  rw [contract, AlgHom.comp_apply, Subalgebra.val_apply, coe_box, map_mul, Module.End.mul_apply,
    fstVec, sndVec, LinearMap.comp_apply, LinearMap.comp_apply, ExteriorAlgebra.lift_ι_apply,
    ExteriorAlgebra.lift_ι_apply]
  simp [LinearMap.dualMap_def]
  rfl

/-- The polyvectors that a functional contracts to zero, in both copies. -/
def flat (d : Dual ℂ V) : Subalgebra ℂ (Polyvector V) where
  carrier := {x | contractLeft (d ∘ₗ LinearMap.fst ℂ V V) x = 0 ∧
    contractLeft (d ∘ₗ LinearMap.snd ℂ V V) x = 0}
  mul_mem' := fun ha hb => by
    constructor
    · rw [contractLeft_mul, ha.1, hb.1, zero_mul, mul_zero, add_zero]
    · rw [contractLeft_mul, ha.2, hb.2, zero_mul, mul_zero, add_zero]
  add_mem' := fun ha hb => by
    constructor
    · rw [map_add, ha.1, hb.1, add_zero]
    · rw [map_add, ha.2, hb.2, add_zero]
  algebraMap_mem' r := ⟨CliffordAlgebra.contractLeft_algebraMap _ _ _,
    CliffordAlgebra.contractLeft_algebraMap _ _ _⟩

theorem push_mem_flat {f : V →ₗ[ℂ] W} {d : Dual ℂ W} (h : d ∘ₗ f = 0) (x : Polyvector V) :
    push f x ∈ flat d := by
  have h₁ : (d ∘ₗ LinearMap.fst ℂ W W) ∘ₗ f.prodMap f = 0 :=
    LinearMap.ext fun v => LinearMap.congr_fun h v.1
  have h₂ : (d ∘ₗ LinearMap.snd ℂ W W) ∘ₗ f.prodMap f = 0 :=
    LinearMap.ext fun v => LinearMap.congr_fun h v.2
  constructor
  · rw [contractLeft_push, h₁, map_zero, LinearMap.zero_apply, map_zero]
  · rw [contractLeft_push, h₂, map_zero, LinearMap.zero_apply, map_zero]

theorem fstVec_mem_flat {d : Dual ℂ V} {v : V} (h : d v = 0) : fstVec v ∈ flat d :=
  ⟨(CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp [h]),
    (CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp)⟩

theorem sndVec_mem_flat {d : Dual ℂ V} {v : V} (h : d v = 0) : sndVec v ∈ flat d :=
  ⟨(CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp),
    (CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp [h])⟩

theorem box_mem_flat {d : Dual ℂ V} {v : V} (h : d v = 0) : (box v v : Polyvector V) ∈ flat d :=
  mul_mem (fstVec_mem_flat h) (sndVec_mem_flat h)

section Boxes

variable [Fintype κ]

/-- Contraction commutes with the map of a linear map. -/
theorem contract_push (f : V →ₗ[ℂ] W) (d : κ → Dual ℂ W) (x : Polyvector V) :
    contract (boxes d) (push f x) = push f (contract (boxes fun k => d k ∘ₗ f) x) := by
  classical
  suffices H : ∀ s : Finset κ, ∀ x, contract (∏ k ∈ s, box (d k) (d k)) (push f x) =
      push f (contract (∏ k ∈ s, box (d k ∘ₗ f) (d k ∘ₗ f)) x) from H Finset.univ x
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x
    rw [Finset.prod_empty, Finset.prod_empty, map_one, map_one, Module.End.one_apply,
      Module.End.one_apply]
  | insert k s hk ih =>
    intro x
    rw [Finset.prod_insert hk, Finset.prod_insert hk, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, ih, contract_box, contractLeft_push, contractLeft_push, contract_box]
    rfl

/-- Factors on the right that are contracted to zero pass. -/
theorem contract_boxes_mul (d : κ → Dual ℂ V) (x : Polyvector V) {y : Polyvector V}
    (hy : ∀ k, y ∈ flat (d k)) : contract (boxes d) (x * y) = contract (boxes d) x * y := by
  revert x
  refine Finset.prod_induction _ (fun D => ∀ x, contract D (x * y) = contract D x * y)
    (fun a b ha hb x => ?_) (fun x => ?_) fun k _ x => ?_
  · rw [map_mul (contract (V := V)), Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  · rw [map_one, Module.End.one_apply, Module.End.one_apply]
  · rw [contract_box, contract_box, contractLeft_mul, (hy k).1, mul_zero, add_zero,
      contractLeft_mul, (hy k).2, mul_zero, add_zero]

/-- Factors on the left that are contracted to zero pass. -/
theorem contract_boxes_mul_left (d : κ → Dual ℂ V) {x : Polyvector V} (y : Polyvector V)
    (hx : ∀ k, x ∈ flat (d k)) : contract (boxes d) (x * y) = x * contract (boxes d) y := by
  revert y
  refine Finset.prod_induction _ (fun D => ∀ y, contract D (x * y) = x * contract D y)
    (fun a b ha hb y => ?_) (fun y => ?_) fun k _ y => ?_
  · rw [map_mul (contract (V := V)), Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  · rw [map_one, Module.End.one_apply, Module.End.one_apply]
  · rw [contract_box, contract_box, contractLeft_mul, (hx k).1, zero_mul, zero_add,
      contractLeft_mul, contractLeft_involute, (hx k).2, map_zero, neg_zero, zero_mul, zero_add,
      CliffordAlgebra.involute_involute]

theorem contract_box_box_mul {d : Dual ℂ V} {c : V} (h : d c = 1) {y : Polyvector V}
    (hy : y ∈ flat d) : contract (box d d) ((box c c : Polyvector V) * y) = y := by
  have h₁ : contractLeft (d ∘ₗ LinearMap.fst ℂ V V) (fstVec c * sndVec c) = sndVec c := by
    refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
    have e : contractLeft (d ∘ₗ LinearMap.fst ℂ V V) (sndVec c) = 0 :=
      (CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp)
    rw [e, mul_zero, sub_zero]
    simp [h]
  have h₂ : contractLeft (d ∘ₗ LinearMap.snd ℂ V V) (sndVec c) = 1 :=
    (CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp [h])
  rw [contract_box, contractLeft_mul, hy.1, mul_zero, add_zero, contractLeft_mul, hy.2, mul_zero,
    add_zero, coe_box, h₁, h₂, one_mul]

/-- Contraction by the pairs of dual vectors removes the pairs of a family. -/
theorem contract_boxes_boxes_mul (d : κ → Dual ℂ V) (c : κ → V)
    (h : ∀ i, d i (c i) = 1) (h' : ∀ i j, i ≠ j → d i (c j) = 0) {y : Polyvector V}
    (hy : ∀ k, y ∈ flat (d k)) : contract (boxes d) ((boxes c : Polyvector V) * y) = y := by
  classical
  suffices H : ∀ s : Finset κ, contract (∏ k ∈ s, box (d k) (d k))
      (((∏ k ∈ s, box (c k) (c k) : Subalgebra.center ℂ (Polyvector V)) : Polyvector V) * y) = y
    from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, OneMemClass.coe_one, map_one,
      one_mul, Module.End.one_apply]
  | insert k s hk ih =>
    have hz : (((∏ k ∈ s, box (c k) (c k) : Subalgebra.center ℂ (Polyvector V)) : Polyvector V) *
        y) ∈ flat (d k) := by
      refine mul_mem ?_ (hy k)
      suffices H : ∀ t ⊆ s, ((∏ k ∈ t, box (c k) (c k) : Subalgebra.center ℂ (Polyvector V)) :
          Polyvector V) ∈ flat (d k) from H s subset_rfl
      intro t
      induction t using Finset.induction_on with
      | empty => exact fun _ => one_mem _
      | insert j t hj ih' =>
        intro ht
        rw [Finset.insert_subset_iff] at ht
        rw [Finset.prod_insert hj, MulMemClass.coe_mul]
        exact mul_mem (box_mem_flat (h' k j fun e => hk (e ▸ ht.1))) (ih' ht.2)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, mul_comm (box (d k) (d k)),
      MulMemClass.coe_mul, map_mul (contract (V := V)), Module.End.mul_apply, mul_assoc,
      contract_box_box_mul (h k) hz, ih]

end Boxes

end Contraction

end FurtherTheory.OddTheory

end
