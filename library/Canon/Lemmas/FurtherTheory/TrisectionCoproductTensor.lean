/-
The trisection contraction as a contraction of coproduct tensors.
-/
import Canon.Lemmas.HandleCalculus.CCC.BracketBasis
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Trisection.Code
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The trisection bracket from coproduct tensors without input

For a basis of a finite-dimensional Hopf algebra and a list of indices, the coproduct tensor
without input is the trace of the loop of coproduct nodes, one for each index, each of which
sends out the coordinate form of its index.  The bracket of a trisection datum is the
contraction of one such tensor for each curve with the pairings at the crossings, an antipode
being put before the first colour of a pair at a crossing of sign `-1`.

## Main results

* `FurtherTheory.TrisectionCoproduct.coproductTensor_eq_prod_regularElement`: the tensor is the
  iterated coproduct of the cotrace in coordinates; `coproductTensor_append_comm` is its cyclic
  symmetry.
* `FurtherTheory.TrisectionCoproduct.contraction_eq_place_sum`: the contraction with any three
  elements as a sum over one index for each place.
* `FurtherTheory.TrisectionCoproduct.bracket_eq_procedure`: the bracket, and so the contraction
  at the cotraces, is that sum for the tensors without input.
* `FurtherTheory.TrisectionCoproduct.coproductTensor_monoidAlgebra`,
  `FurtherTheory.TrisectionCoproduct.prod_eval_regularElement`: the tensors of a group algebra
  and of its dual; `bracket_commutatorCode`: with their evaluation the bracket of a datum whose
  word is a commutator counts the commuting pairs of the group.
-/

open Coalgebra WithConv Module

noncomputable section

namespace FurtherTheory.TrisectionCoproduct

section Tensor

variable {k H ι : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The entry at the indices `l` of the coproduct tensor without input: the trace of the loop of
coproduct nodes whose open legs are read by the coordinate forms, in the order of `l`. -/
def coproductTensor (b : Basis ι k H) (l : List ι) : k :=
  LinearMap.trace k H ((l.map fun i => Hopf.evalLeft (b.coord i)).reverse.prod)

/-- Reading one leg by a convolution product is reading two legs one after the other. -/
theorem evalLeft_convMul (φ ψ : WithConv (H →ₗ[k] k)) :
    Hopf.evalLeft (φ * ψ).ofConv = Hopf.evalLeft ψ.ofConv ∘ₗ Hopf.evalLeft φ.ofConv := by
  rw [Hopf.evalLeft_comp_evalLeft]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  rw [LinearMap.convMul_apply, LinearMap.comp_apply, Hopf.evalLeft_apply]
  induction comul (R := k) x with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Reading legs by a list of forms is the composite of the single readings, the first form
first. -/
theorem evalLeft_list_prod {X : Type*} (φ : X → H →ₗ[k] k) (l : List X) :
    Hopf.evalLeft (l.map fun x => toConv (φ x)).prod.ofConv =
      (l.map fun x => Hopf.evalLeft (φ x)).reverse.prod := by
  induction l with
  | nil =>
    have h : (1 : WithConv (H →ₗ[k] k)).ofConv = counit := by
      ext x; simp [LinearMap.convOne_def]
    simp [h, Hopf.evalLeft_counit, Module.End.one_eq_id]
  | cons x l ih =>
    simp [evalLeft_convMul, ih, List.prod_append, Module.End.mul_eq_comp]

/-- The tensor does not change when the indices are permuted cyclically. -/
theorem coproductTensor_append_comm (b : Basis ι k H) (l l' : List ι) :
    coproductTensor b (l ++ l') = coproductTensor b (l' ++ l) := by
  simp only [coproductTensor, List.map_append, List.reverse_append, List.prod_append]
  exact LinearMap.trace_mul_comm k _ _

/-- The tensor without input is the iterated coproduct of the cotrace, read by the coordinate
forms. -/
theorem coproductTensor_eq_prod_regularElement [FiniteDimensional k H] (b : Basis ι k H)
    (l : List ι) :
    (l.map fun i => toConv (b.coord i)).prod (Hopf.regularElement k H) = coproductTensor b l := by
  rw [coproductTensor, ← evalLeft_list_prod]
  exact Hopf.apply_regularElement _

end Tensor

section Contraction

open HandleCalculus

open Trisection (Code)

open Trisection.Code (signMap)

variable {k : Type*} [Field k]

/-- The value of a family of curves, when the forms at the places of the second kind are
expanded in coordinates. -/
theorem curves_expand_right {H ι X Y : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
    [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (b : Basis ι k H)
    {g : ℕ} (L : Fin g → List (X ⊕ Y))
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ p, p ∈ (List.ofFn L).flatten) (Λ : H) (u : X → ι)
    (w : Y → Dual k H) :
    ∏ i, ((L i).map (Sum.elim (fun x => toConv (b.coord (u x)))
        fun y => toConv (w y))).prod Λ =
      ∑ v : Y → ι, (∏ y, w y (b (v y))) *
        ∏ i, ((L i).map fun p => toConv (b.coord (Sum.elim u v p))).prod Λ := by
  classical
  have h := Kuperberg.multilinear_dual_eq_sum_apply b
    ((curvesForm L hL Λ).currySum fun x => b.coord (u x)) w
  simp only [MultilinearMap.currySum_apply', curvesForm_apply] at h
  calc _ = ∏ i, ((L i).map fun p => toConv (Sum.elim (fun x => b.coord (u x)) w p)).prod Λ :=
        Finset.prod_congr rfl fun i _ => by
          rw [List.map_congr_left]; rintro (x | y) _ <;> rfl
    _ = _ := h.trans (Finset.sum_congr rfl fun v _ => congrArg _
        (Finset.prod_congr rfl fun i _ => by
          rw [List.map_congr_left]; rintro (x | y) _ <;> rfl))

/-- The value of a family of curves, when the forms at the places of the first kind are
expanded in coordinates. -/
theorem curves_expand_left {H ι X Y : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
    [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (b : Basis ι k H)
    {g : ℕ} (L : Fin g → List (X ⊕ Y))
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ p, p ∈ (List.ofFn L).flatten) (Λ : H)
    (u : X → Dual k H) (w : Y → ι) :
    ∏ i, ((L i).map (Sum.elim (fun x => toConv (u x))
        fun y => toConv (b.coord (w y)))).prod Λ =
      ∑ v : X → ι, (∏ x, u x (b (v x))) *
        ∏ i, ((L i).map fun p => toConv (b.coord (Sum.elim v w p))).prod Λ := by
  classical
  have hL' : (List.ofFn fun i => (L i).map Sum.swap).flatten.Nodup ∧
      ∀ p, p ∈ (List.ofFn fun i => (L i).map Sum.swap).flatten := by
    rw [show (List.ofFn fun i => (L i).map Sum.swap) = (List.ofFn L).map (List.map Sum.swap) from
      List.map_ofFn.symm, ← List.map_flatten]
    exact ⟨hL.1.map (fun p q h => by simpa using congrArg Sum.swap h),
      fun p => List.mem_map.2 ⟨p.swap, hL.2 _, Sum.swap_swap p⟩⟩
  have h := curves_expand_right b (fun i => (L i).map Sum.swap) hL' Λ w u
  simp only [List.map_map] at h
  convert h using 1
  · exact Finset.prod_congr rfl fun i _ => by
      rw [List.map_congr_left]; rintro (x | y) _ <;> rfl
  · exact Finset.sum_congr rfl fun v _ => congrArg _ (Finset.prod_congr rfl fun i _ => by
      rw [List.map_congr_left]; rintro (x | y) _ <;> rfl)

variable {A B C : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) {g : ℕ}

/-- The sum over one index for each place of the tensors `TA`, `TB`, `TC` of the curves times
the pairing at each crossing, the antipode being put before the first colour of its pair when
the sign is `-1`. -/
def placeSum (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]
    (bA : Basis ιA k A) (bB : Basis ιB k B) (bC : Basis ιC k C)
    (TA : List ιA → k) (TB : List ιB → k) (TC : List ιC → k) : k :=
  ∑ iA : Fin D.numAB ⊕ Fin D.numCA → ιA, ∑ iB : Fin D.numAB ⊕ Fin D.numBC → ιB,
    ∑ iC : Fin D.numBC ⊕ Fin D.numCA → ιC,
      (∏ i, TA ((D.curveA i).map iA)) * (∏ i, TB ((D.curveB i).map iB)) *
        (∏ i, TC ((D.curveC i).map iC)) *
        ((∏ x, P (signMap k (D.signAB x) (bA (iA (Sum.inl x)))) (bB (iB (Sum.inl x)))) *
          (∏ y, Q (signMap k (D.signBC y) (bB (iB (Sum.inr y)))) (bC (iC (Sum.inl y)))) *
          ∏ z, R (signMap k (D.signCA z) (bC (iC (Sum.inr z)))) (bA (iA (Sum.inr z))))

/-- The contraction is the sum over one index for each place, the tensor of a curve being the
iterated coproduct of its element in coordinates. -/
theorem contraction_eq_place_sum (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιC] (bA : Basis ιA k A) (bB : Basis ιB k B) (bC : Basis ιC k C)
    (ΛA : A) (ΛB : B) (ΛC : C) :
    D.stateSum P Q R ΛA ΛB ΛC = placeSum P Q R D bA bB bC
      (fun l => (l.map fun i => toConv (bA.coord i)).prod ΛA)
      (fun l => (l.map fun i => toConv (bB.coord i)).prod ΛB)
      (fun l => (l.map fun i => toConv (bC.coord i)).prod ΛC) := by
  classical
  rw [HandleCalculus.contraction_eq_sum_basis P Q R ΛA ΛB ΛC D bA bB bC]
  simp only [curves_expand_right bA D.curveA D.curveA_once ΛA,
    curves_expand_left bB D.curveB D.curveB_once ΛB,
    curves_expand_left bC D.curveC D.curveC_once ΛC, placeSum, List.map_map,
    Function.comp_def, Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : ((Fin D.numAB → ιA) × (Fin D.numBC → ιB) × (Fin D.numCA → ιC) × (Fin D.numBC → ιC) ×
      (Fin D.numAB → ιB) × (Fin D.numCA → ιA)) ≃
      (Fin D.numAB ⊕ Fin D.numCA → ιA) × (Fin D.numAB ⊕ Fin D.numBC → ιB) ×
        (Fin D.numBC ⊕ Fin D.numCA → ιC) :=
    { toFun := fun p => (Sum.elim p.1 p.2.2.2.2.2, Sum.elim p.2.2.2.2.1 p.2.1,
        Sum.elim p.2.2.2.1 p.2.2.1)
      invFun := fun q => (q.1 ∘ Sum.inl, q.2.1 ∘ Sum.inr, q.2.2 ∘ Sum.inr, q.2.2 ∘ Sum.inl,
        q.2.1 ∘ Sum.inl, q.1 ∘ Sum.inr)
      left_inv := fun p => rfl
      right_inv := fun q => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext p <;> cases p <;> rfl }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have he : e p = (Sum.elim p.1 p.2.2.2.2.2, Sum.elim p.2.2.2.2.1 p.2.1,
      Sum.elim p.2.2.2.1 p.2.2.1) := rfl
  rw [he]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- The bracket is the contraction of one coproduct tensor without input for each curve by the
pairings at the crossings; no element of the algebras is chosen. -/
theorem bracket_eq_procedure (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιC] (bA : Basis ιA k A) (bB : Basis ιB k B) (bC : Basis ιC k C) :
    D.stateSum P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
        (Hopf.regularElement k C) =
      placeSum P Q R D bA bB bC (coproductTensor bA) (coproductTensor bB) (coproductTensor bC) ∧
    D.bracket P Q R =
      placeSum P Q R D bA bB bC (coproductTensor bA) (coproductTensor bB) (coproductTensor bC) := by
  have h : D.stateSum P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) = placeSum P Q R D bA bB bC (coproductTensor bA)
        (coproductTensor bB) (coproductTensor bC) := by
    simp only [contraction_eq_place_sum P Q R D bA bB bC, coproductTensor_eq_prod_regularElement]
  exact ⟨h, h⟩

end Contraction

section Groups

variable {k G : Type*} [Field k] [Group G] [Fintype G]

/-- The tensor of a group algebra at a list of group elements counts the elements to which all
of them are equal. -/
theorem coproductTensor_monoidAlgebra [DecidableEq G] (l : List G) :
    coproductTensor (MonoidAlgebra.basis G k) l =
      ((Finset.univ.filter fun g : G => ∀ a ∈ l, a = g).card : k) := by
  classical
  have h : ∀ g : G, (l.map fun a => Hopf.evalLeft ((MonoidAlgebra.basis G k).coord a)).reverse.prod
      (MonoidAlgebra.single g 1) =
        (if ∀ a ∈ l, a = g then (1 : k) else 0) • MonoidAlgebra.single g 1 := fun g => by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : Hopf.evalLeft ((MonoidAlgebra.basis G k).coord a) (MonoidAlgebra.single g 1) =
          (if a = g then (1 : k) else 0) • MonoidAlgebra.single g 1 := by
        rw [Hopf.evalLeft_apply,
          (MonoidAlgebra.isGroupLikeElem_single_one (R := k) g).comul_eq_tmul_self,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Basis.coord_apply,
          ← MonoidAlgebra.basis_apply k g, Basis.repr_self, Finsupp.single_apply]
        simp [eq_comm]
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Module.End.mul_apply, ha, map_smul, ih, smul_smul, List.forall_mem_cons]
      by_cases h₁ : a = g <;> by_cases h₂ : ∀ a ∈ l, a = g <;>
        simp only [h₁, h₂, and_false, if_true, if_false] <;> simp
  rw [coproductTensor, LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, h, map_smul]
  simp only [← MonoidAlgebra.basis_apply, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact Finset.sum_boole _ _

/-- The tensor of the dual of a group algebra at evaluations at group elements is the order of
the group when their product in the order of the list is `1`, and zero otherwise. -/
theorem prod_eval_regularElement [DecidableEq G] (l : List G) :
    (l.map fun g => toConv (Hopf.Dual.eval k (MonoidAlgebra k G)
        (MonoidAlgebra.single g 1))).prod
          (Hopf.regularElement k (Hopf.Dual k (MonoidAlgebra k G))) =
      if l.prod = 1 then (Fintype.card G : k) else 0 := by
  classical
  have hl : (l.map fun g => toConv (Hopf.Dual.eval k (MonoidAlgebra k G)
      (MonoidAlgebra.single g 1))).prod =
        toConv (Hopf.Dual.eval k (MonoidAlgebra k G) (MonoidAlgebra.single l.prod 1)) := by
    induction l with
    | nil => exact (Hopf.Dual.toConv_eval_one k (MonoidAlgebra k G)).symm
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih, Hopf.Dual.toConv_eval_mul, List.prod_cons,
        MonoidAlgebra.single_mul_single, one_mul]
  rw [hl]
  set x : MonoidAlgebra k G := MonoidAlgebra.single l.prod 1 with hx
  have e : Hopf.evalLeft (Hopf.Dual.eval k (MonoidAlgebra k G) x) =
      (Hopf.Dual.linearEquiv k (MonoidAlgebra k G)).symm.conj
        (Module.Dual.transpose (LinearMap.mulLeft k x)) := by
    refine LinearMap.ext fun f => WithConv.ofConv_injective (LinearMap.ext fun y => ?_)
    rw [Hopf.evalLeft_apply]
    exact (Hopf.Dual.lid_rTensor_eval_apply k _ _ x y).trans
      (Hopf.Dual.dualDistrib_comul_tmul k _ f x y)
  refine (Hopf.apply_regularElement _).trans ?_
  rw [e, LinearMap.trace_conj', LinearMap.trace_transpose',
    LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hx,
    MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, mul_one]
  simp only [← MonoidAlgebra.basis_apply, Basis.repr_self, Finsupp.single_apply, mul_eq_right]
  split_ifs with hp <;> simp

/-- A datum of genus two with four crossings, all of the first two colours: each `α`-curve has
two crossings of opposite signs, and along the first `β`-curve they read as a commutator. -/
def commutatorCode : Trisection.Code 2 where
  numAB := 4
  numBC := 0
  numCA := 0
  curveA := ![[Sum.inl 0, Sum.inl 1], [Sum.inl 2, Sum.inl 3]]
  curveB := ![[Sum.inl 0, Sum.inl 2, Sum.inl 1, Sum.inl 3], []]
  curveC := fun _ => []
  signAB := ![1, -1, 1, -1]
  signBC := Fin.elim0
  signCA := Fin.elim0
  curveA_once := ⟨by decide, by
    rintro (x | x)
    · fin_cases x <;> simp [List.ofFn_succ]
    · exact x.elim0⟩
  curveB_once := ⟨by decide, by
    rintro (x | x)
    · fin_cases x <;> simp [List.ofFn_succ]
    · exact x.elim0⟩
  curveC_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩

/-- For a group algebra, its dual and their evaluation, the bracket of the commutator datum is
`|G| ^ 2 * (dim C) ^ 2` times the number of commuting pairs of `G`, for any third algebra `C`
and any pairings with it. -/
theorem bracket_commutatorCode [DecidableEq G] {C : Type*} [Ring C] [HopfAlgebra k C]
    [FiniteDimensional k C] (Q : Hopf.Dual k (MonoidAlgebra k G) →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] MonoidAlgebra k G →ₗ[k] k) :
    commutatorCode.bracket (Hopf.Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap.flip Q R =
      (Fintype.card G : k) ^ 2 * (Module.finrank k C : k) ^ 2 *
        ((Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card : k) := by
  classical
  have hC : counit (R := k) (Hopf.regularElement k C) = (Module.finrank k C : k) := by
    rw [Hopf.apply_regularElement, Hopf.evalLeft_counit, LinearMap.trace_id]
  have hA : ∀ u v : G, (toConv ((MonoidAlgebra.basis G k).coord u) *
      toConv ((MonoidAlgebra.basis G k).coord v)) (Hopf.regularElement k (MonoidAlgebra k G)) =
        if u = v then 1 else 0 := fun u v => by
    have h := coproductTensor_eq_prod_regularElement (MonoidAlgebra.basis G k) [u, v]
    simp only [coproductTensor_monoidAlgebra, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at h
    rw [h]
    by_cases e : u = v
    · subst e
      rw [if_pos rfl]
      simp [Finset.filter_eq]
    · rw [if_neg e, Finset.filter_eq_empty_iff.2 fun x _ hx =>
        e ((hx u (by simp)).trans (hx v (by simp)).symm)]
      simp
  have hB : ∀ l : List G, (l.map fun x => toConv
      ((Hopf.Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap.flip
        (MonoidAlgebra.single x 1))).prod
          (Hopf.regularElement k (Hopf.Dual k (MonoidAlgebra k G))) =
        if l.prod = 1 then (Fintype.card G : k) else 0 := prod_eval_regularElement
  have hB0 : (1 : WithConv (Hopf.Dual k (MonoidAlgebra k G) →ₗ[k] k))
      (Hopf.regularElement k (Hopf.Dual k (MonoidAlgebra k G))) = (Fintype.card G : k) := by
    simpa using hB []
  have hC0 : (1 : WithConv (C →ₗ[k] k)) (Hopf.regularElement k C) = (Module.finrank k C : k) := by
    rw [← hC]
    simp [LinearMap.convOne_def]
  have hB4 : ∀ x y z w : G, _ := fun x y z w => hB [x, y, z, w]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hB4
  refine (HandleCalculus.contraction_eq_sum_basis _ Q R _ _ _ commutatorCode
    (MonoidAlgebra.basis G k) (Module.finBasis k (Hopf.Dual k (MonoidAlgebra k G)))
    (Module.finBasis k C)).trans ?_
  change ∑ _a : Fin 4 → G, ∑ _b : Fin 0 → Fin _, ∑ _c : Fin 0 → Fin _, _ = _
  simp only [Fintype.sum_unique]
  simp only [commutatorCode, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [Trisection.Code.signMap, Matrix.cons_val, if_true, hne, if_false, LinearMap.id_coe,
    id_eq, MonoidAlgebra.basis_apply, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
    hA, hB0, hB4, hC0]
  let e : (Fin 4 → G) ≃ G × G × G × G :=
    { toFun := fun a => (a 0, a 1, a 2, a 3)
      invFun := fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun q => rfl }
  refine (e.symm.sum_comp _).symm.trans ?_
  have he : ∀ x y z w : G, e.symm (x, y, z, w) = ![x, y, z, w] := fun _ _ _ _ => rfl
  simp only [Fintype.sum_prod_type, he, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  have hs : ∀ (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (v : k),
      (if p then if q then if r then v else 0 else 0 else 0) =
        if r then if q then if p then v else 0 else 0 else 0 := fun p q r _ _ _ v => by
    split_ifs <;> rfl
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ => hs _ _ _ _).trans ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have hc : ∀ u v : G, (u * (v * (u⁻¹ * v⁻¹)) = 1) ↔ u * v = v * u := fun u v => by
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  simp only [hc]
  rw [← Finset.sum_boole, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

end Groups

end FurtherTheory.TrisectionCoproduct
