import Canon.Lemmas.BorderedKnot.Duality.DD.Push
import Canon.Published2.DDBimodule
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Bimodules with short operations on a type DD structure

The proofs on the duality of slices form the matrix of a box tensor product by a formula with three
terms, `BorderedKnot.DD.pushMatrix`. It has an entry for any two pairs of generators, it uses the
operations with at most two inputs, and an operation without input puts out a given element `idle`
in the second algebra. The official matrix `Published2.DDBimodule.boxMatrix` has entries for the
pairs of generators with the same state in the middle, it uses all operations, and an operation
without input puts out the idempotent of the generator.

## Main results

* `Published2.Links.BorderedKnot.boxMatrix_eq_pushMatrix`: the two matrices determine each other,
  the matrix of the proofs for all data, at any two pairs of generators and for every `idle`.
* `Published2.Links.BorderedKnot.boxMatrix_eq_mul_pushMatrix_iff`: the official matrix comes from
  that of the proofs exactly when no operation has more than two inputs.
-/

open BorderedKnot SliceAlgebra DD
open scoped TensorProduct

namespace Published2.Links.BorderedKnot

open DDBimodule

variable {m₂ k₂ m₁ k₁ m k : ℕ} {S₂ S₁ S : Finset ℕ}

/-- The coefficient of a basis element in a pure tensor of a basis element. -/
theorem coefficient_basisElem_tmul [DecidableEq (PureElement m₁ k₁ S₁)] (a b : PureElement m₁ k₁ S₁)
    (c : SliceAlgebra m k S) : coefficient b (basisElem a ⊗ₜ c) = if a = b then c else 0 := by
  rw [coefficient, TensorProduct.lift.tmul, extend_basisElem]
  split_ifs <;> rfl

/-- An element of the tensor product is the sum of its coefficients. -/
theorem exists_sum_coefficient (t : SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S) :
    ∃ P : Finset (PureElement m₁ k₁ S₁), (∀ b ∉ P, coefficient b t = 0) ∧
      ∑ b ∈ P, basisElem b ⊗ₜ coefficient b t = t := by
  classical
  let B : Module.Basis (PureElement m₁ k₁ S₁) (ZMod 2) (SliceAlgebra m₁ k₁ S₁) :=
    .ofRepr (LinearEquiv.refl (ZMod 2) (PureElement m₁ k₁ S₁ →₀ ZMod 2))
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := SliceAlgebra m k S) B
  have he (b) : coefficient b t = e t b :=
    LinearMap.congr_fun (g := Finsupp.lapply b ∘ₗ e.toLinearMap)
      (TensorProduct.ext (ext_basisElem fun a => LinearMap.ext fun c => by
        refine Eq.trans ?_ (TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply B _ c b).symm
        refine (coefficient_basisElem_tmul a b c).trans ?_
        show _ = (Finsupp.single a (1 : ZMod 2)) b • c
        rw [Finsupp.single_apply]
        split_ifs <;> simp)) t
  refine ⟨(e t).support, fun b hb => ?_, ?_⟩
  · rw [he, Finsupp.notMem_support_iff.1 hb]
  · simp only [he]
    exact (TensorProduct.equivFinsuppOfBasisLeft_symm_apply B (e t)).symm.trans
      (e.symm_apply_apply t)

/-- A sum over the lists of at most two letters of a finite set. -/
theorem finsum_list_eq {α V : Type*} [AddCommMonoid V] (F : List α → V) (P : Finset α)
    (hF : ∀ l, F l ≠ 0 → l.length ≤ 2 ∧ ∀ b ∈ l, b ∈ P) :
    ∑ᶠ l, F l = F [] + ∑ b ∈ P, F [b] + ∑ a ∈ P, ∑ b ∈ P, F [a, b] := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := insert [] (P.image (fun b => [b]) ∪
      (P ×ˢ P).image fun p => [p.1, p.2])) F fun l hl => ?_, Finset.sum_insert (by simp),
    Finset.sum_union (Finset.disjoint_left.2 (by simp)), Finset.sum_image (by simp),
    Finset.sum_image (by simp), Finset.sum_product, add_assoc]
  obtain ⟨h1, h2⟩ := hF l hl
  match l with
  | [] => simp
  | [b] => simpa using h2
  | [a, b] => simpa using h2
  | _ :: _ :: _ :: _ => simp at h1

/-! ### The official matrix from the matrix of the proofs -/

section

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- For a type DA bimodule `X` with operations of at most two inputs, the matrix of the box tensor
product with the type DD bimodule of any matrix `M` is the matrix of the proofs, with the unit as
`idle`, in which the elements of the second algebra are multiplied by the idempotent of the
generator where they begin. -/
theorem boxMatrix_eq_mul_pushMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (hX : ∀ x bs y, 2 < bs.length → X.op x bs y = 0) (left : G → IdemState m₁ k₁)
    (right : G → IdemState m k)
    (M : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S))
    (p q : {p : X.Gen × G // X.right p.1 = left p.2}) :
    boxMatrix X left right M p q =
      (1 ⊗ₜ idempotent (right p.1.2)) * pushMatrix X (fun _ => 1) M p.1 q.1 := by
  classical
  choose P hP hP' using fun y z => exists_sum_coefficient (M y z)
  let Q : Finset (PureElement m₁ k₁ S₁) := Finset.univ.biUnion fun y => Finset.univ.biUnion (P y)
  have hPQ (y z) : P y z ⊆ Q := fun b hb =>
    Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, hb⟩⟩
  have hQ (y z) : ∑ b ∈ Q, basisElem b ⊗ₜ coefficient b (M y z) = M y z :=
    (Finset.sum_subset (hPQ y z) fun b _ hb => by
      rw [hP y z b hb, TensorProduct.tmul_zero]).symm.trans (hP' y z)
  rw [pushMatrix, mul_add, mul_add]
  refine (finsum_list_eq (fun bs => X.op p.1.1 bs q.1.1 ⊗ₜ iterate right M bs p.1.2 q.1.2) Q
    fun bs hbs => ⟨?_, fun b hb => ?_⟩).trans (congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_)
  · by_contra! h
    exact hbs (by rw [hX _ _ _ h, TensorProduct.zero_tmul])
  · by_contra h
    have h0 : M.map (coefficient b) = 0 := by
      ext y z : 2
      exact hP y z b fun h' => h (hPQ y z h')
    refine hbs ?_
    rw [iterate, List.prod_eq_zero (List.mem_map.2 ⟨b, hb, h0⟩), mul_zero, Matrix.zero_apply,
      TensorProduct.tmul_zero]
  · rw [iterate, List.map_nil, List.prod_nil, mul_one, Matrix.diagonal_apply]
    split_ifs
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    · rw [TensorProduct.tmul_zero, mul_zero]
  · conv_rhs => rw [← hQ p.1.2 q.1.2, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [opOne_tmul, extend_basisElem, iterate, List.map_singleton, List.prod_singleton,
      Matrix.diagonal_mul, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · have h (z) : opTwo X p.1.1 q.1.1 (M p.1.2 z) (M z q.1.2) = ∑ b ∈ Q, ∑ a ∈ Q,
        X.op p.1.1 [a, b] q.1.1 ⊗ₜ
          (coefficient a (M p.1.2 z) * coefficient b (M z q.1.2)) := by
      conv_lhs => rw [← hQ p.1.2 z, ← hQ z q.1.2]
      simp only [map_sum, LinearMap.sum_apply, opTwo_tmul, extend_basisElem]
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm
    rw [iterate, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
      Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.map_apply, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end

/-! ### Longer operations -/

/-- The type DD bimodule of a line: one arrow from each point to the next one, which put out the
elements of a list in the first algebra. -/
noncomputable def lineMatrix (bs : List (PureElement m₁ k₁ S₁)) :
    Matrix (Fin (bs.length + 1)) (Fin (bs.length + 1))
      (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S) :=
  fun i j => if h : (i : ℕ) + 1 = j then basisElem (bs[(i : ℕ)]'(by omega)) ⊗ₜ 1 else 0

open Classical in
/-- The way from a point of the line to its end puts out the rest of the list. -/
theorem prod_lineMatrix (bs cs : List (PureElement m₁ k₁ S₁)) (i : Fin (bs.length + 1)) :
    (cs.map fun b => (lineMatrix bs).map (coefficient b)).prod i (Fin.last _) =
      if bs.drop i = cs then (1 : SliceAlgebra m k S) else 0 := by
  induction cs generalizing i with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [List.drop_eq_nil_iff, Fin.ext_iff, Fin.val_last]
    omega
  | cons b cs ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp only [ih, Matrix.map_apply, lineMatrix]
    by_cases hi : (i : ℕ) < bs.length
    · rw [Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun z _ hz => ?_) (by simp), dif_pos rfl,
        coefficient_basisElem_tmul, List.drop_eq_getElem_cons hi]
      · simp only [List.cons.injEq, ite_and, ite_mul, one_mul, zero_mul]
      · rw [dif_neg fun h => hz (Fin.ext h.symm), map_zero, zero_mul]
    · rw [Finset.sum_eq_zero fun z _ => ?_, if_neg]
      · rw [List.drop_eq_nil_of_le (by omega)]
        simp
      · rw [dif_neg (by omega), map_zero, zero_mul]

/-- The box tensor product with a line feeds its list to the operations of `X`. -/
theorem finsum_lineMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x y : X.Gen)
    (bs : List (PureElement m₁ k₁ S₁)) (s : IdemState m k) :
    ∑ᶠ cs, X.op x cs y ⊗ₜ[ZMod 2] iterate (fun _ => s) (lineMatrix bs) cs 0 (Fin.last _) =
      X.op x bs y ⊗ₜ (idempotent s : SliceAlgebra m k S) := by
  classical
  have h (cs) : iterate (fun _ => s) (lineMatrix bs) cs 0 (Fin.last _) =
      if bs = cs then (idempotent s : SliceAlgebra m k S) else 0 := by
    rw [iterate, Matrix.diagonal_mul, prod_lineMatrix, mul_ite, mul_one, mul_zero]
    rfl
  simp only [h]
  rw [finsum_eq_single _ bs fun cs hcs => by rw [if_neg hcs.symm, TensorProduct.tmul_zero],
    if_pos rfl]

/-- The official matrix comes from the matrix of the proofs, for all type DD bimodules, exactly when
no operation of `X` has more than two inputs. -/
theorem boxMatrix_eq_mul_pushMatrix_iff [Nonempty (IdemState m k)]
    (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    (∀ (G : Type) [Fintype G] [DecidableEq G] (left : G → IdemState m₁ k₁)
      (right : G → IdemState m k)
      (M : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S))
      (p q : {p : X.Gen × G // X.right p.1 = left p.2}), boxMatrix X left right M p q =
        (1 ⊗ₜ idempotent (right p.1.2)) * pushMatrix X (fun _ => 1) M p.1 q.1) ↔
      ∀ x bs y, 2 < bs.length → X.op x bs y = 0 := by
  refine ⟨fun h x bs y hbs => ?_, fun hX G _ _ => boxMatrix_eq_mul_pushMatrix X hX⟩
  obtain ⟨s⟩ := ‹Nonempty (IdemState m k)›
  let M : Matrix _ _ (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S) := lineMatrix bs
  have hM (i j : Fin (bs.length + 1)) (hij : (i : ℕ) + 1 ≠ j) : M i j = 0 := dif_neg hij
  have hl : Fin.last bs.length ≠ 0 := fun h => by
    rw [Fin.ext_iff, Fin.val_last, Fin.val_zero] at h
    omega
  have key := (finsum_lineMatrix X x y bs s).symm.trans
    (h _ (fun i => if i = 0 then X.right x else X.right y) (fun _ => s) M
      ⟨(x, 0), (if_pos rfl).symm⟩ ⟨(y, Fin.last _), (if_neg hl).symm⟩)
  have h2 (z) : opTwo X x y (M 0 z) (M z (Fin.last _)) = 0 := by
    by_cases hz : (z : ℕ) = 1
    · rw [hM z _ (by rw [Fin.val_last]; omega), map_zero]
    · rw [hM 0 z (by rw [Fin.val_zero]; omega), map_zero, LinearMap.zero_apply]
  rw [pushMatrix, if_neg hl.symm, hM 0 _ (by rw [Fin.val_last, Fin.val_zero]; omega), map_zero,
    Finset.sum_eq_zero fun z _ => h2 z, add_zero, add_zero, mul_zero] at key
  simpa [idempotent] using congrArg (TensorProduct.rid (ZMod 2) _ ∘
    LinearMap.lTensor _ (extend fun _ => (1 : ZMod 2))) key

/-! ### The matrix of the proofs from official ones -/

/-- The operations of `X` with at most two inputs, for generators that all have the state `e` in the
middle. -/
noncomputable def shortened (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (e : IdemState m₁ k₁) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ :=
  { X with
    right := fun _ => e
    op := fun x bs y => if bs.length ≤ 2 then X.op x bs y else 0 }

variable {G : Type*} [Fintype G] [DecidableEq G] (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- Another choice of `idle` changes the term of the operations without input. -/
theorem pushMatrix_idle (idle : G → SliceAlgebra m k S)
    (M : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S)) (p q : X.Gen × G) :
    pushMatrix X idle M p q = pushMatrix X (fun _ => 1) M p q +
      if p.2 = q.2 then X.op p.1 [] q.1 ⊗ₜ (idle p.2 - 1) else 0 := by
  rw [pushMatrix, pushMatrix]
  split_ifs
  · rw [TensorProduct.tmul_sub]
    abel
  · abel

/-- **The official matrix and the matrix of the proofs determine each other.** Let `M` be the matrix
of a type DD bimodule.
* If the operations of `X` have at most two inputs, then the official matrix is that of the proofs,
  with the unit as `idle`, multiplied by the idempotents of the generators in the second algebra.
* The matrix of the proofs comes from official ones for every `X`, for any two pairs `p` and `q` of
  generators and for every `idle`. If all generators have the same state `e` in the middle, then `p`
  and `q` are generators of the box tensor product. The official entries there, added up over the
  states `s` where an element of the second algebra can begin, give the matrix of the proofs with
  the unit as `idle`. Any other `idle` changes the term of the operations without input. -/
theorem boxMatrix_eq_pushMatrix
    (M : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S)) :
    ((∀ x bs y, 2 < bs.length → X.op x bs y = 0) → ∀ left right p q, boxMatrix X left right M p q =
        (1 ⊗ₜ idempotent (right p.1.2)) * pushMatrix X (fun _ => 1) M p.1 q.1) ∧
      ∀ idle e p q, pushMatrix X idle M p q =
        ∑ s, boxMatrix (shortened X e) (fun _ => e) (fun _ => s) M ⟨p, rfl⟩ ⟨q, rfl⟩ +
          if p.2 = q.2 then X.op p.1 [] q.1 ⊗ₜ (idle p.2 - 1) else 0 := by
  refine ⟨fun hX left right => boxMatrix_eq_mul_pushMatrix X hX left right M, fun idle e p q => ?_⟩
  have h (s) : boxMatrix (shortened X e) (fun _ => e) (fun _ => s) M ⟨p, rfl⟩ ⟨q, rfl⟩ =
      (1 ⊗ₜ idempotent s) * pushMatrix X (fun _ => 1) M p q :=
    boxMatrix_eq_mul_pushMatrix (shortened X e) (fun x bs y hbs => if_neg (by omega)) _ _ _ _ _
  simp only [h]
  rw [← Finset.sum_mul, ← TensorProduct.tmul_sum,
    show ∑ s, idempotent s = (1 : SliceAlgebra m k S) from rfl, ← Algebra.TensorProduct.one_def,
    one_mul, pushMatrix_idle]

end Published2.Links.BorderedKnot
