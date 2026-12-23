import Canon.Lemmas.KhovanovRozansky.ChainIndex
import Canon.Lemmas.MatrixFactorization.TensorDirectSum
import Canon.Lemmas.MatrixFactorization.TensorIso

/-!
# The differentials of a tensor product of factors in the basis of the choices

The complex of a marked diagram is a tensor product of the complexes of its factors.  On the
basis element given by a choice of a basis element in every factor, both its differentials are
the sums over the factors of those of the factor, with the signs of the parities, and of the
cohomological degrees, of the factors before it.

## Main definitions

* `KhovanovRozansky.pieceD`, `KhovanovRozansky.pieceE`: the two differentials of a complex of
  factorizations on the free module on its basis elements.

## Main results

* `KhovanovRozansky.pieceD_tensorListIndexEquiv`, `KhovanovRozansky.pieceE_tensorListIndexEquiv`:
  their values on a choice of basis elements.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.GradedFactorization TensorProduct

namespace KhovanovRozansky

variable {ι : Type} {n : ℕ}

/-- The basis elements of all terms of a complex of factorizations. -/
abbrev PieceGen (P : complex.Piece ι n) : Type :=
  Σ i, (P.2.X i).Gen

/-- The differentials of the factorizations, in the bases of the terms. -/
def pieceD (P : complex.Piece ι n) :
    (PieceGen P →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] PieceGen P →₀ MvPolynomial ι ℚ :=
  Finsupp.linearCombination (MvPolynomial ι ℚ) fun x =>
    Finsupp.mapDomain (Sigma.mk x.1)
      ((P.2.X x.1).basis.repr ((P.2.X x.1).d ((P.2.X x.1).basis x.2)))

/-- The differential of the complex, in the bases of the terms. -/
def pieceE (P : complex.Piece ι n) :
    (PieceGen P →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] PieceGen P →₀ MvPolynomial ι ℚ :=
  Finsupp.linearCombination (MvPolynomial ι ℚ) fun x =>
    Finsupp.mapDomain (Sigma.mk (x.1 + 1))
      ((P.2.X (x.1 + 1)).basis.repr ((P.2.d x.1 (x.1 + 1)).1 ((P.2.X x.1).basis x.2)))

/-- The parity of a basis element. -/
def pieceParity (P : complex.Piece ι n) (x : PieceGen P) : ZMod 2 :=
  (P.2.X x.1).parity x.2

/-- The degree of a basis element. -/
def pieceDeg (P : complex.Piece ι n) (x : PieceGen P) : ℤ :=
  (P.2.X x.1).deg x.2

theorem pieceD_single (P : complex.Piece ι n) (x : PieceGen P) :
    pieceD P (Finsupp.single x 1) = Finsupp.mapDomain (Sigma.mk x.1)
      ((P.2.X x.1).basis.repr ((P.2.X x.1).d ((P.2.X x.1).basis x.2))) := by
  rw [pieceD, Finsupp.linearCombination_single, one_smul]

theorem pieceE_single (P : complex.Piece ι n) (x : PieceGen P) :
    pieceE P (Finsupp.single x 1) = Finsupp.mapDomain (Sigma.mk (x.1 + 1))
      ((P.2.X (x.1 + 1)).basis.repr ((P.2.d x.1 (x.1 + 1)).1 ((P.2.X x.1).basis x.2))) := by
  rw [pieceE, Finsupp.linearCombination_single, one_smul]

/-- The unit has no differentials. -/
theorem pieceD_unit (x : PieceGen (complex.Piece.unit ι n)) :
    pieceD (complex.Piece.unit ι n) (Finsupp.single x 1) = 0 := by
  obtain ⟨g, rfl⟩ := (singleGenEquiv
    (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)).surjective x
  refine (pieceD_single _ _).trans ?_
  suffices h : ∀ (M N : GradedFactorization ι n 0) (_ : M = N), N.d = 0 → ∀ y, M.d y = 0 by
    erw [h _ _ (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 _) rfl]
    exact (congrArg _ (map_zero _)).trans Finsupp.mapDomain_zero
  rintro M _ rfl h y
  rw [h, LinearMap.zero_apply]

/-- The unit is concentrated in one degree. -/
theorem pieceE_unit (x : PieceGen (complex.Piece.unit ι n)) :
    pieceE (complex.Piece.unit ι n) (Finsupp.single x 1) = 0 := by
  refine (pieceE_single _ _).trans ?_
  erw [HomologicalComplex.single_obj_d]
  exact (congrArg _ (map_zero _)).trans Finsupp.mapDomain_zero

section Tensor

variable {w₁ w₂ : MvPolynomial ι ℚ}

/-- The coordinates of an element of one summand of a direct sum. -/
theorem repr_directSum_single {J : Type} [DecidableEq J] {w : MvPolynomial ι ℚ}
    (F : J → GradedFactorization ι n w) (j : J) (x : (F j).carrier) :
    (directSum F).basis.repr (DFinsupp.single j x) =
      Finsupp.mapDomain (Sigma.mk j) ((F j).basis.repr x) := by
  have h : (directSum F).basis.repr.toLinearMap ∘ₗ
      DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j =
        Finsupp.lmapDomain (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) (Sigma.mk j) ∘ₗ
          (F j).basis.repr.toLinearMap := by
    refine (F j).basis.ext fun g => ?_
    show (directSum F).basis.repr (DFinsupp.single j ((F j).basis g)) =
      Finsupp.mapDomain (Sigma.mk j) ((F j).basis.repr ((F j).basis g))
    rw [← directSum_basis_apply, Module.Basis.repr_self, Finsupp.mapDomain_single]
    exact (directSum F).basis.repr_self ⟨j, g⟩
  exact LinearMap.congr_fun h x

/-- The coordinates of the product of an element and a basis element. -/
theorem repr_tensor_tmul_basis (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (u : M.carrier) (g' : N.Gen) :
    (M.tensor N).basis.repr (u ⊗ₜ[MvPolynomial ι ℚ] N.basis g') =
      Finsupp.mapDomain (fun g => (g, g')) (M.basis.repr u) := by
  classical
  refine Finsupp.ext fun ⟨a, b⟩ => ?_
  refine (Module.Basis.tensorProduct_repr_tmul_apply M.basis N.basis u _ a b).trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases h : g' = b
  · subst h
    rw [if_pos rfl, one_mul]
    exact (Finsupp.mapDomain_apply (fun x y e => congrArg Prod.fst e) _ a).symm
  · rw [if_neg h, zero_mul]
    refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm
    rintro ⟨g, hg⟩
    exact h (congrArg Prod.snd hg)

/-- The coordinates of the product of a basis element and an element. -/
theorem repr_tensor_basis_tmul (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (g : M.Gen) (v : N.carrier) :
    (M.tensor N).basis.repr (M.basis g ⊗ₜ[MvPolynomial ι ℚ] v) =
      Finsupp.mapDomain (fun g' => (g, g')) (N.basis.repr v) := by
  classical
  refine Finsupp.ext fun ⟨a, b⟩ => ?_
  refine (Module.Basis.tensorProduct_repr_tmul_apply M.basis N.basis _ v a b).trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases h : g = a
  · subst h
    rw [if_pos rfl, mul_one]
    exact (Finsupp.mapDomain_apply (fun x y e => congrArg Prod.snd e) _ b).symm
  · rw [if_neg h, mul_zero]
    refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm
    rintro ⟨g', hg⟩
    exact h (congrArg Prod.fst hg)

/-- The differential of a product on a basis element. -/
theorem repr_tensor_d (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (g : M.Gen) (g' : N.Gen) :
    (M.tensor N).basis.repr ((M.tensor N).d ((M.tensor N).basis (g, g'))) =
      Finsupp.mapDomain (fun a => (a, g')) (M.basis.repr (M.d (M.basis g))) +
        paritySign (M.parity g) •
          Finsupp.mapDomain (fun b => (g, b)) (N.basis.repr (N.d (N.basis g'))) := by
  show (M.basis.tensorProduct N.basis).repr ((TensorProduct.map M.d LinearMap.id +
    TensorProduct.map M.sign N.d : M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
      ((M.basis.tensorProduct N.basis) (g, g'))) = _
  rw [Module.Basis.tensorProduct_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, sign_basis, ← TensorProduct.smul_tmul',
    map_add, map_zsmul]
  exact congrArg₂ (· + ·) (repr_tensor_tmul_basis M N _ g')
    (congrArg _ (repr_tensor_basis_tmul M N g _))

/-- The differential of a direct sum on a basis element. -/
theorem repr_directSum_d {J : Type} [DecidableEq J] {w : MvPolynomial ι ℚ}
    (F : J → GradedFactorization ι n w) (j : J) (g : (F j).Gen) :
    (directSum F).basis.repr ((directSum F).d ((directSum F).basis ⟨j, g⟩)) =
      Finsupp.mapDomain (Sigma.mk j) ((F j).basis.repr ((F j).d ((F j).basis g))) := by
  rw [← repr_directSum_single F j, ← directSum_d_apply_single F j, ← directSum_basis_apply F j]
  rfl

/-- The differential of a product of complexes on a basis element. -/
theorem repr_tensorComplexD (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k i j : ℤ) (h : i + j = k)
    (g : (X.X i).Gen) (g' : (Y.X j).Gen) :
    (tensorComplexX X Y (k + 1)).basis.repr ((tensorComplexD X Y k).1
        ((tensorComplexX X Y k).basis ⟨⟨(i, j), h⟩, (g, g')⟩)) =
      Finsupp.mapDomain (fun a => ⟨⟨(i + 1, j), by omega⟩, (a, g')⟩)
          ((X.X (i + 1)).basis.repr ((X.d i (i + 1)).1 ((X.X i).basis g))) +
        (i.negOnePow : ℤ) •
          Finsupp.mapDomain (fun b => ⟨⟨(i, j + 1), by omega⟩, (g, b)⟩)
            ((Y.X (j + 1)).basis.repr ((Y.d j (j + 1)).1 ((Y.X j).basis g'))) := by
  classical
  let F' := tensorComplexSummand X Y (k + 1)
  have e : (tensorComplexD X Y k).1 ((tensorComplexX X Y k).basis ⟨⟨(i, j), h⟩, (g, g')⟩) =
      (DFinsupp.single (⟨(i + 1, j), by omega⟩ : {p : ℤ × ℤ // p.1 + p.2 = k + 1})
        ((X.d i (i + 1)).1 ((X.X i).basis g) ⊗ₜ[MvPolynomial ι ℚ] (Y.X j).basis g') :
          (directSum F').carrier) +
      (i.negOnePow : ℤ) •
        (DFinsupp.single (⟨(i, j + 1), by omega⟩ : {p : ℤ × ℤ // p.1 + p.2 = k + 1})
          ((X.X i).basis g ⊗ₜ[MvPolynomial ι ℚ] (Y.d j (j + 1)).1 ((Y.X j).basis g')) :
            (directSum F').carrier) := by
    refine (congrArg (tensorComplexD X Y k).1
      (directSum_basis_apply (tensorComplexSummand X Y k) ⟨(i, j), h⟩ (g, g'))).trans ?_
    refine (LinearMap.congr_fun (congrArg Subtype.val
      (directSumι_tensorComplexD X Y k i j h))
      (((X.X i).basis.tensorProduct (Y.X j).basis) (g, g'))).trans ?_
    rw [Module.Basis.tensorProduct_apply]
    rfl
  refine (congrArg (directSum F').basis.repr e).trans ?_
  refine ((map_add _ _ _).trans (congrArg₂ (· + ·) (repr_directSum_single F' _ _)
    ((map_zsmul _ _ _).trans (congrArg _ (repr_directSum_single F' _ _))))).trans ?_
  erw [repr_tensor_tmul_basis, repr_tensor_basis_tmul]
  erw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Mapping a sum of mapped terms. -/
theorem mapDomain_add_smul {R A B β γ : Type*} [Ring R] (c : A → β) (d : B → β) (b : β → γ)
    (u : A →₀ R) (v : B →₀ R) (s : ℤ) :
    Finsupp.mapDomain b (Finsupp.mapDomain c u + s • Finsupp.mapDomain d v) =
      Finsupp.mapDomain (fun x => b (c x)) u + s • Finsupp.mapDomain (fun x => b (d x)) v := by
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
  rfl

/-- Mapping a sum of terms mapped twice. -/
theorem mapDomain_mapDomain_add {R A B α β γ : Type*} [Ring R] (a : α → β) (c : A → α)
    (d : B → α) (b : β → γ) (u : A →₀ R) (v : B →₀ R) (s : ℤ) :
    Finsupp.mapDomain b (Finsupp.mapDomain a
        (Finsupp.mapDomain c u + s • Finsupp.mapDomain d v)) =
      Finsupp.mapDomain (fun x => b (a (c x))) u + s • Finsupp.mapDomain (fun x => b (a (d x))) v := by
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
  rfl

end Tensor

variable (P Q : complex.Piece ι n)

/-- The basis element of a product in a term given by the degrees of the two. -/
theorem tensorGenEquiv_eq {k i j : ℤ} (h : i + j = k) (g : (P.2.X i).Gen) (g' : (Q.2.X j).Gen) :
    (⟨k, ⟨⟨(i, j), h⟩, (g, g')⟩⟩ : PieceGen (P.tensor Q)) =
      tensorGenEquiv P Q (⟨i, g⟩, ⟨j, g'⟩) := by
  subst h
  rfl

/-- The parities of a product add. -/
theorem pieceParity_tensorGenEquiv (x : PieceGen P) (y : PieceGen Q) :
    pieceParity (P.tensor Q) (tensorGenEquiv P Q (x, y)) = pieceParity P x + pieceParity Q y :=
  rfl

/-- The degrees of a product add. -/
theorem pieceDeg_tensorGenEquiv (x : PieceGen P) (y : PieceGen Q) :
    pieceDeg (P.tensor Q) (tensorGenEquiv P Q (x, y)) = pieceDeg P x + pieceDeg Q y :=
  rfl

/-- The differentials of the factorizations of a product. -/
theorem pieceD_tensorGenEquiv (x : PieceGen P) (y : PieceGen Q) :
    pieceD (P.tensor Q) (Finsupp.single (tensorGenEquiv P Q (x, y)) 1) =
      Finsupp.mapDomain (fun a => tensorGenEquiv P Q (a, y)) (pieceD P (Finsupp.single x 1)) +
        paritySign (pieceParity P x) •
          Finsupp.mapDomain (fun b => tensorGenEquiv P Q (x, b))
            (pieceD Q (Finsupp.single y 1)) := by
  classical
  obtain ⟨i, g⟩ := x
  obtain ⟨j, g'⟩ := y
  rw [pieceD_single P, pieceD_single Q]
  refine (pieceD_single _ _).trans ?_
  refine (congrArg (Finsupp.mapDomain _)
    ((repr_directSum_d (tensorComplexSummand P.2 Q.2 (i + j)) ⟨(i, j), rfl⟩ (g, g')).trans
      (congrArg (Finsupp.mapDomain _) (repr_tensor_d (P.2.X i) (Q.2.X j) g g')))).trans ?_
  refine (mapDomain_mapDomain_add _ _ _ _ _ _ _).trans ?_
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The differential of the complex of a product. -/
theorem pieceE_tensorGenEquiv (x : PieceGen P) (y : PieceGen Q) :
    pieceE (P.tensor Q) (Finsupp.single (tensorGenEquiv P Q (x, y)) 1) =
      Finsupp.mapDomain (fun a => tensorGenEquiv P Q (a, y)) (pieceE P (Finsupp.single x 1)) +
        (x.1.negOnePow : ℤ) •
          Finsupp.mapDomain (fun b => tensorGenEquiv P Q (x, b))
            (pieceE Q (Finsupp.single y 1)) := by
  classical
  obtain ⟨i, g⟩ := x
  obtain ⟨j, g'⟩ := y
  rw [pieceE_single P, pieceE_single Q]
  refine (pieceE_single _ _).trans ?_
  refine (congrArg (Finsupp.mapDomain _) ((congrArg (fun φ : (P.tensor Q).2.X (i + j) ⟶
        (P.tensor Q).2.X (i + j + 1) => ((P.tensor Q).2.X (i + j + 1)).basis.repr
          (φ.1 (((P.tensor Q).2.X (i + j)).basis ⟨⟨(i, j), rfl⟩, (g, g')⟩)))
      (tensorComplex_d P.2 Q.2 (i + j))).trans
    (repr_tensorComplexD P.2 Q.2 (i + j) i j rfl g g'))).trans ?_
  refine (mapDomain_add_smul _ _ _ _ _ _).trans ?_
  refine congrArg₂ (fun a b => a + (i.negOnePow : ℤ) • b) ?_ ?_
  · refine Eq.trans ?_ Finsupp.mapDomain_comp
    exact congrArg (fun h => Finsupp.mapDomain h _)
      (funext fun a => tensorGenEquiv_eq P Q _ a g')
  · refine Eq.trans ?_ Finsupp.mapDomain_comp
    exact congrArg (fun h => Finsupp.mapDomain h _)
      (funext fun b => tensorGenEquiv_eq P Q _ g b)

/-- The first choice and the others. -/
theorem tensorListIndexEquiv_cons (P Q : complex.Piece ι n) (l : List (complex.Piece ι n))
    (f : ∀ r : Fin (P :: Q :: l).length, PieceGen ((P :: Q :: l).get r)) :
    tensorListIndexEquiv (P :: Q :: l) f = tensorGenEquiv P (complex.Piece.tensorList (Q :: l))
      (f ⟨0, Nat.succ_pos _⟩, tensorListIndexEquiv (Q :: l) fun r => f r.succ) :=
  rfl

/-- The parity of a choice is the sum of the parities. -/
theorem pieceParity_tensorListIndexEquiv : ∀ (l : List (complex.Piece ι n))
    (f : ∀ r : Fin l.length, PieceGen (l.get r)),
    pieceParity (complex.Piece.tensorList l) (tensorListIndexEquiv l f) =
      ∑ r, pieceParity (l.get r) (f r)
  | [], f => by
    suffices h : ∀ x : PieceGen (complex.Piece.unit ι n), pieceParity _ x = 0 from
      (h _).trans (Finset.sum_eq_zero fun r _ => r.elim0).symm
    intro x
    obtain ⟨g, rfl⟩ := (singleGenEquiv
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)).surjective x
    suffices h : ∀ (M N : GradedFactorization ι n 0) (_ : M = N), (∀ g, N.parity g = 0) →
        ∀ g, M.parity g = 0 from
      h _ _ (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 _) (fun _ => rfl) _
    rintro M _ rfl h g
    exact h g
  | [P], f => (Fin.sum_univ_one fun r : Fin 1 => pieceParity ([P].get r) (f r)).symm
  | P :: Q :: l, f => by
    rw [tensorListIndexEquiv_cons]
    refine (pieceParity_tensorGenEquiv P _ _ _).trans ?_
    rw [pieceParity_tensorListIndexEquiv (Q :: l)]
    exact (Fin.sum_univ_succ fun r => pieceParity ((P :: Q :: l).get r) (f r)).symm

/-- Nothing comes before the first place. -/
theorem sum_filter_lt_zero {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + 1) → M) :
    ∑ s with s < 0, f s = 0 :=
  Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.1 hs).2 (Fin.not_lt_zero s)

/-- The first place comes before a later one. -/
theorem sum_filter_lt_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + 1) → M)
    (r : Fin m) : ∑ s with s < r.succ, f s = f 0 + ∑ s with s < r, f s.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, if_pos (Fin.succ_pos r)]
  simp only [Fin.succ_lt_succ_iff]

/-- Changing a later choice. -/
theorem tensorListIndexEquiv_update_succ (P Q : complex.Piece ι n) (l : List (complex.Piece ι n))
    (f : ∀ r : Fin (P :: Q :: l).length, PieceGen ((P :: Q :: l).get r))
    (r : Fin (Q :: l).length) (b : PieceGen ((Q :: l).get r)) :
    tensorListIndexEquiv (P :: Q :: l) (Function.update f r.succ b) =
      tensorGenEquiv P (complex.Piece.tensorList (Q :: l))
        (f ⟨0, Nat.succ_pos _⟩,
          tensorListIndexEquiv (Q :: l) (Function.update (fun s => f s.succ) r b)) := by
  rw [tensorListIndexEquiv_cons, Function.update_of_ne (by exact (Fin.succ_ne_zero r).symm)]
  refine congrArg (fun u => tensorGenEquiv P _ (f ⟨0, Nat.succ_pos _⟩,
    tensorListIndexEquiv (Q :: l) u)) (funext fun s => ?_)
  by_cases h : s = r
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (Fin.succ_injective _ e)]

/-- The differentials of the factorizations on a choice: the sum over the factors, each with the
sign of the parities before it. -/
theorem pieceD_tensorListIndexEquiv : ∀ (l : List (complex.Piece ι n))
    (f : ∀ r : Fin l.length, PieceGen (l.get r)),
    pieceD (complex.Piece.tensorList l) (Finsupp.single (tensorListIndexEquiv l f) 1) =
      ∑ r, paritySign (∑ s with s < r, pieceParity (l.get s) (f s)) •
        Finsupp.mapDomain (fun b => tensorListIndexEquiv l (Function.update f r b))
          (pieceD (l.get r) (Finsupp.single (f r) 1))
  | [], f => by
    refine (pieceD_unit _).trans ?_
    exact (Finset.sum_eq_zero fun r _ => r.elim0).symm
  | [P], f => by
    refine Eq.trans ?_ (Fin.sum_univ_one (M := PieceGen P →₀ MvPolynomial ι ℚ) _).symm
    refine Eq.trans ?_ (congrArg (fun a => paritySign a • _)
      (sum_filter_lt_zero (m := 0) _)).symm
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine (Finsupp.mapDomain_id (v := pieceD P (Finsupp.single (f ⟨0, Nat.one_pos⟩) 1))).symm.trans ?_
    refine congrArg (fun h => Finsupp.mapDomain h _) (funext fun b => ?_)
    exact (Function.update_self (⟨0, Nat.one_pos⟩ : Fin [P].length) b f).symm
  | P :: Q :: l, f => by
    rw [tensorListIndexEquiv_cons]
    refine (pieceD_tensorGenEquiv P _ _ _).trans ?_
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := (Q :: l).length) _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ (congrArg (fun a => paritySign a • _) (sum_filter_lt_zero _)).symm
      refine Eq.trans ?_ (one_smul ℤ _).symm
      refine congrArg (fun h => Finsupp.mapDomain h _) (funext fun b => ?_)
      rw [tensorListIndexEquiv_cons]
      refine congrArg₂ (fun u v => tensorGenEquiv P _ (u, tensorListIndexEquiv (Q :: l) v))
        ?_ (funext fun s => ?_)
      · exact (Function.update_self (⟨0, Nat.succ_pos _⟩ : Fin (P :: Q :: l).length) b f).symm
      · exact (Function.update_of_ne (Fin.succ_ne_zero s) b f).symm
    · rw [pieceD_tensorListIndexEquiv (Q :: l), Finsupp.mapDomain_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.mapDomain_smul, smul_smul, ← paritySign_add, ← Finsupp.mapDomain_comp]
      refine congrArg₂ (fun a h => paritySign a • Finsupp.mapDomain h _) ?_ (funext fun b => ?_)
      · exact (sum_filter_lt_succ (m := (Q :: l).length)
          (fun s => pieceParity ((P :: Q :: l).get s) (f s)) r).symm
      · exact (tensorListIndexEquiv_update_succ P Q l f r b).symm

/-- The differential of the complex on a choice: the sum over the factors, each with the sign of
the cohomological degrees before it. -/
theorem pieceE_tensorListIndexEquiv : ∀ (l : List (complex.Piece ι n))
    (f : ∀ r : Fin l.length, PieceGen (l.get r)),
    pieceE (complex.Piece.tensorList l) (Finsupp.single (tensorListIndexEquiv l f) 1) =
      ∑ r, ((∑ s with s < r, (f s).1).negOnePow : ℤ) •
        Finsupp.mapDomain (fun b => tensorListIndexEquiv l (Function.update f r b))
          (pieceE (l.get r) (Finsupp.single (f r) 1))
  | [], f => by
    refine (pieceE_unit _).trans ?_
    exact (Finset.sum_eq_zero fun r _ => r.elim0).symm
  | [P], f => by
    refine Eq.trans ?_ (Fin.sum_univ_one (M := PieceGen P →₀ MvPolynomial ι ℚ) _).symm
    refine Eq.trans ?_ (congrArg (fun a => (Int.negOnePow a : ℤ) • _)
      (sum_filter_lt_zero (m := 0) _)).symm
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine (Finsupp.mapDomain_id (v := pieceE P (Finsupp.single (f ⟨0, Nat.one_pos⟩) 1))).symm.trans ?_
    refine congrArg (fun h => Finsupp.mapDomain h _) (funext fun b => ?_)
    exact (Function.update_self (⟨0, Nat.one_pos⟩ : Fin [P].length) b f).symm
  | P :: Q :: l, f => by
    rw [tensorListIndexEquiv_cons]
    refine (pieceE_tensorGenEquiv P _ _ _).trans ?_
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := (Q :: l).length) _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ (congrArg (fun a => (Int.negOnePow a : ℤ) • _) (sum_filter_lt_zero _)).symm
      refine Eq.trans ?_ (one_smul ℤ _).symm
      refine congrArg (fun h => Finsupp.mapDomain h _) (funext fun b => ?_)
      rw [tensorListIndexEquiv_cons]
      refine congrArg₂ (fun u v => tensorGenEquiv P _ (u, tensorListIndexEquiv (Q :: l) v))
        ?_ (funext fun s => ?_)
      · exact (Function.update_self (⟨0, Nat.succ_pos _⟩ : Fin (P :: Q :: l).length) b f).symm
      · exact (Function.update_of_ne (Fin.succ_ne_zero s) b f).symm
    · rw [pieceE_tensorListIndexEquiv (Q :: l), Finsupp.mapDomain_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.mapDomain_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← Finsupp.mapDomain_comp]
      refine congrArg₂ (fun a h => (Int.negOnePow a : ℤ) • Finsupp.mapDomain h _) ?_ (funext fun b => ?_)
      · exact (sum_filter_lt_succ (m := (Q :: l).length) (fun s => (f s).1) r).symm
      · exact (tensorListIndexEquiv_update_succ P Q l f r b).symm

end KhovanovRozansky
