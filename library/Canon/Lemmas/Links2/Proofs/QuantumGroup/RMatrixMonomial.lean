/-
The ordered monomials of the R-matrix: the versions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.HadicWeightRepInverse
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.Tilting.TypeA.VectorRepresentation
import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Mathlib.Algebra.Algebra.Opposite

/-!
# The ordered monomials of the R-matrix

The R-matrix of a proof of this library acts by the monomials `E_1^(m_1) ⋯ E_t^(m_t)` and
`F_1^(m_1) ⋯ F_t^(m_t)` in the divided powers of the root vectors of a word, in increasing order of
the position. The official monomials `Uq.posDividedMonomial` and `Uq.negDividedMonomial` have the
decreasing order. There is an anti-isomorphism from the quantum group at `q⁻¹` to the one at `q`
that exchanges the generators `E_i` and `F_i`; it exchanges the root vectors `E_γ` and `F_γ` and
turns every product round. Under it the monomials of the proof are the official ones, for all
inputs. In the same half the two monomials have the same factors in opposite orders: they agree
when the factors commute, and an example in type `A_2` shows that they differ in general.

## Main definitions

* `Published2.Links.RMatrixMonomial.exchange k C q`: the anti-isomorphism.

## Main statements

* `exchange_posRootVector`, `exchange_negRootVector`: its values at the root vectors.
* `rMatrixMonomialF_eq`, `rMatrixMonomialE_eq`: the monomials of the proof are the official ones of
  the other half.
* `rMatrixMonomialF_eq_of_commute`, `rMatrixMonomialF_ne`: comparison in the same half.
-/

noncomputable section

namespace Published2.Links.RMatrixMonomial

open QuantumGroup MulOpposite

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (C : CartanDatum I) (q : kˣ)

section Evaluation

variable {B : Type*} [Ring B] [Algebra k B]

/-- The value at four families of elements of an algebra. -/
private def value (e f g h : I → B) : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] B :=
  FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g h)))

/-- The value at the same elements of the opposite algebra, with the two halves exchanged and the
torus inverted. -/
private def valueOp (e f g h : I → B) : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] Bᵐᵒᵖ :=
  FreeAlgebra.lift k (Sum.elim (fun i => op (f i)) (Sum.elim (fun i => op (e i))
    (Sum.elim (fun i => op (h i)) fun i => op (g i))))

/-- Two inverse scalars may be exchanged. -/
private theorem smul_comm_inv (a b c : k) (x : B) : a • b⁻¹ • c⁻¹ • x = a • c⁻¹ • b⁻¹ • x := by
  rw [smul_comm b⁻¹]

/-- A value after a braid operator. -/
private theorem value_braidSubst (e f g h : I → B) (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    value e f g h (braidSubst k q C i x) =
      value (fun j => value e f g h (braidSubst k q C i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => value e f g h (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun j => value e f g h
          (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
        (fun j => value e f g h
          (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))) x := by
  refine AlgHom.congr_fun (φ₁ := (value e f g h).comp (braidSubst k q C i)) ?_ x
  refine FreeAlgebra.hom_ext (funext fun s => ?_)
  rcases s with j | j | j | j <;> simp [value]

variable {S : Submonoid B} (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
include hS

/-- A value in the opposite algebra after a braid operator at the inverse parameter. -/
private theorem valueOp_braidSubst {e f g h : I → B} (hg : ∀ i, g i ∈ S) (hh : ∀ i, h i ∈ S)
    (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    valueOp e f g h (braidSubst k q⁻¹ C i x) =
      valueOp (fun j => value e f g h (braidSubst k q C i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => value e f g h (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun j => value e f g h
          (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
        (fun j => value e f g h
          (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))) x := by
  refine AlgHom.congr_fun (φ₁ := (valueOp e f g h).comp (braidSubst k q⁻¹ C i)) ?_ x
  refine FreeAlgebra.hom_ext (funext fun s => unop_injective ?_)
  rcases s with j | j | j | j
  · by_cases hj : j = i
    · subst hj
      simp [value, valueOp, braidSubst]
    · simp [value, valueOp, braidSubst, hj, dividedPowerB, qFactorial_inv, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => smul_comm_inv _ _ _ _
  · by_cases hj : j = i
    · subst hj
      simp [value, valueOp, braidSubst]
    · simp [value, valueOp, braidSubst, hj, dividedPowerB, qFactorial_inv, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => smul_comm_inv _ _ _ _
  · simp only [value, valueOp, braidSubst, Function.comp_apply, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, map_mul, map_pow, unop_mul, unop_pow,
      unop_op]
    rw [(hS _ (pow_mem (hg i) _) _ (mul_mem (pow_mem (hh i) _) (hh j))).eq,
      (hS _ (pow_mem (hh i) _) _ (hh j)).eq]
  · simp only [value, valueOp, braidSubst, Function.comp_apply, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, map_mul, map_pow, unop_mul, unop_pow,
      unop_op]
    rw [(hS _ (pow_mem (hh i) _) _ (mul_mem (pow_mem (hg i) _) (hg j))).eq,
      (hS _ (pow_mem (hg i) _) _ (hg j)).eq]

/-- The braid operators of a word at the inverse parameter have the opposite values. -/
private theorem valueOp_foldr (w : List I) (s : I ⊕ I) : ∀ {e f g h : I → B}, (∀ i, g i ∈ S) →
    (∀ i, h i ∈ S) →
    valueOp e f g h (w.foldr (fun i x => braidSubst k q⁻¹ C i x)
        (FreeAlgebra.ι k (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) s))) =
      op (value e f g h (w.foldr (fun i x => braidSubst k q C i x)
        (FreeAlgebra.ι k (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) s.swap)))) := by
  induction w with
  | nil =>
    intro e f g h _ _
    rcases s with j | j <;> simp [value, valueOp]
  | cons i w ih =>
    intro e f g h hg hh
    rw [List.foldr_cons, List.foldr_cons, valueOp_braidSubst C q hS hg hh, value_braidSubst,
      ih (fun j => ?_) fun j => ?_]
    · simp only [value, braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, map_mul,
        map_pow]
      exact mul_mem (mul_mem (hg j) (pow_mem (hg i) _)) (pow_mem (hh i) _)
    · simp only [value, braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, map_mul,
        map_pow]
      exact mul_mem (mul_mem (hh j) (pow_mem (hh i) _)) (pow_mem (hg i) _)

end Evaluation

section Exchange

omit [DecidableEq I]

variable (k)

/-- The map behind `exchange`. -/
private def exchangeHom :
    Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] (Uq k q (RootDatum.rootLattice C))ᵐᵒᵖ :=
  Uq.lift (fun i => op (Uq.F k q _ i)) (fun i => op (Uq.E k q _ i)) (fun μ => op (Uq.K k q _ (-μ)))
    (by rw [neg_zero, Uq.K_zero, op_one])
    (fun μ ν => by rw [← op_mul, Uq.K_mul_K, neg_add_rev])
    (fun μ i => by
      rw [← op_mul, ← op_mul, ← op_smul, Uq.K_mul_F, smul_smul, map_neg, neg_neg, inv_zpow',
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul])
    (fun μ i => by
      rw [← op_mul, ← op_mul, ← op_smul, Uq.K_mul_E, smul_smul, map_neg, inv_zpow', neg_neg,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul])
    (fun i => by
      rw [← op_mul, ← op_mul, ← op_sub, ← op_sub, ← op_smul, neg_neg, Uq.E_mul_F_sub, inv_pow,
        inv_inv, ← neg_sub ((q ^ C.d i : kˣ) : k), inv_neg, neg_smul, ← smul_neg, neg_sub])
    (fun i j h => by rw [← op_mul, ← op_mul, Uq.E_mul_F_comm h.symm])
    (fun i j h => by rw [inv_pow, qSerre_inv]; exact qSerre_op_eq_zero _ _ (Uq.qSerre_F h))
    (fun i j h => by rw [inv_pow, qSerre_inv]; exact qSerre_op_eq_zero _ _ (Uq.qSerre_E h))

/-- The value of `exchangeHom` at `E_i`. -/
private theorem exchangeHom_E (i : I) :
    exchangeHom k C q (Uq.E k q⁻¹ (RootDatum.rootLattice C) i) = op (Uq.F k q _ i) :=
  Uq.lift_E ..

/-- The value of `exchangeHom` at `F_i`. -/
private theorem exchangeHom_F (i : I) :
    exchangeHom k C q (Uq.F k q⁻¹ (RootDatum.rootLattice C) i) = op (Uq.E k q _ i) :=
  Uq.lift_F ..

/-- The value of `exchangeHom` at `K_μ`. -/
private theorem exchangeHom_K (μ : I →₀ ℤ) :
    exchangeHom k C q (Uq.K k q⁻¹ (RootDatum.rootLattice C) μ) = op (Uq.K k q _ (-μ)) :=
  Uq.lift_K ..

/-- Applied twice, the map gives the identity. -/
private theorem exchangeHom_exchangeHom (x : Uq k q (RootDatum.rootLattice C)) :
    unop (exchangeHom k C q (unop (exchangeHom k C q⁻¹ x))) = x := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    exact congrArg unop ((congrArg (exchangeHom k C q) (congrArg unop
      ((exchangeHom k C q⁻¹).commutes r))).trans ((exchangeHom k C q).commutes r))
  | E i =>
    exact congrArg unop ((congrArg (exchangeHom k C q) (congrArg unop
      (exchangeHom_E k C q⁻¹ i))).trans (exchangeHom_F k C q i))
  | F i =>
    exact congrArg unop ((congrArg (exchangeHom k C q) (congrArg unop
      (exchangeHom_F k C q⁻¹ i))).trans (exchangeHom_E k C q i))
  | K μ =>
    refine (congrArg unop ((congrArg (exchangeHom k C q) (congrArg unop
      (exchangeHom_K k C q⁻¹ μ))).trans (exchangeHom_K k C q (-μ)))).trans ?_
    rw [neg_neg, unop_op]
  | add x y hx hy =>
    refine (congrArg (fun z => unop (exchangeHom k C q (unop z)))
      (map_add (exchangeHom k C q⁻¹) x y)).trans ?_
    rw [unop_add, map_add, unop_add, hx, hy]
  | mul x y hx hy =>
    refine (congrArg (fun z => unop (exchangeHom k C q (unop z)))
      (map_mul (exchangeHom k C q⁻¹) x y)).trans ?_
    rw [unop_mul, map_mul, unop_mul, hx, hy]

/-- The anti-isomorphism from the official quantum group at `q⁻¹` to the one at `q` that exchanges
`E_i` and `F_i` and inverts the `K_μ`. -/
def exchange :
    Uq k q⁻¹ (RootDatum.rootLattice C) ≃ₐ[k] (Uq k q (RootDatum.rootLattice C))ᵐᵒᵖ :=
  AlgEquiv.ofBijective (exchangeHom k C q)
    ⟨Function.LeftInverse.injective (g := fun y => unop (exchangeHom k C q⁻¹ (unop y)))
      fun x => exchangeHom_exchangeHom k C q⁻¹ x,
      fun y => ⟨unop (exchangeHom k C q⁻¹ (unop y)),
        unop_injective (exchangeHom_exchangeHom k C q (unop y))⟩⟩

/-- The image of `E_i`. -/
@[simp]
theorem exchange_E (i : I) :
    exchange k C q (Uq.E k q⁻¹ (RootDatum.rootLattice C) i) = op (Uq.F k q _ i) :=
  exchangeHom_E k C q i

/-- The image of `F_i`. -/
@[simp]
theorem exchange_F (i : I) :
    exchange k C q (Uq.F k q⁻¹ (RootDatum.rootLattice C) i) = op (Uq.E k q _ i) :=
  exchangeHom_F k C q i

/-- The image of `K_μ`. -/
@[simp]
theorem exchange_K (μ : I →₀ ℤ) :
    exchange k C q (Uq.K k q⁻¹ (RootDatum.rootLattice C) μ) = op (Uq.K k q _ (-μ)) :=
  exchangeHom_K k C q μ

/-- The elements of the torus form a submonoid. -/
private def torus : Submonoid (Uq k q (RootDatum.rootLattice C)) where
  carrier := Set.range (Uq.K k q (RootDatum.rootLattice C))
  mul_mem' := by
    rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
    exact ⟨μ + ν, (Uq.K_mul_K μ ν).symm⟩
  one_mem' := ⟨0, Uq.K_zero⟩

/-- The elements of the torus commute. -/
private theorem torus_commute : ∀ x ∈ torus k C q, ∀ y ∈ torus k C q, Commute x y := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩
  exact Uq.K_comm μ ν

/-- The values of the official root vectors under the anti-isomorphism. -/
private theorem exchange_lift (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    exchange k C q (FreeAlgebra.lift k (Sum.elim (Uq.E k q⁻¹ (RootDatum.rootLattice C))
      (Sum.elim (Uq.F k q⁻¹ (RootDatum.rootLattice C))
        (Sum.elim (fun i => Uq.K k q⁻¹ (RootDatum.rootLattice C) (Finsupp.single i 1))
          fun i => Uq.K k q⁻¹ (RootDatum.rootLattice C) (Finsupp.single i (-1))))) x) =
      valueOp (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) x := by
  refine AlgHom.congr_fun (φ₁ := (exchange k C q).toAlgHom.comp (FreeAlgebra.lift k _))
    (FreeAlgebra.hom_ext (funext fun s => ?_)) x
  rcases s with i | i | i | i <;> simp [valueOp]

variable [DecidableEq I] (w : List I)

/-- The anti-isomorphism takes the root vectors `E_γ` at `q⁻¹` to the root vectors `F_γ` at `q`. -/
theorem exchange_posRootVector (r : Fin w.length) :
    exchange k C q (Uq.posRootVector k q⁻¹ C w r) = op (Uq.negRootVector k q C w r) :=
  (exchange_lift k C q _).trans (valueOp_foldr C q (torus_commute k C q) _ (Sum.inl _)
    (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)

/-- The anti-isomorphism takes the root vectors `F_γ` at `q⁻¹` to the root vectors `E_γ` at `q`. -/
theorem exchange_negRootVector (r : Fin w.length) :
    exchange k C q (Uq.negRootVector k q⁻¹ C w r) = op (Uq.posRootVector k q C w r) :=
  (exchange_lift k C q _).trans (valueOp_foldr C q (torus_commute k C q) _ (Sum.inr _)
    (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)

end Exchange

variable {X : Type*} [AddCommGroup X] (R : Canon.RootDatum C.toOther X) (w : List I)

/-- **Monomials of the R-matrix.** For every root datum, word, field and `q`, the monomial
`F_1^(m_1) ⋯ F_t^(m_t)` by which the R-matrix of the proof acts is the image of the official
monomial `E_t^(m_t) ⋯ E_1^(m_1)` at `q⁻¹` under the anti-isomorphism that exchanges the `E_i` and
the `F_i`. -/
theorem rMatrixMonomialF_eq (m : Fin w.length → ℕ) :
    Canon.QuantumGroup.rMatrixMonomialF R q w m =
      RootVector.toRootDatum C R q (unop (exchange k C q (Uq.posDividedMonomial k q⁻¹ C w m))) := by
  simp only [Canon.QuantumGroup.rMatrixMonomialF, Uq.posDividedMonomial, map_list_prod,
    List.map_reverse, List.map_ofFn, Function.comp_def, dividedPowerB, map_smul, map_pow,
    Ring.inverse_eq_inv', otherQFactorial_eq, CartanDatum.toOther_d, exchange_posRootVector,
    RootVector.rootVectorF_eq, unop_list_prod, List.reverse_reverse, unop_smul, unop_pow, unop_op,
    inv_pow, qFactorial_inv]

/-- **Monomials of the R-matrix.** For every root datum, word, field and `q`, the monomial
`E_1^(m_1) ⋯ E_t^(m_t)` by which the R-matrix of the proof acts is the image of the official
monomial `F_t^(m_t) ⋯ F_1^(m_1)` at `q⁻¹` under the anti-isomorphism that exchanges the `E_i` and
the `F_i`. -/
theorem rMatrixMonomialE_eq (m : Fin w.length → ℕ) :
    Canon.QuantumGroup.rMatrixMonomialE R q w m =
      RootVector.toRootDatum C R q (unop (exchange k C q (Uq.negDividedMonomial k q⁻¹ C w m))) := by
  simp only [Canon.QuantumGroup.rMatrixMonomialE, Uq.negDividedMonomial, map_list_prod,
    List.map_reverse, List.map_ofFn, Function.comp_def, dividedPowerB, map_smul, map_pow,
    Ring.inverse_eq_inv', otherQFactorial_eq, CartanDatum.toOther_d, exchange_negRootVector,
    RootVector.rootVectorE_eq, unop_list_prod, List.reverse_reverse, unop_smul, unop_pow, unop_op,
    inv_pow, qFactorial_inv]

/-- The official monomial in the same half has the same factors in the opposite order. So the two
agree when the root vectors with a non-zero exponent commute, in particular when there is only one
of them. -/
theorem rMatrixMonomialF_eq_of_commute {m : Fin w.length → ℕ}
    (h : ∀ r s, m r ≠ 0 → m s ≠ 0 →
      Commute (Uq.negRootVector k q C w r) (Uq.negRootVector k q C w s)) :
    Canon.QuantumGroup.rMatrixMonomialF R q w m =
      RootVector.toRootDatum C R q (Uq.negDividedMonomial k q C w m) := by
  have hc : ∀ r s, Commute (dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector k q C w r) (m r))
      (dividedPowerB (q ^ C.d (w.get s)) (Uq.negRootVector k q C w s) (m s)) := fun r s => by
    rcases eq_or_ne (m r) 0 with hr | hr
    · simp [hr, dividedPowerB]
    rcases eq_or_ne (m s) 0 with hs | hs
    · simp [hs, dividedPowerB]
    exact (((h r s hr hs).pow_pow _ _).smul_left _).smul_right _
  rw [Uq.negDividedMonomial, (List.reverse_perm _).prod_eq' (List.pairwise_reverse.2
    (List.pairwise_ofFn.2 fun r s _ => (hc r s).symm))]
  simp only [Canon.QuantumGroup.rMatrixMonomialF, map_list_prod, List.map_ofFn, Function.comp_def,
    dividedPowerB, map_smul, map_pow, Ring.inverse_eq_inv', otherQFactorial_eq,
    CartanDatum.toOther_d, RootVector.rootVectorF_eq]

section Example

/-- The braid operator of a neighbour with a simple bond. -/
private theorem braidSubst_F_of_cartan {I : Type*} [DecidableEq I] {C : CartanDatum I} {i j : I}
    (hij : j ≠ i) (ha : C.cartan i j = -1) (hd : C.d i = 1) :
    braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inl j)) * FreeAlgebra.ι k (Sum.inr (Sum.inl i)) -
        (q : k) • (FreeAlgebra.ι k (Sum.inr (Sum.inl i)) *
          FreeAlgebra.ι k (Sum.inr (Sum.inl j))) := by
  simp [braidSubst, hij, ha, hd, Finset.sum_range_succ, dividedPowerB, qFactorial, sub_eq_add_neg]

/-- The value of a braid operator at its own generator. -/
private theorem braidSubst_F_self {I : Type*} [DecidableEq I] {C : CartanDatum I} (i : I) :
    braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) =
      -(FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) * FreeAlgebra.ι k (Sum.inl i)) := by
  simp [braidSubst]

variable (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)

/-- The vector representation of the quantum group of type `A_2`. -/
private def vectorRep :
    Uq k q (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  TypeAVector.rep q q (zpow_one q).symm hq (TypeAVector.isWeightExp_rootExp 2)

/-- Its value at `E_i`. -/
private theorem vectorRep_E (i : Fin 2) :
    vectorRep q hq (Uq.E k q _ i) = TypeAVector.E k i := by
  rw [vectorRep, TypeAVector.rep, Uq.lift_E]

/-- Its value at `F_i`. -/
private theorem vectorRep_F (i : Fin 2) :
    vectorRep q hq (Uq.F k q _ i) = TypeAVector.F k i := by
  rw [vectorRep, TypeAVector.rep, Uq.lift_F]

/-- Its value at `K_μ`. -/
private theorem vectorRep_K (μ : Fin 2 →₀ ℤ) :
    vectorRep q hq (Uq.K k q _ μ) = TypeAVector.torus q fun a => TypeAVector.rootExp 2 a μ := by
  rw [vectorRep, TypeAVector.rep, Uq.lift_K]

/-- The last root vector of the word `s_1 s_2 s_1` acts as `F_2`. -/
private theorem vectorRep_negRootVector :
    vectorRep q hq (Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2) =
      Matrix.single 2 1 1 := by
  have ha : (CartanDatum.typeA 2).cartan 0 1 = -1 ∧ (CartanDatum.typeA 2).cartan 1 0 = -1 := by
    decide
  have hx : Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2 =
      FreeAlgebra.lift k (Sum.elim (Uq.E k q _) (Sum.elim (Uq.F k q _)
        (Sum.elim (fun i => Uq.K k q _ (Finsupp.single i 1))
          fun i => Uq.K k q _ (Finsupp.single i (-1)))))
       (braidSubst k q (CartanDatum.typeA 2) 0 (braidSubst k q (CartanDatum.typeA 2) 1
        (FreeAlgebra.ι k (Sum.inr (Sum.inl 0))))) := rfl
  rw [hx, braidSubst_F_of_cartan q (by decide) ha.2 rfl, map_sub, map_smul, map_mul, map_mul,
    braidSubst_F_self, braidSubst_F_of_cartan q (by decide) ha.1 rfl]
  have h : TypeAVector.rootExp 2 0 (Finsupp.single 0 1) = 1 := by
    rw [TypeAVector.rootExp_single]
    decide
  have hd : (Matrix.diagonal fun a => ((q : k) ^ TypeAVector.rootExp 2 a (Finsupp.single 0 1))⁻¹) *
      Matrix.single 0 1 (1 : k) = Matrix.single 0 1 (q : k)⁻¹ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h]
  simp [vectorRep_E, vectorRep_F, vectorRep_K, TypeAVector.E, TypeAVector.F, TypeAVector.torus, hd]

/-- In type `A_2`, for the reduced word `s_1 s_2 s_1` of the longest element and the exponents
`1, 0, 1`, the monomial of the proof is `F_1 F_2` and the official one is `F_2 F_1`; they differ for
every `q` with `q ^ 2 ≠ 1`. -/
theorem rMatrixMonomialF_ne (hq : q ^ 2 ≠ 1) :
    Canon.QuantumGroup.rMatrixMonomialF (CartanDatum.typeA 2).toOther.rootLattice q [0, 1, 0]
        ![1, 0, 1] ≠
      RootVector.toRootDatum (CartanDatum.typeA 2) _ q
        (Uq.negDividedMonomial k q (CartanDatum.typeA 2) [0, 1, 0] ![1, 0, 1]) := by
  intro h
  have hq' : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun h0 => hq <| by
    rw [pow_two]
    nth_rewrite 2 [Units.ext (sub_eq_zero.1 h0)]
    exact mul_inv_cancel q
  have h1 : Uq.otherEquiv (CartanDatum.typeA 2) q
        (Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 0 *
          Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2) =
      Uq.otherEquiv (CartanDatum.typeA 2) q
        (Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2 *
          Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 0) := by
    simpa [Canon.QuantumGroup.rMatrixMonomialF, Uq.negDividedMonomial, dividedPowerB,
      RootVector.rootVectorF_eq, RootVector.toRootDatum_rootLattice, List.ofFn_succ,
      otherQFactorial_eq] using h
  have h2 := congrArg (vectorRep q hq') ((Uq.otherEquiv (CartanDatum.typeA 2) q).injective h1)
  have h3 : Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 0 = Uq.F k q _ 0 := by
    simp [Uq.negRootVector, rootVectorF]
  rw [map_mul, map_mul, vectorRep_negRootVector, h3, vectorRep_F] at h2
  simpa [TypeAVector.F] using congrFun (congrFun h2 2) 0

end Example

end Published2.Links.RMatrixMonomial
