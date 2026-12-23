/-
The Khovanov–Lauda–Rouquier algebras of a quiver over the reals are the operators between words.
-/
import Canon.Lemmas.KLR.Positivity.OperatorRep
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Form

/-!
# `1_j R(ν)_N 1_i` is the space of operators of degree `N`

Both spaces are counted by a permutation of the strands carrying `i` to `j` and a monomial, so the
entry from `i` to `j` of the faithful representation is a bijection between them.

* `KLRAlgebra.operatorEntryEquiv`: the isomorphism.
-/

open MvPolynomial QuantumGroup QuantumGroup.PositivityRoute

noncomputable section

universe w

namespace KLRAlgebra

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {ν : Multiset I}
  (c : I → I → ℤ)

/-- An element between two idempotents has only one entry. -/
theorem operatorEntry_eq_zero_of_ne {j i m : Seq ν} {N : ℤ}
    {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ idemGraded (orientedDatum Γ) c j i N) (h : m ≠ j) (i' : Seq ν) :
    operatorEntry Γ m i' a = 0 := by
  obtain ⟨h1, -⟩ := ha
  rw [← h1, mul_assoc, operatorEntry_mul]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [operatorEntry_idem, if_neg fun e => h e.1, zero_mul]

/-- An element between two idempotents with zero entry is zero. -/
theorem eq_zero_of_operatorEntry_eq_zero {j i : Seq ν} {N : ℤ}
    {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ idemGraded (orientedDatum Γ) c j i N) (h : operatorEntry Γ j i a = 0) : a = 0 := by
  classical
  refine quiverRep_injective Γ ?_
  rw [map_zero]
  refine LinearMap.ext fun F => ?_
  obtain ⟨h1, -⟩ := ha
  rw [← h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, LinearMap.zero_apply,
    quiverRep, factorRep_idem_apply, factorRep_idem_apply, Pi.single_eq_zero_iff]
  have h2 := DFunLike.congr_fun h (rename (seqPlace i).symm (F i))
  rw [operatorEntry_apply, rename_rename, Equiv.self_comp_symm, rename_id_apply,
    LinearMap.zero_apply, map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))] at h2
  exact h2

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2) (hc : ∀ x y, c x y = C.pairing x y)

/-- The colour preserving permutations of the variables are the permutations of the strands
carrying `i` to `j`. -/
def permVarEquiv (j i : Seq ν) :
    {u : Equiv.Perm (Var (seqWeight ν)) // ∀ x, (u x).1 = x.1} ≃
      {v : Equiv.Perm (Fin (Multiset.card ν)) // i.comp v⁻¹ = j} where
  toFun u := ⟨(seqPlace i).symm.trans (u.1.trans (seqPlace j)), seq_ext' fun b => by
    change i ((seqPlace i) (u.1.symm ((seqPlace j).symm b))) = j b
    have hu := u.2 (u.1.symm ((seqPlace j).symm b))
    rw [Equiv.apply_symm_apply] at hu
    rw [seq_seqPlace, ← hu, ← seq_seqPlace j, Equiv.apply_symm_apply]⟩
  invFun v := ⟨(seqPlace i).trans (v.1.trans (seqPlace j).symm), fun x => by
    simp only [Equiv.trans_apply]
    rw [← seq_seqPlace j ((seqPlace j).symm _), Equiv.apply_symm_apply, ← seq_seqPlace i x]
    refine (congrArg (fun s : Seq ν => s (v.1 (seqPlace i x))) v.2).symm.trans ?_
    change i (v.1.symm (v.1 (seqPlace i x))) = i (seqPlace i x)
    rw [Equiv.symm_apply_apply]⟩
  left_inv u := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv v := Subtype.ext (Equiv.ext fun b => by simp)

include hC hc in
/-- The degree of a basis element is that of its permutation of the variables and monomial. -/
theorem basisDegree_permVarEquiv (j i : Seq ν)
    (u : {u : Equiv.Perm (Var (seqWeight ν)) // ∀ x, (u x).1 = x.1})
    (e : Var (seqWeight ν) → ℕ) :
    basisDegree c i (permVarEquiv j i u).1
        (Finsupp.equivFunOnFinite.symm (e ∘ (seqPlace i).symm)) =
      permDegree C Sigma.fst (place (seqWord i)) (place (seqWord j)) u.1 +
        2 * ∑ x, (e x : ℤ) := by
  rw [basisDegree, invPairing, permDegree, sub_eq_neg_add, Finset.mul_sum,
    ← Equiv.sum_comp (seqPlace i) (fun b => _ * c (i b) (i b)), ← Equiv.sum_comp (seqPlace i)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (seqPlace i)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [permVarEquiv, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply,
      seq_seqPlace, hc, seqPlace_lt_iff]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [seq_seqPlace, hc, hC, mul_comm]

/-- The two counts of a degree of `1_j R(ν) 1_i` agree. -/
def degreeIndexEquiv (j i : Seq ν) (N : ℤ) :
    monomialIndex C Sigma.fst (place (seqWord i)) (place (seqWord j)) N ≃
      {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} where
  toFun z := ⟨((permVarEquiv j i z.1.1).1,
      Finsupp.equivFunOnFinite.symm (z.1.2 ∘ (seqPlace i).symm)),
    (permVarEquiv j i z.1.1).2, (basisDegree_permVarEquiv c C hC hc j i z.1.1 z.1.2).trans z.2⟩
  invFun q := ⟨((permVarEquiv j i).symm ⟨q.1.1, q.2.1⟩, ⇑q.1.2 ∘ seqPlace i), by
    refine (basisDegree_permVarEquiv c C hC hc j i _ _).symm.trans ?_
    rw [Equiv.apply_symm_apply, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Finsupp.equivFunOnFinite_symm_coe]
    exact q.2.2⟩
  left_inv z := Subtype.ext (Prod.ext ((permVarEquiv j i).symm_apply_apply z.1.1)
    (funext fun x => by simp))
  right_inv q := Subtype.ext (Prod.ext
    (congrArg Subtype.val ((permVarEquiv j i).apply_symm_apply ⟨q.1.1, q.2.1⟩))
    (Finsupp.ext fun b => by simp))

include hC hc in
/-- The components of `1_j R(ν) 1_i` have the dimensions of the spaces of operators. -/
theorem finrank_idemGraded_eq_gradedOperators
    [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))] (j i : Seq ν) (N : ℤ) :
    Module.finrank ℝ (idemGraded (orientedDatum (k := ℝ) Γ) c j i N) =
      Module.finrank ℝ (gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N) := by
  classical
  obtain ⟨b, hli, hb⟩ := exists_gradedBasis C hC (seqWord i) (seqWord j) N
  have := Fintype.ofFinite (monomialIndex C Sigma.fst (place (seqWord i)) (place (seqWord j)) N)
  rw [← hb, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, finrank_idemGraded_quiver]
  exact (Nat.card_congr (degreeIndexEquiv c C hC hc j i N)).symm

/-- The entry is injective on `1_j R(ν)_N 1_i`. -/
theorem operatorEntry_domRestrict_injective (j i : Seq ν) (N : ℤ) :
    Function.Injective
      ((operatorEntry Γ j i).domRestrict (idemGraded (orientedDatum (k := ℝ) Γ) c j i N)) := by
  intro a b h
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_operatorEntry_eq_zero Γ c (sub_mem a.2 b.2) ?_))
  rw [map_sub, sub_eq_zero]
  exact h

include hΓ hC hc in
/-- The entries of `1_j R(ν)_N 1_i` are all the operators of degree `N`. -/
theorem range_operatorEntry [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))] (j i : Seq ν)
    (N : ℤ) :
    LinearMap.range
        ((operatorEntry Γ j i).domRestrict (idemGraded (orientedDatum (k := ℝ) Γ) c j i N)) =
      gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N := by
  have : FiniteDimensional ℝ (gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N) :=
    finiteDimensional_gradedOperators C hC _ _ _
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact operatorEntry_mem_gradedOperators Γ C hΓ hC c hc a.2.2 j i
  · rw [← (LinearEquiv.ofInjective _ (operatorEntry_domRestrict_injective Γ c j i N)).finrank_eq]
    exact finrank_idemGraded_eq_gradedOperators Γ c C hC hc j i N

/-- **`1_j R(ν)_N 1_i` is the space of operators of degree `N` from `i` to `j`.** -/
def operatorEntryEquiv [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))] (j i : Seq ν) (N : ℤ) :
    idemGraded (orientedDatum (k := ℝ) Γ) c j i N ≃ₗ[ℝ]
      gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N :=
  (LinearEquiv.ofInjective _ (operatorEntry_domRestrict_injective Γ c j i N)).trans
    (LinearEquiv.ofEq _ _ (range_operatorEntry Γ c C hΓ hC hc j i N))

omit [Fintype I] in
include hΓ hC hc in
/-- The matrix `Q` of such a quiver is homogeneous for the pairing. -/
theorem isHomogeneous_orientedDatum_pairing : IsHomogeneous c (orientedDatum (k := ℝ) Γ) :=
  isHomogeneous_orientedDatum Γ c (fun x => by rw [hc, hC]) fun x y h => by
    rw [hc, pairing_eq_neg_arrows_add C h, hΓ x y h, hΓ y x (Ne.symm h)]
    push_cast
    ring

end KLRAlgebra

end
