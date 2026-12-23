import Canon.Lemmas.LanglandsStatement.MonodromicDual
import Canon.Lemmas.LanglandsStatement.StandardModules
import Canon.Lemmas.LanglandsStatement.WeylEuler
import Mathlib.Data.Finsupp.Weight

/-!
# The Euler element on the standard modules of a hyperbolic decomposition

Let all weights `a i` be non-zero integers and `S` the attracting coordinates, those of positive
weight. On the standard module of `S` the Euler element multiplies the monomial `t^m` by
`Σ |a_i| m_i` plus a constant, so each eigenspace is finite-dimensional, the dual of the transposed
standard module of the repelling coordinates is the product of the eigenspaces, and the span of its
eigenvectors is the image of the standard module of `S` under the pairing.

## Main results

* `Monodromic.Weyl.eigenSpan_dualModule`: the image of the pairing is the span of the eigenvectors.
* `Monodromic.Weyl.subsingleton_ext_standardModule`: vanishing into the dual gives vanishing into
  the standard module, for monodromic modules.
-/

noncomputable section

open MvPolynomial MulOpposite CategoryTheory Abelian

universe u v

namespace Monodromic.Weyl

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] (a : ι → ℤ)

/-- The attracting coordinates: those of positive weight. -/
def attracting : ι → Bool := fun i => decide (0 < a i)

/-- The weighted degree of an exponent, with the absolute values of the weights. -/
def weightDegree (m : ι →₀ ℕ) : ℕ := ∑ i, (a i).natAbs * m i

/-- The eigenvalue on the constant monomial: minus the sum of the negative weights. -/
def baseWeight : ℕ := ∑ i, if 0 < a i then 0 else (a i).natAbs

/-- Each eigenvalue occurs on finitely many monomials. -/
theorem finite_weightDegree (ha : ∀ i, a i ≠ 0) (l : ℕ) :
    {m : ι →₀ ℕ | weightDegree a m = l}.Finite := by
  classical
  refine (Finsupp.finite_of_degree_le (σ := ι) l).subset fun m hm => ?_
  change m.degree ≤ l
  rw [← show weightDegree a m = l from hm, Finsupp.degree_eq_sum, weightDegree]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 (ha i))

/-- The transposed Euler element multiplies each monomial of the repelling standard module by its
eigenvalue. -/
theorem standardAction_transpose_euler (m : ι →₀ ℕ) :
    standardAction (fun i => !attracting a i)
        (unop (WeylAlgebra.transposeHom k ι (euler fun i => (a i : k)))) (monomial m 1) =
      ((weightDegree a m + baseWeight a : ℕ) : k) • monomial m (1 : k) := by
  classical
  have hone : ∀ i, MvPolynomial.X i * pderiv i (monomial m (1 : k)) = (m i : k) • monomial m 1 := by
    intro i
    rcases Nat.eq_zero_or_pos (m i) with h | h
    · simp [pderiv_monomial, h]
    · rw [pderiv_monomial, one_mul, MvPolynomial.X, monomial_mul, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h), smul_monomial, smul_eq_mul, mul_one]
  have hterm : ∀ i, standardAction (fun i => !attracting a i)
      (unop (WeylAlgebra.transposeHom k ι ((a i : k) • (WeylAlgebra.X i * WeylAlgebra.D i))))
      (monomial m 1) =
      ((((a i).natAbs * m i + if 0 < a i then 0 else (a i).natAbs : ℕ)) : k) •
        monomial m (1 : k) := by
    intro i
    rw [map_smul, unop_smul, map_mul, unop_mul, transpose_X, transpose_D, map_smul, map_mul,
      map_neg, standardAction_X, standardAction_D, LinearMap.smul_apply, Module.End.mul_apply,
      LinearMap.neg_apply]
    by_cases h : 0 < a i
    · have habs : ((a i).natAbs : k) = (a i : k) := by
        rw [← Int.cast_natCast (R := k), Int.natAbs_of_nonneg h.le]
      simp only [attracting, h, decide_true, Bool.not_true, standardX, standardD,
        Bool.false_eq_true,
        if_false, LinearMap.mulLeft_apply, LinearMap.neg_apply, Derivation.coeFn_coe,
        mul_neg, neg_neg, hone, smul_smul, if_true, add_zero, Nat.cast_mul, habs]
    · have habs : ((a i).natAbs : k) = -(a i : k) := by
        rw [← Int.cast_natCast (R := k), Int.ofNat_natAbs_of_nonpos (not_lt.1 h), Int.cast_neg]
      simp only [attracting, h, decide_false, Bool.not_false, standardX, standardD, if_true,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, mul_one, if_false, hone]
      rw [Nat.cast_add, Nat.cast_mul, habs]
      module
  rw [euler, map_sum, Finset.unop_sum, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul, ← Nat.cast_sum,
    Finset.sum_add_distrib]
  rfl

/-- The dual of the repelling standard module as the product of its graded pieces. -/
def dualEquiv :
    dualModule (k := k) (fun i => !attracting a i) ≃+
      ∀ l : ℕ, ({m : ι →₀ ℕ // weightDegree a m = l} → k) where
  toFun x := fun l m => (show MvPolynomial ι k →ₗ[k] k from x) (monomial m.1 1)
  invFun f := (MvPolynomial.basisMonomials ι k).constr k fun m => f (weightDegree a m) ⟨m, rfl⟩
  left_inv x := linearMap_ext fun m => by
    rw [← show (MvPolynomial.basisMonomials ι k) m = monomial m 1 by simp]
    exact (MvPolynomial.basisMonomials ι k).constr_basis k _ m
  right_inv f := funext fun l => funext fun ⟨m, hm⟩ => by
    subst hm
    change ((MvPolynomial.basisMonomials ι k).constr k _) (monomial m 1) = _
    rw [← show (MvPolynomial.basisMonomials ι k) m = monomial m 1 by simp]
    exact (MvPolynomial.basisMonomials ι k).constr_basis k _ m
  map_add' _ _ := rfl

/-- The Euler element on the factors of the product. -/
theorem dualEquiv_euler (x : dualModule (k := k) (fun i => !attracting a i)) (l : ℕ) :
    dualEquiv a ((euler fun i => (a i : k)) • x) l =
      ((l + baseWeight a : ℕ) : k) • dualEquiv a x l := by
  funext ⟨m, hm⟩
  subst hm
  change (show MvPolynomial ι k →ₗ[k] k from x) (standardAction _ _ (monomial m 1)) = _
  rw [standardAction_transpose_euler, map_smul]
  rfl

/-- Scalars on the factors of the product. -/
theorem dualEquiv_algebraMap (c : k) (x : dualModule (k := k) (fun i => !attracting a i))
    (l : ℕ) :
    dualEquiv a (algebraMap k (WeylAlgebra k ι) c • x) l = c • dualEquiv a x l := by
  funext ⟨m, hm⟩
  subst hm
  change (show MvPolynomial ι k →ₗ[k] k from x) (standardAction _ _ (monomial m 1)) = _
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op, AlgHom.commutes,
    Module.algebraMap_end_apply, map_smul]
  rfl

variable [CharZero k]

/-- The span of the eigenvectors in the dual of the repelling standard module is the image of the
attracting one. -/
theorem eigenSpan_dualModule (ha : ∀ i, a i ≠ 0)
    (x : dualModule (k := k) (fun i => !attracting a i)) :
    x ∈ eigenSpan k (euler fun i => (a i : k)) (dualModule (k := k) fun i => !attracting a i) ↔
      ∃ f : MvPolynomial ι k, pairing f = (show MvPolynomial ι k →ₗ[k] k from x) := by
  classical
  rw [mem_eigenSpan_iff (isEuler_euler _) (w := fun l : ℕ => ((l + baseWeight a : ℕ) : k))
    (fun l l' h => by simpa using h) (dualEquiv a) (dualEquiv_euler a) (dualEquiv_algebraMap a)]
  constructor
  · intro hfin
    set g : MvPolynomial ι k →ₗ[k] k := show MvPolynomial ι k →ₗ[k] k from x
    have hm : {m : ι →₀ ℕ | g (monomial m 1) ≠ 0}.Finite := by
      refine (hfin.biUnion fun l _ => finite_weightDegree a ha l).subset fun m hm => ?_
      refine Set.mem_biUnion (x := weightDegree a m) ?_ rfl
      exact fun h => hm (congrFun h ⟨m, rfl⟩)
    refine ⟨∑ m ∈ hm.toFinset, monomial m (g (monomial m 1) / monomialNorm m), ?_⟩
    refine linearMap_ext fun m => ?_
    have hn : monomialNorm (k := k) m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (Nat.cast_ne_zero.2 (m i).factorial_ne_zero)
    have hterm : ∀ p : ι →₀ ℕ, pairing (monomial p (g (monomial p 1) / monomialNorm p))
        (monomial m (1 : k)) = if m = p then g (monomial m 1) else 0 := by
      intro p
      rw [show monomial p (g (monomial p 1) / monomialNorm p) =
          (g (monomial p 1) / monomialNorm (k := k) p) • monomial p (1 : k) by
          rw [smul_monomial, smul_eq_mul, mul_one],
        map_smul, LinearMap.smul_apply, pairing_monomial, coeff_monomial, smul_eq_mul]
      rcases eq_or_ne m p with rfl | h
      · rw [if_pos rfl, if_pos rfl, mul_one, div_mul_cancel₀ _ hn]
      · rw [if_neg h, if_neg h, mul_zero, mul_zero]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (not_not.1 fun hne => h (hm.mem_toFinset.2 hne)).symm
  · rintro ⟨f, hf⟩
    refine ((f.support.finite_toSet).image (weightDegree a)).subset fun l hl => ?_
    by_contra h
    refine hl (funext fun ⟨m, hm⟩ => ?_)
    subst hm
    change (show MvPolynomial ι k →ₗ[k] k from x) (monomial m 1) = 0
    rw [← hf, f.as_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [show monomial p (coeff p f) = coeff p f • monomial p (1 : k) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, LinearMap.smul_apply, pairing_monomial, coeff_monomial,
      if_neg fun e : m = p => h ⟨p, hp, by rw [e]⟩, mul_zero, smul_zero]

/-- If a monodromic module has no `Ext` in a degree into the dual of the repelling standard module,
it has none into the attracting standard module. -/
theorem subsingleton_ext_standardModule (ha : ∀ i, a i ≠ 0) [Nonempty ι]
    {M : ModuleCat.{max u v} (WeylAlgebra k ι)}
    (hM : IsMonodromic k (euler fun i => (a i : k)) M) (n : ℕ)
    [Subsingleton (Ext M (dualModule (k := k) fun i => !attracting a i) n)] :
    Subsingleton (Ext M (standardModule (k := k) (attracting a)) n) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : (a i : k) ≠ 0 := Int.cast_ne_zero.2 (ha i)
  have hreg := eq_zero_of_mul_euler_sub_eq_zero (fun i => (a i : k)) hi
  have hbij := bijective_ext_eigenSpan (N := dualModule (k := k) fun i => !attracting a i)
    (isEuler_euler _) hreg (w := fun l : ℕ => ((l + baseWeight a : ℕ) : k))
    (fun l l' h => by simpa using h) (dualEquiv a) (dualEquiv_euler a) (dualEquiv_algebraMap a)
    hM n
  have hsub : Subsingleton (Ext M (ModuleCat.of _ (eigenSpan k (euler fun i => (a i : k))
      (dualModule (k := k) fun i => !attracting a i))) n) :=
    hbij.1.subsingleton
  let φ : standardModule (k := k) (attracting a) →ₗ[WeylAlgebra k ι]
      eigenSpan k (euler fun i => (a i : k)) (dualModule (k := k) fun i => !attracting a i) :=
    (pairingHom (attracting a)).hom.codRestrict _ fun f =>
      (eigenSpan_dualModule a ha _).2 ⟨f, rfl⟩
  have hφ : Function.Bijective φ := ⟨fun f g h => pairing_injective (congrArg Subtype.val h),
    fun y => by
      obtain ⟨f, hf⟩ := (eigenSpan_dualModule a ha y.1).1 y.2
      exact ⟨f, Subtype.ext hf⟩⟩
  let α : standardModule (k := k) (attracting a) ≅ ModuleCat.of _
      (eigenSpan k (euler fun i => (a i : k)) (dualModule (k := k) fun i => !attracting a i)) :=
    (LinearEquiv.ofBijective φ hφ).toModuleIso
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [← x.comp_mk₀_id, ← α.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Subsingleton.elim (x.comp (Ext.mk₀ α.hom) (add_zero n)) 0,
    Ext.zero_comp]

end Monodromic.Weyl
