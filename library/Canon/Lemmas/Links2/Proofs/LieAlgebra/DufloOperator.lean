import Canon.LieSuper.DufloOperator
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.LieSuper.DifferentialOperators
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.Links2.Proofs.LieAlgebra.Symmetrisation

/-!
# The Duflo–Kirillov map in coordinates

For a Lie algebra over a field of characteristic zero with a basis that is orthonormal for an
invariant symmetric form, the symmetric algebra is the algebra of polynomials in the basis vectors.
The operator `exp (∑ bₙ tr ((ad ∂) ^ n))` on polynomials is then the Duflo–Kirillov map on the
symmetric algebra.  Both are differential operators with constant coefficients, and such an
operator is determined by the functional that takes the constant coefficient of its value.

## Main results

* `Published2.Links.DufloOperator.modifiedBernoulli_eq`: the two sequences of modified Bernoulli
  numbers.
* `Published2.Links.DufloOperator.poly_dufloOperator`: the two operators.
* `Published2.Links.DufloOperator.exists_dufloOperator`: a Lie algebra for given structure
  constants.
-/

noncomputable section

open LieSuper LieSuper.UniversalEnveloping LieSuper.SuperSymmetricAlgebra MvPolynomial
open Canon.FiniteType.Weil

namespace Published2.Links.DufloOperator

/-- The two sequences of modified Bernoulli numbers are equal. -/
theorem modifiedBernoulli_eq (n : ℕ) :
    Canon.FiniteType.modifiedBernoulli n = modifiedBernoulli n := by
  have h : Canon.FiniteType.sinhHalfDivHalf = PowerSeries.sinhHalfDivHalf := by
    ext n
    rw [Canon.FiniteType.sinhHalfDivHalf, PowerSeries.sinhHalfDivHalf, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    split_ifs with h
    · rw [Odd.neg_pow h.add_one, one_div_pow]
      simp only [eq_ratCast, Rat.cast_id]
      field_simp
      ring
    · rw [Even.neg_pow (Nat.not_even_iff_odd.1 h).add_one, sub_self]
  rw [modifiedBernoulli, Canon.FiniteType.modifiedBernoulli, h, PowerSeries.coeff_smul, map_sum,
    smul_eq_mul]
  simp only [PowerSeries.coeff_smul, smul_eq_mul]

variable {k L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {h : LieSuperalgebraB k L}

/-- The product of a list of elements of a Lie algebra in its symmetric algebra. -/
abbrev word (h : LieSuperalgebraB k L) (l : List L) : SuperSymmetricAlgebra h :=
  (l.map (SuperSymmetricAlgebra.ι h)).prod

/-- The differential operator of a functional on a product of elements depends only on the values
of the functional at products of at most as many elements. -/
theorem diffOp_congr (h0 : ∀ x, x ∈ h.part 0) (l : List L) {F G : SuperSymmetricAlgebra h →ₗ[k] k}
    (hFG : ∀ l' : List L, l'.length ≤ l.length → F (word h l') = G (word h l')) :
    diffOp h F (word h l) = diffOp h G (word h l) := by
  induction l generalizing F G with
  | nil =>
    have h1 : F 1 = G 1 := hFG [] le_rfl
    rw [word, List.map_nil, List.prod_nil, diffOp_one, diffOp_one, h1]
  | cons y l ih =>
    rw [word, List.map_cons, List.prod_cons, diffOp_ι_mul_of_even _ (h0 y),
      diffOp_ι_mul_of_even _ (h0 y),
      ih (F := F ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι h y))
        (G := G ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι h y))
        fun l' hl' => hFG (y :: l') (Nat.succ_le_succ hl'),
      ih fun l' hl' => hFG l' (hl'.trans (Nat.le_succ _))]

/-- The orders of vanishing of two functionals add up under convolution. -/
theorem convolve_eq_zero (h0 : ∀ x, x ∈ h.part 0) (l : List L) {p q : ℕ}
    {F G : SuperSymmetricAlgebra h →ₗ[k] k} (hF : ∀ l' : List L, l'.length < p → F (word h l') = 0)
    (hG : ∀ l' : List L, l'.length < q → G (word h l') = 0) (hl : l.length < p + q) :
    convolve (LieSuperalgebraB.abelian h.part h.isCompl) F G (word h l) = 0 := by
  induction l generalizing p q F G with
  | nil =>
    rw [word, List.map_nil, List.prod_nil, convolve_one]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact mul_eq_zero_of_right _ (hG [] (by simpa using hl))
    · exact mul_eq_zero_of_left (hF [] hp) _
  | cons y l ih =>
    have hy : y ∈ (LieSuperalgebraB.abelian h.part h.isCompl).part 0 := h0 y
    rw [List.length_cons] at hl
    rw [word, List.map_cons, List.prod_cons, convolve_ι_mul_of_even _ _ hy,
      ih (p := p - 1) (q := q) (F := F ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι h y))
        (fun l' hl' => hF (y :: l') (by rw [List.length_cons]; omega)) hG (by omega),
      ih (p := p) (q := q - 1) (G := G ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι h y))
        hF (fun l' hl' => hG (y :: l') (by rw [List.length_cons]; omega)) (by omega), add_zero]

/-- The `n`-th convolution power of a functional without constant term vanishes at products of
fewer than `n` elements. -/
theorem convPow_eq_zero (h0 : ∀ x, x ∈ h.part 0) {F : SuperSymmetricAlgebra h →ₗ[k] k}
    (hF : F 1 = 0) (n : ℕ) (l : List L) (hl : l.length < n) :
    convPow (LieSuperalgebraB.abelian h.part h.isCompl) F n (word h l) = 0 := by
  induction n generalizing l with
  | zero => exact absurd hl (Nat.not_lt_zero _)
  | succ n ih =>
    rw [convPow_succ]
    refine convolve_eq_zero h0 l (p := 1) (q := n) (fun l' hl' => ?_) ih (by omega)
    obtain rfl : l' = [] := List.length_eq_zero_iff.1 (by omega)
    exact hF

/-- The polynomial map `x ↦ (ad x)ⁿ` vanishes at products of other than `n` elements. -/
theorem adPow_eq_zero (h0 : ∀ x, x ∈ h.part 0) (n m : ℕ) (y : Fin m → L) (hnm : n ≠ m) :
    adPow h n (List.ofFn fun i => SuperSymmetricAlgebra.ι h (y i)).prod = 0 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnm.symm
    rw [List.ofFn_succ, List.prod_cons]
    exact convPow_zero_ι_mul _ _ _
  | succ n ih =>
    rcases m with _ | m
    · rw [List.ofFn_zero, List.prod_nil]
      exact convPow_succ_one bracket_linearPart_one n
    · rw [adPow, convPow_succ]
      refine (convolve_linearPart_prod (bracket_eq_zero h) h.bracket _ m y fun i => h0 _).trans ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      exact mul_eq_zero_of_right _ (ih m _ fun e => hnm (congrArg _ e))

variable {β : Type*} (h0 : ∀ x, x ∈ h.part 0) (b : Module.Basis β k L)

/-- The symmetric algebra of a Lie algebra with a basis as polynomials in the basis vectors. -/
def poly : SuperSymmetricAlgebra h ≃ₐ[k] MvPolynomial β k :=
  (equivSymmetricAlgebra h0).trans (SymmetricAlgebra.equivMvPolynomial b)

/-- A basis vector as a polynomial. -/
theorem poly_ι_basis (i : β) : poly h0 b (SuperSymmetricAlgebra.ι h (b i)) = X i := by
  rw [poly, AlgEquiv.trans_apply, equivSymmetricAlgebra_ι,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- A product of basis vectors in the symmetric algebra. -/
abbrev basisWord {m : ℕ} (a : Fin m → β) : SuperSymmetricAlgebra h :=
  word h (List.ofFn fun i => b (a i))

/-- A product of basis vectors as a polynomial. -/
theorem poly_basisWord {m : ℕ} (a : Fin m → β) :
    poly h0 b (basisWord (h := h) b a) = ∏ i, X (a i) := by
  rw [basisWord, word, map_list_prod, List.map_map, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => poly_ι_basis h0 b (a i)

include h0 in
/-- Linear maps on the symmetric algebra that agree on the products of basis vectors are equal. -/
theorem ext_basisWord {M : Type*} [AddCommGroup M] [Module k M]
    {S T : SuperSymmetricAlgebra h →ₗ[k] M}
    (hST : ∀ (m : ℕ) (a : Fin m → β), S (basisWord b a) = T (basisWord b a)) : S = T := by
  refine ((basisMonomials β k).map (poly h0 b).symm.toLinearEquiv).ext fun m => ?_
  obtain ⟨n, a, rfl⟩ := MetrisedConstants.exists_eq_sum_single m
  have h : (basisMonomials β k).map (poly h0 b).symm.toLinearEquiv
      (∑ i, Finsupp.single (a i) 1) = basisWord b a :=
    (poly h0 b).symm_apply_eq.2 ((MetrisedConstants.prod_X_eq_monomial a).symm.trans
      (poly_basisWord h0 b a).symm)
  rw [h, hST]

variable [Fintype β]

/-- An element of the Lie algebra as a polynomial. -/
theorem poly_ι (x : L) : poly h0 b (SuperSymmetricAlgebra.ι h x) = ∑ i, b.coord i x • X i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, poly_ι_basis, b.coord_apply]

/-- The constant coefficient of a polynomial is the counit. -/
theorem constantCoeff_poly (u : SuperSymmetricAlgebra h) :
    constantCoeff (poly h0 b u) = counit (LieSuperalgebraB.abelian h.part h.isCompl) u := by
  induction u using UniversalEnveloping.induction_left with
  | one => simp only [map_one]
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul r u hu => rw [map_smul, constantCoeff_smul, hu, map_smul]
  | ι_mul y u hu =>
    rw [map_mul, map_mul, map_mul, counit_ι, zero_mul, poly_ι h0 b y]
    simp

/-- The derivative in the direction of a basis vector is the operator of a coordinate. -/
theorem poly_diffOp_coord (i : β) (u : SuperSymmetricAlgebra h) :
    poly h0 b (diffOp h (b.coord i ∘ₗ linearPart h) u) = pderiv i (poly h0 b u) := by
  classical
  induction u using UniversalEnveloping.induction_left with
  | one =>
    rw [diffOp_one, LinearMap.comp_apply, linearPart_one, map_zero, zero_smul, map_zero, map_one,
      Derivation.map_one_eq_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul r u hu => rw [map_smul, map_smul, hu, map_smul, Derivation.map_smul]
  | ι_mul y u hu =>
    have hy : pderiv i (poly h0 b (SuperSymmetricAlgebra.ι h y)) = C (b.coord i y) := by
      rw [poly_ι]
      simp [Pi.single_apply, smul_eq_C_mul]
    rw [diffOp_linearForm_ι_mul_of_even _ (h0 y), map_add, map_smul, map_mul, hu, map_mul,
      Derivation.leibniz, hy]
    simp only [smul_eq_mul, smul_eq_C_mul]
    ring

variable (g : MetrisedConstants k β) (hg : ∀ i j, h.bracket (b i) (b j) = ∑ c, g.f i j c • b c)

/-- The convolution of the adjoint action with a map is a sum over the basis of derivatives. -/
theorem convolve_bracket (H : SuperSymmetricAlgebra h →ₗ[k] Module.End k L)
    (u : SuperSymmetricAlgebra h) :
    convolve (LieSuperalgebraB.abelian h.part h.isCompl) (h.bracket ∘ₗ linearPart h) H u =
      ∑ i, h.bracket (b i) * H (diffOp h (b.coord i ∘ₗ linearPart h) u) := by
  have key : ∀ t, LinearMap.mul' k (Module.End k L)
      (TensorProduct.map (h.bracket ∘ₗ linearPart h) H t) =
      ∑ i, h.bracket (b i) * H (LinearMap.mul' k (SuperSymmetricAlgebra h) (TensorProduct.map
        (Algebra.linearMap k (SuperSymmetricAlgebra h) ∘ₗ b.coord i ∘ₗ linearPart h)
          LinearMap.id t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        Algebra.linearMap_apply, ← Algebra.smul_def, LinearMap.id_apply, map_smul, mul_smul_comm,
        ← smul_mul_assoc]
      rw [← Finset.sum_mul]
      simp only [← map_smul, ← map_sum, b.coord_apply, b.sum_repr]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add, Finset.sum_add_distrib]
  exact key _

omit [CharZero k] [Fintype β] in
/-- The derivative along a word commutes with the derivatives in the variables. -/
theorem wordDeriv_pderiv {n : ℕ} (w : Fin n → β) (i : β) (p : MvPolynomial β k) :
    MetrisedConstants.wordDeriv w (pderiv i p) = pderiv i (MetrisedConstants.wordDeriv w p) := by
  have h : Commute (MetrisedConstants.wordDeriv (R := k) w) (pderiv i).toLinearMap :=
    Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact LinearMap.ext fun p => pderiv_pderiv_swap _ i p
  exact LinearMap.congr_fun h.eq p

/-- The polynomial map `x ↦ (ad x)ⁿ` in coordinates. -/
theorem adPow_eq_sum (n : ℕ) (u : SuperSymmetricAlgebra h) :
    adPow h n u = ∑ w : Fin n → β,
      constantCoeff (MetrisedConstants.wordDeriv w (poly h0 b u)) •
        (List.ofFn fun i => h.bracket (b (w i))).prod := by
  induction n generalizing u with
  | zero =>
    rw [Fintype.sum_unique, List.ofFn_zero, List.prod_nil, MetrisedConstants.wordDeriv,
      List.ofFn_zero, List.prod_nil, Module.End.one_apply, constantCoeff_poly]
    exact (convPow_zero_apply _ u).trans (Algebra.algebraMap_eq_smul_one _)
  | succ n ih =>
    rw [adPow, convPow_succ, convolve_bracket b, ← (Fin.consEquiv fun _ => β).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← adPow, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [poly_diffOp_coord, wordDeriv_pderiv, mul_smul_comm, List.ofFn_succ, List.prod_cons,
      MetrisedConstants.wordDeriv, MetrisedConstants.wordDeriv, List.ofFn_succ, List.prod_cons]
    rfl

/-- The operators on polynomials that are differential operators of functionals. -/
def constOps : Subalgebra k (Module.End k (MvPolynomial β k)) where
  carrier := {T | ∃ F, ∀ u, poly h0 b (diffOp h F u) = T (poly h0 b u)}
  mul_mem' := by
    rintro S T ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨_, fun u => (congrArg (fun D => poly h0 b (D u)) (diffOp_comp_of_even h0 F G)).symm.trans
      ((hF _).trans (congrArg S (hG u)))⟩
  add_mem' := by
    rintro S T ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F + G, fun u => by
      rw [diffOp_add, LinearMap.add_apply, map_add, hF, hG, LinearMap.add_apply]⟩
  algebraMap_mem' r := ⟨r • (counit (LieSuperalgebraB.abelian h.part h.isCompl)).toLinearMap,
    fun u => by
      rw [diffOp_smul, diffOp_counit, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      rfl⟩

/-- A differential operator with constant coefficients is that of the functional which takes the
constant coefficient of its value. -/
theorem poly_diffOp_of_mem {T : Module.End k (MvPolynomial β k)} (hT : T ∈ constOps h0 b)
    {F : SuperSymmetricAlgebra h →ₗ[k] k} (hF : ∀ u, F u = constantCoeff (T (poly h0 b u)))
    (u : SuperSymmetricAlgebra h) : poly h0 b (diffOp h F u) = T (poly h0 b u) := by
  obtain ⟨G, hG⟩ := hT
  obtain rfl : F = G := LinearMap.ext fun u => by
    rw [hF, ← hG, constantCoeff_poly, counit_diffOp]
  exact hG u

variable [DecidableEq β]

omit [CharZero k] in
include hg in
/-- The matrix of the bracket with a basis vector. -/
theorem toMatrix_bracket (i : β) : LinearMap.toMatrixAlgEquiv b (h.bracket (b i)) = g.ad i := by
  ext c j
  rw [LinearMap.toMatrixAlgEquiv_apply, hg]
  simp [MetrisedConstants.ad, Finsupp.single_apply]

omit [CharZero k] in
include h0 hg in
/-- The trace of a product of brackets with basis vectors. -/
theorem supertrace_prod {n : ℕ} (w : Fin n → β) :
    h.supertrace (List.ofFn fun i => h.bracket (b (w i))).prod =
      (List.ofFn fun i => g.ad (w i)).prod.trace := by
  rw [supertrace_eq_trace_of_even _ _ h0, LinearMap.trace_eq_matrix_trace k b]
  refine congrArg Matrix.trace ((map_list_prod (LinearMap.toMatrixAlgEquiv b) _).trans ?_)
  rw [List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => toMatrix_bracket b g hg (w i))

include hg in
/-- The operator of the functional `x ↦ tr ((ad x)ⁿ)`. -/
theorem poly_diffOp_adPow (n : ℕ) (u : SuperSymmetricAlgebra h) :
    poly h0 b (diffOp h (h.supertrace ∘ₗ adPow h n) u) = g.wheelOp n (poly h0 b u) := by
  refine poly_diffOp_of_mem h0 b ?_ (fun u => ?_) u
  · refine Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ ?_) _
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact ⟨_, poly_diffOp_coord h0 b _⟩
  · rw [LinearMap.comp_apply, adPow_eq_sum h0 b, map_sum, MetrisedConstants.wheelOp,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, supertrace_prod h0 b g hg, LinearMap.smul_apply, constantCoeff_smul, smul_eq_mul,
      smul_eq_mul, mul_comm]

/-- The differential operator is additive in the functional. -/
theorem diffOp_sum {ι : Type*} (t : Finset ι) (F : ι → SuperSymmetricAlgebra h →ₗ[k] k) :
    diffOp h (∑ i ∈ t, F i) = ∑ i ∈ t, diffOp h (F i) :=
  map_sum (AddMonoidHom.mk' (diffOp h) diffOp_add) F t

/-- A product of a list as a product of a family. -/
theorem word_eq_ofFn (l : List L) :
    word h l = (List.ofFn fun i => SuperSymmetricAlgebra.ι h (l.get i)).prod := by
  conv_lhs => rw [word, ← List.ofFn_get l, List.map_ofFn]
  rfl

include h0 in
/-- The logarithm of the square root of the Duflo function, on a product of at most `m`
elements. -/
theorem dufloLog_word {m : ℕ} (l : List L) (hl : l.length ≤ m) :
    dufloLog h (word h l) = (∑ n ∈ Finset.range (m + 1),
      (modifiedBernoulli n : k) • (h.supertrace ∘ₗ adPow h n)) (word h l) := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single l.length, word_eq_ofFn]
  · exact byDegree_prod (bracket_eq_zero h) _ _ _
  · intro n _ hn
    rw [LinearMap.smul_apply, LinearMap.comp_apply, word_eq_ofFn, adPow_eq_zero h0 _ _ _ hn,
      map_zero, smul_zero]
  · intro hn
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hl)) hn

include h0 in
/-- The square root of the Duflo function, on a product of at most `m` elements. -/
theorem dufloSqrt_word [FiniteDimensional k L] {m : ℕ} (l : List L) (hl : l.length ≤ m) :
    dufloSqrt h (word h l) = (∑ j ∈ Finset.range (m + 1), (j.factorial : k)⁻¹ •
      convPow (LieSuperalgebraB.abelian h.part h.isCompl) (dufloLog h) j) (word h l) := by
  have h₁ : dufloSqrt h (word h l) = (∑ j ∈ Finset.Iic l.length, (j.factorial : k)⁻¹ •
      convPow (LieSuperalgebraB.abelian h.part h.isCompl) (dufloLog h) j) (word h l) := by
    rw [word_eq_ofFn]
    exact byDegree_prod (bracket_eq_zero h) _ _ _
  rw [h₁, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_subset (fun j hj => Finset.mem_range.2
    (Nat.lt_succ_of_le ((Finset.mem_Iic.1 hj).trans hl))) fun j _ hj => ?_
  rw [LinearMap.smul_apply, convPow_eq_zero h0 (dufloLog_one h) j l
    (not_le.1 fun e => hj (Finset.mem_Iic.2 e)), smul_zero]

omit [CharZero k] [Fintype β] [DecidableEq β] in
/-- The degree of a product of variables. -/
theorem degree_sum_single {m : ℕ} (a : Fin m → β) :
    (∑ i, Finsupp.single (a i) 1 : β →₀ ℕ).degree = m := by
  simp [map_sum]

/-- The operator `∑ bₙ tr ((ad ∂) ^ n)` on a product of variables. -/
theorem wheelsLog_prod_X {m : ℕ} (a : Fin m → β) :
    g.wheelsLog (∏ i, X (a i)) = ∑ n ∈ Finset.range (m + 1),
      (modifiedBernoulli n : k) • g.wheelOp n (∏ i, X (a i)) := by
  rw [MetrisedConstants.prod_X_eq_monomial]
  refine ((basisMonomials β k).constr_basis k _ _).trans ?_
  rw [degree_sum_single]
  exact Finset.sum_congr rfl fun n _ => by rw [modifiedBernoulli_eq, eq_ratCast]

/-- The operator `exp (∑ bₙ tr ((ad ∂) ^ n))` on a product of variables. -/
theorem duflo_prod_X {m : ℕ} (a : Fin m → β) :
    g.duflo (∏ i, X (a i)) = ∑ j ∈ Finset.range (m + 1),
      (j.factorial : k)⁻¹ • (g.wheelsLog ^ j) (∏ i, X (a i)) := by
  rw [MetrisedConstants.prod_X_eq_monomial]
  refine ((basisMonomials β k).constr_basis k _ _).trans ?_
  rw [degree_sum_single]
  exact Finset.sum_congr rfl fun n _ => by
    rw [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div]

include hg in
/-- The operator of the logarithm of the square root of the Duflo function. -/
theorem poly_diffOp_dufloLog (u : SuperSymmetricAlgebra h) :
    poly h0 b (diffOp h (dufloLog h) u) = g.wheelsLog (poly h0 b u) := by
  suffices e : (poly h0 b).toLinearMap ∘ₗ diffOp h (dufloLog h) =
      g.wheelsLog ∘ₗ (poly h0 b).toLinearMap from LinearMap.congr_fun e u
  refine ext_basisWord h0 b fun m a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diffOp_congr h0 _ fun l' hl' =>
    dufloLog_word h0 (m := m) l' (hl'.trans (List.length_ofFn).le), diffOp_sum, LinearMap.sum_apply,
    map_sum, AlgEquiv.toLinearMap_apply, poly_basisWord, wheelsLog_prod_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [diffOp_smul, LinearMap.smul_apply, map_smul, AlgEquiv.toLinearMap_apply,
    poly_diffOp_adPow h0 b g hg, poly_basisWord]

include hg in
/-- The powers of the operator of the logarithm of the square root of the Duflo function. -/
theorem poly_pow_diffOp_dufloLog (j : ℕ) (u : SuperSymmetricAlgebra h) :
    poly h0 b (((diffOp h (dufloLog h) : Module.End k (SuperSymmetricAlgebra h)) ^ j) u) =
      (g.wheelsLog ^ j) (poly h0 b u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      poly_diffOp_dufloLog h0 b g hg, ih]

include h0 in
/-- The operator of a convolution power is a power of the operator. -/
theorem diffOp_convPow (F : SuperSymmetricAlgebra h →ₗ[k] k) (j : ℕ) :
    diffOp h (convPow (LieSuperalgebraB.abelian h.part h.isCompl) F j) =
      (diffOp h F : Module.End k (SuperSymmetricAlgebra h)) ^ j := by
  induction j with
  | zero => exact diffOp_counit
  | succ j ih => rw [convPow_succ, ← diffOp_comp_of_even h0, ih, pow_succ, Module.End.mul_eq_comp]

include hg in
/-- The Duflo–Kirillov map in coordinates: the operator `exp (∑ bₙ tr ((ad ∂) ^ n))`. -/
theorem poly_dufloOperator [FiniteDimensional k L] (u : SuperSymmetricAlgebra h) :
    poly h0 b (dufloOperator h u) = g.duflo (poly h0 b u) := by
  suffices e : (poly h0 b).toLinearMap ∘ₗ dufloOperator h =
      g.duflo ∘ₗ (poly h0 b).toLinearMap from LinearMap.congr_fun e u
  refine ext_basisWord h0 b fun m a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dufloOperator, diffOp_congr h0 _ fun l' hl' =>
    dufloSqrt_word h0 (m := m) l' (hl'.trans (List.length_ofFn).le), diffOp_sum,
    LinearMap.sum_apply, map_sum, AlgEquiv.toLinearMap_apply, poly_basisWord, duflo_prod_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diffOp_smul, LinearMap.smul_apply, map_smul, AlgEquiv.toLinearMap_apply, diffOp_convPow h0,
    poly_pow_diffOp_dufloLog h0 b g hg, poly_basisWord]

/-- The operator `exp (∑ bₙ tr ((ad ∂) ^ n))` of structure constants is the Duflo–Kirillov map of a
Lie algebra that has these structure constants in a basis. -/
theorem exists_dufloOperator : ∃ h : LieSuperalgebraB k (MetrisedConstants.Space g),
    (∀ x, x ∈ h.part 0) ∧
    (∀ i j, h.bracket (MetrisedConstants.Space.basis g i) (MetrisedConstants.Space.basis g j) =
      ∑ c, g.f i j c • MetrisedConstants.Space.basis g c) ∧
    ∃ (_ : FiniteDimensional k (MetrisedConstants.Space g))
      (e : SuperSymmetricAlgebra h ≃ₐ[k] MvPolynomial β k),
      (∀ i, e (SuperSymmetricAlgebra.ι h (MetrisedConstants.Space.basis g i)) = X i) ∧
        ∀ u, e (dufloOperator h u) = g.duflo (e u) := by
  let h : LieSuperalgebraB k (MetrisedConstants.Space g) :=
    LieSuperalgebraB.Witness.ofBracket (MetrisedConstants.Space.bracket g)
      (fun x y => (lie_skew x y).symm) fun x y z => by
        have hj := lie_jacobi x y z
        rw [add_right_comm] at hj
        exact hj
  have h0 : ∀ x, x ∈ h.part 0 := LieSuperalgebraB.Witness.mem_evenPart_zero
  have hb := MetrisedConstants.Space.bracket_basis g
  have hf : FiniteDimensional k (MetrisedConstants.Space g) :=
    Module.Finite.of_basis (MetrisedConstants.Space.basis g)
  exact ⟨h, h0, hb, hf, poly h0 _, poly_ι_basis h0 _, poly_dufloOperator h0 _ g hb⟩

end Published2.Links.DufloOperator
