import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.KLR.DividedPowerFactorial
import Canon.Lemmas.KLR.Gamma.PairingWords

/-!
# Values of the pairing of `K₀(R)` from the basis theorem

For a graph `G` and a field `k`, the pairing `( , )` on the Grothendieck ring of the algebras
`R(ν)` of the graph has the following values, all read off the value on two words (Khovanov–Lauda
I, Theorem 2.5, in the form `KLRAlgebra.K0.IsGdimPairing.apply_divClass_simpleWord`).

* `([P_{ii}], [P_{ii}]) = (1 + q⁻²) / (1 - q²)²`, the graded dimension of the nilHecke ring
  `R(2i)` (`KLRAlgebra.K0.IsGdimPairing.apply_divClass_single_single_graph`).
* `([P_{i^(2)}], [P_{i^(2)}]) = 1 / ((1 - q²)(1 - q⁴))`, the graded dimension of the symmetric
  polynomials in two variables of degree `2`
  (`KLRAlgebra.K0.IsGdimPairing.apply_divClass_two_graph`), from
  `[P_{ii}] = (q + q⁻¹) [P_{i^(2)}]`. The module `P_{i^(2)} = R(2i) ψ(e_{i,2}){-1}` is cut out by an
  idempotent that the flip `ψ` does not fix, so that this value depends on the twist by `ψ` in
  the pairing `([P], [Q]) = gdim (P^ψ ⊗ Q)`.
* `([P_{ij}], [P_{ji}]) = q ^ (-(i · j)) / (1 - q²)²` for two different vertices `i`, `j`
  (`KLRAlgebra.K0.IsGdimPairing.apply_divClass_pair_swap_graph`): the crossing has degree
  `-(i · j)`.
* `([P_i], [P_i]) ≠ 0` for every divided power sequence `i`
  (`KLRAlgebra.K0.IsGdimPairing.apply_divClass_self_ne_zero_graph`), so that the classes
  `q ^ a [P_i]` are pairwise different (`KLRAlgebra.K0.T_smul_divClass_injective_graph`): a
  multiple of `[P_i]` by quantum factorials is the class of a word
  (`KLRAlgebra.K0.exists_smul_divClass_eq_simpleWord`), and on the class of a word the identity
  permutation contributes the term `1`.
-/

universe u v

open scoped DirectSum

open LaurentPolynomial

namespace KLRAlgebra.K0

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- The class of a divided power sequence `i₁^(n₁) ⋯ i_r^(n_r)`, multiplied by the quantum
factorials `[n₁]! ⋯ [n_r]!`, which do not vanish, is the class of a word: the word in which `i_k`
is written `n_k` times. -/
theorem exists_smul_divClass_eq_simpleWord (w : List (I × ℕ)) :
    ∃ (r : ℤ[T;T⁻¹]) (u : List I),
      r ≠ 0 ∧ r • K0.divClass c Q w = K0.divClass c Q (simpleWord u) := by
  induction w with
  | nil => exact ⟨1, [], one_ne_zero, one_smul _ _⟩
  | cons p w ih =>
    obtain ⟨r, u, hr, h⟩ := ih
    refine ⟨QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit p.2 * r,
      List.replicate p.2 p.1 ++ u, mul_ne_zero (fun h0 => ?_) hr, ?_⟩
    · -- at `q = 1` the quantum factorial is the factorial
      have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h0
      rw [QuantumGroup.map_qFactorial, map_zero, show Units.map _ (isUnit_T (R := ℤ) 1).unit =
        (1 : ℤˣ) from Units.ext (by simp), QuantumGroup.qFactorial_one_unit] at h1
      exact Nat.factorial_ne_zero p.2 (by exact_mod_cast h1)
    have h1 : simpleWord (List.replicate p.2 p.1 ++ u) =
        List.replicate p.2 (p.1, 1) ++ simpleWord u := by
      simp [simpleWord]
    rw [h1, divClass_append, ← h, divClass_cons,
      divClass_eq_prod c Q (List.replicate p.2 (p.1, 1)), List.map_replicate,
      List.prod_replicate, ← qFactorial_smul_divClass c Q p.1 p.2, smul_mul_smul_comm]

end General

section Pairing

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- If `(x, y) = 0` for the pairing of `K₀(R)`, then `(r x, y) = 0` for every scalar `r` of
`ℤ[q, q⁻¹]`. -/
theorem IsGdimPairing.apply_smul_left_eq_zero
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (r : ℤ[T;T⁻¹]) {x y : ⨁ ν, K₀ c Q ν} (h : B x y = 0) :
    B (r • x) y = 0 := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, AddMonoidHom.add_apply, hp, hq, add_zero]
  | C_mul_T n a =>
    have h1 : (C a * T n : ℤ[T;T⁻¹]) = a • (T n : ℤ[T;T⁻¹]) := by
      rw [zsmul_eq_mul]
      simp
    rw [h1, smul_assoc, map_zsmul, AddMonoidHom.zsmul_apply,
      IsGdimPairing.map_T_smul_left c Q hB, h, mul_zero, smul_zero]

/-- If `(x, y) = 0` for the pairing of `K₀(R)`, then `(x, r y) = 0` for every scalar `r` of
`ℤ[q, q⁻¹]`. -/
theorem IsGdimPairing.apply_smul_right_eq_zero
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (r : ℤ[T;T⁻¹]) {x y : ⨁ ν, K₀ c Q ν} (h : B x y = 0) :
    B x (r • y) = 0 := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_zero]
  | C_mul_T n a =>
    have h1 : (C a * T n : ℤ[T;T⁻¹]) = a • (T n : ℤ[T;T⁻¹]) := by
      rw [zsmul_eq_mul]
      simp
    rw [h1, smul_assoc, map_zsmul, IsGdimPairing.map_T_smul_right c Q hB, h, mul_zero,
      smul_zero]

end Pairing

section Graph

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) {k : Type v} [Field k]

/-- `(1 - q²)² ([P_{ii}], [P_{ii}]) = 1 + q⁻²` for a vertex `i` of a graph: the pairing of the
class of the word `ii` with itself is the graded dimension `(1 + q⁻²) / (1 - q²)²` of the
nilHecke ring `R(2i)`, whose basis consists of the monomials in the two dots and their
products with the crossing, of degree `-2`. -/
theorem IsGdimPairing.apply_divClass_single_single_graph
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (i : I) :
    (1 - HahnSeries.single 2 (1 : ℤ)) ^ 2 *
        B (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1), (i, 1)])
          (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1), (i, 1)]) =
      1 + HahnSeries.single (-2) 1 := by
  classical
  obtain ⟨qL, hq⟩ : ∃ qL : (LaurentSeries ℤ)ˣ, (qL : LaurentSeries ℤ) = HahnSeries.single 1 1 :=
    ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl, by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := (GroupRing.isUnit_one_sub_single (R := ℤ) (2 : ℤ) two_pos).exists_right_inv
  have h := hB.apply_divClass_simpleWord G k qL hq d hd (fun _ : Fin 2 => i) (fun _ : Fin 2 => i)
  have hw : simpleWord (List.ofFn fun _ : Fin 2 => i) = [(i, 1), (i, 1)] := rfl
  rw [hw] at h
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h0 : QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) (fun _ : Fin 2 => i) 1 = 0 :=
    QuantumGroup.LusztigFree.invPairing_one _ _
  have h1 : QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) (fun _ : Fin 2 => i)
      (Equiv.swap 0 1) = 2 := by
    simp [QuantumGroup.LusztigFree.invPairing, Fin.sum_univ_two,
      QuantumGroup.CartanDatum.pairing, graphCartanDatum, graphForm]
  rw [h, huniv]
  simp only [if_true, forall_const]
  rw [Finset.sum_pair (by decide), h0, h1, neg_zero, zpow_zero, Units.val_one,
    LaurentSeries.coe_zpow_eq_single hq]
  calc (1 - HahnSeries.single 2 (1 : ℤ)) ^ 2 * (d ^ 2 * (1 + HahnSeries.single (-2) 1))
      = ((1 - HahnSeries.single 2 (1 : ℤ)) * d) ^ 2 * (1 + HahnSeries.single (-2) 1) := by ring
    _ = 1 + HahnSeries.single (-2) 1 := by rw [hd, one_pow, one_mul]

/-- `(1 - q²)(1 - q⁴) ([P_{i^(2)}], [P_{i^(2)}]) = 1` for a vertex `i` of a graph: the pairing
of the class of the divided power `i^(2)` with itself is the graded dimension
`1 / ((1 - q²)(1 - q⁴))` of the symmetric polynomials in two variables of degree `2`. -/
theorem IsGdimPairing.apply_divClass_two_graph
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (i : I) :
    (1 - HahnSeries.single 2 (1 : ℤ)) * (1 - HahnSeries.single 4 1) *
        B (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)])
          (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) = 1 := by
  have h := hB.apply_divClass_single_single_graph G i
  rw [divClass_single_single] at h
  have hb : B ((T 1 + T (-1) : ℤ[T;T⁻¹]) •
        K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)])
      ((T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) =
      (HahnSeries.single 1 1 + HahnSeries.single (-1) 1) ^ 2 *
        B (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)])
          (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) := by
    simp only [add_smul, map_add, AddMonoidHom.add_apply, IsGdimPairing.map_T_smul_left _ _ hB,
      IsGdimPairing.map_T_smul_right _ _ hB]
    ring
  rw [hb] at h
  have hxy : (HahnSeries.single 1 1 : LaurentSeries ℤ) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have hx2 : (HahnSeries.single 2 1 : LaurentSeries ℤ) = HahnSeries.single 1 1 ^ 2 := by
    rw [HahnSeries.single_pow]
    norm_num
  have hx4 : (HahnSeries.single 4 1 : LaurentSeries ℤ) = HahnSeries.single 1 1 ^ 4 := by
    rw [HahnSeries.single_pow]
    norm_num
  have hy2 : (HahnSeries.single (-2) 1 : LaurentSeries ℤ) = HahnSeries.single (-1) 1 ^ 2 := by
    rw [HahnSeries.single_pow]
    norm_num
  rw [hx2, hy2] at h
  rw [hx2, hx4]
  generalize B (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)])
    (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) = b at h ⊢
  have hne : (HahnSeries.single 1 1 : LaurentSeries ℤ) ^ 2 + 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : LaurentSeries ℤ => f.coeff 0) h0
    rw [← hx2] at h1
    simp at h1
  generalize (HahnSeries.single 1 1 : LaurentSeries ℤ) = x at h hxy hne ⊢
  generalize (HahnSeries.single (-1) 1 : LaurentSeries ℤ) = y at h hxy
  have e1 : x ^ 2 * (x + y) ^ 2 = (x ^ 2 + 1) ^ 2 := by
    have h2 : x * (x + y) = x ^ 2 + 1 := by rw [mul_add, hxy, sq]
    rw [← h2]
    ring
  have e2 : x ^ 2 * (1 + y ^ 2) = x ^ 2 + 1 := by
    have h2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hxy, one_pow]
    rw [mul_add, mul_one, h2]
  refine mul_left_cancel₀ hne ?_
  calc (x ^ 2 + 1) * ((1 - x ^ 2) * (1 - x ^ 4) * b)
      = (1 - x ^ 2) ^ 2 * ((x ^ 2 + 1) ^ 2 * b) := by ring
    _ = x ^ 2 * ((1 - x ^ 2) ^ 2 * ((x + y) ^ 2 * b)) := by rw [← e1]; ring
    _ = (x ^ 2 + 1) * 1 := by rw [h, e2, mul_one]

/-- `(1 - q²)² ([P_{ij}], [P_{ji}]) = q ^ (-(i · j))` for two different vertices `i`, `j` of a
graph, that is `q` for an edge and `1` otherwise: the graded dimension of
`1_{ij} R(i + j) 1_{ji}`, which is spanned over the polynomials in the two dots by the crossing,
of degree `-(i · j)`. -/
theorem IsGdimPairing.apply_divClass_pair_swap_graph
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) {i j : I} (hij : i ≠ j) :
    (1 - HahnSeries.single 2 (1 : ℤ)) ^ 2 *
        B (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1), (j, 1)])
          (K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1), (i, 1)]) =
      HahnSeries.single (-graphForm G i j) 1 := by
  classical
  obtain ⟨qL, hq⟩ : ∃ qL : (LaurentSeries ℤ)ˣ, (qL : LaurentSeries ℤ) = HahnSeries.single 1 1 :=
    ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl, by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := (GroupRing.isUnit_one_sub_single (R := ℤ) (2 : ℤ) two_pos).exists_right_inv
  have h := hB.apply_divClass_simpleWord G k qL hq d hd ![i, j] ![j, i]
  have hw : simpleWord (List.ofFn ![i, j]) = [(i, 1), (j, 1)] := rfl
  have hw' : simpleWord (List.ofFn ![j, i]) = [(j, 1), (i, 1)] := rfl
  rw [hw, hw'] at h
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h0 : ¬ ∀ a : Fin 2, ![j, i] ((1 : Equiv.Perm (Fin 2)) a) = ![i, j] a := fun h' =>
    hij (h' 0).symm
  have h1 : ∀ a : Fin 2, ![j, i] (Equiv.swap (0 : Fin 2) 1 a) = ![i, j] a := by
    intro a
    fin_cases a <;> simp
  have h2 : QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) ![i, j]
      (Equiv.swap 0 1) = graphForm G i j := by
    simp [QuantumGroup.LusztigFree.invPairing, Fin.sum_univ_two,
      QuantumGroup.CartanDatum.pairing, graphCartanDatum]
  rw [h, huniv, Finset.sum_pair (by decide), if_neg h0, if_pos h1, zero_add, h2,
    LaurentSeries.coe_zpow_eq_single hq]
  calc (1 - HahnSeries.single 2 (1 : ℤ)) ^ 2 * (d ^ 2 * HahnSeries.single (-graphForm G i j) 1)
      = ((1 - HahnSeries.single 2 (1 : ℤ)) * d) ^ 2 * HahnSeries.single (-graphForm G i j) 1 := by
        ring
    _ = HahnSeries.single (-graphForm G i j) 1 := by rw [hd, one_pow, one_mul]

/-- The pairing of the class of a word with itself is not zero: the identity permutation
contributes the term `1` to a sum of powers of `q`. -/
theorem IsGdimPairing.apply_divClass_simpleWord_self_ne_zero
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (u : List I) :
    B (K0.divClass (graphForm G) (graphDatum (k := k) G) (simpleWord u))
      (K0.divClass (graphForm G) (graphDatum (k := k) G) (simpleWord u)) ≠ 0 := by
  classical
  obtain ⟨qL, hq⟩ : ∃ qL : (LaurentSeries ℤ)ˣ, (qL : LaurentSeries ℤ) = HahnSeries.single 1 1 :=
    ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl, by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := (GroupRing.isUnit_one_sub_single (R := ℤ) (2 : ℤ) two_pos).exists_right_inv
  have h := hB.apply_divClass_simpleWord G k qL hq d hd u.get u.get
  rw [List.ofFn_get] at h
  rw [h]
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hd
    exact zero_ne_one hd
  refine mul_ne_zero (pow_ne_zero _ hd0) fun hS => ?_
  have h2 := congrArg (fun f : LaurentSeries ℤ => f.coeff 0) hS
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h2
  have h3 : (1 : ℤ) ≤ ∑ σ : Equiv.Perm (Fin u.length),
      (if ∀ a, u.get (σ a) = u.get a then
        ((qL ^ (-QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) u.get σ) :
          (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0).coeff 0 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin u.length) =>
      (if ∀ a, u.get (σ a) = u.get a then
        ((qL ^ (-QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) u.get σ) :
          (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0).coeff 0) (fun σ _ => ?_)
      (Finset.mem_univ (1 : Equiv.Perm (Fin u.length))))
    · simp [QuantumGroup.LusztigFree.invPairing_one]
    · split_ifs
      · rw [LaurentSeries.coe_zpow_eq_single hq, HahnSeries.coeff_single]
        split_ifs <;> simp
      · simp
  rw [h2] at h3
  exact absurd h3 (by norm_num)

/-- **The pairing of the class of a divided power sequence with itself is not zero**, for the
algebras of a graph over a field. -/
theorem IsGdimPairing.apply_divClass_self_ne_zero_graph
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (w : List (I × ℕ)) :
    B (K0.divClass (graphForm G) (graphDatum (k := k) G) w)
      (K0.divClass (graphForm G) (graphDatum (k := k) G) w) ≠ 0 := by
  obtain ⟨r, u, -, h⟩ := exists_smul_divClass_eq_simpleWord (graphForm G) (graphDatum (k := k) G) w
  intro h0
  refine hB.apply_divClass_simpleWord_self_ne_zero G u ?_
  rw [← h]
  exact hB.apply_smul_right_eq_zero _ _ r (hB.apply_smul_left_eq_zero _ _ r h0)

variable (k) in
/-- The classes `q ^ a [P_i]`, for a divided power sequence `i` of a graph and integers `a`,
are pairwise different: the module `P_i` is not isomorphic to a shift `P_i{a}`, `a ≠ 0`, of
itself. -/
theorem T_smul_divClass_injective_graph (w : List (I × ℕ)) :
    Function.Injective fun a : ℤ =>
      (T a : ℤ[T;T⁻¹]) • K0.divClass (graphForm G) (graphDatum (k := k) G) w := by
  obtain ⟨B, hB⟩ := exists_isGdimPairing_graph G k
  intro a b hab
  have h1 := congrArg (fun x => B x (K0.divClass (graphForm G) (graphDatum (k := k) G) w)) hab
  simp only [IsGdimPairing.map_T_smul_left _ _ hB] at h1
  have h2 := mul_right_cancel₀ (hB.apply_divClass_self_ne_zero_graph G w) h1
  have h3 := congrArg (fun f : LaurentSeries ℤ => f.coeff a) h2
  simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single] at h3
  by_contra hne
  rw [if_neg hne] at h3
  exact one_ne_zero h3

end Graph

end KLRAlgebra.K0
