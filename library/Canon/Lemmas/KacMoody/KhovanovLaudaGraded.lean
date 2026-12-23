/-
The relations of Khovanov and Lauda as the relations of `KacMoody.U`, and their degrees.
-/
import Canon.KacMoody.Grading
import Canon.KacMoody.KhovanovLaudaRelations
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.Brundan.InvSeries
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.StandardDatum

/-!
# The relations of Khovanov and Lauda are homogeneous

For a root datum, with `⟨h_i, α_j⟩ = a_ij`, the relation datum `KacMoody.khovanovLaudaRel` is the
union of the relation data `KacMoody.coreRel`, for the matrix `KacMoody.standardDatum` of the
Cartan datum, and `KacMoody.extendedRel`, with all bubble parameters one
(`KacMoody.KLGraded.khovanovLaudaRel_eq_union`). So every relation of Khovanov and Lauda is
homogeneous for the degrees `KacMoody.Gen.deg` of the generating
2-morphisms (`KacMoody.KLGraded.khovanovLaudaRel_homogeneous`), and is a span of diagrams between
its two words (`KacMoody.KLGraded.khovanovLaudaRel_subset_cells`).
-/

namespace KacMoody.KLGraded

universe u v w

open PresentedBicategory CategoryTheory QuantumGroup

section Series

/-- The inverse series has the constant term one. -/
theorem inverseCoeff_zero {B : Type*} [Ring B] (q : ℕ → B) : inverseCoeff q 0 = 1 := by
  rw [inverseCoeff, PowerSeries.coeff_invOfUnit, if_pos rfl, inv_one, Units.val_one]

/-- The recursion for the coefficients of the inverse series: the coefficient of `t^(n + 1)` is
`-∑_{a ≤ n} q_{n+1-a} p_a`, a combination of products of the given `q_b` with `b ≥ 1` and of the
coefficients `p_a` of smaller index. -/
theorem inverseCoeff_succ {B : Type*} [Ring B] (q : ℕ → B) (n : ℕ) :
    inverseCoeff q (n + 1) = -∑ a ∈ Finset.range (n + 1), q (n + 1 - a) * inverseCoeff q a := by
  rw [inverseCoeff, PowerSeries.coeff_invOfUnit, if_neg (Nat.succ_ne_zero n), inv_one,
    Units.val_one, neg_one_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Prod.swap_prod_mk, lt_irrefl, if_false, add_zero]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < n + 1 := Finset.mem_range.1 ha
  rw [if_pos ha', PowerSeries.coeff_mk, if_neg (by omega)]
  rfl

/-- The recursive inverse series of the relations of `KacMoody.U`, with constant term one, has
the coefficients of Mathlib's inverse power series. -/
theorem invSeries_one_eq_inverseCoeff {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (q : ℕ → B) (n : ℕ) : invSeries k 1 q (n + 1) n = inverseCoeff q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | j
    · rw [invSeries_one_zero, map_one, inverseCoeff_zero]
    · rw [invSeries_succ_self_right 1 1 (one_mul 1) q (Nat.succ_ne_zero j), one_smul,
        inverseCoeff_succ]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun a ha => by
        rw [ih a (Finset.mem_range.1 ha)])

/-- The members of `KacMoody.dotSplits t` are the pairs of natural numbers with sum `t`. -/
theorem mem_dotSplits (t : ℤ) (f : ℕ × ℕ) : f ∈ dotSplits t ↔ (f.1 : ℤ) + f.2 = t := by
  rw [dotSplits]
  split_ifs with ht
  · rw [Finset.mem_antidiagonal]
    omega
  · simp only [Finset.notMem_empty, false_iff]
    omega

/-- A sum over the pairs with a prescribed integer total, by its first index. -/
theorem sum_dotSplits {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, F f.1 f.2 =
      ∑ a ∈ Finset.range (t + 1).toNat, F a ((t + 1).toNat - 1 - a) := by
  rw [dotSplits]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, Finset.Nat.sum_antidiagonal_eq_sum_range_succ F,
      show (t + 1).toNat = t.toNat + 1 by omega]
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.add_sub_cancel]
  · rw [if_neg ht, Finset.sum_empty, show (t + 1).toNat = 0 by omega, Finset.range_zero,
      Finset.sum_empty]

/-- A sum over the pairs with a prescribed integer total, by its second index. -/
theorem sum_dotSplits_swap {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, F f.1 f.2 =
      ∑ b ∈ Finset.range (t + 1).toNat, F ((t + 1).toNat - 1 - b) b := by
  rw [← sum_dotSplits t fun a b => F b a, dotSplits]
  split_ifs
  · exact (Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => F p.1 p.2)).symm
  · rfl

/-- A sum over the triples with a prescribed integer total, by its first two indices. -/
theorem sum_dotSplits_antidiagonal {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, ∑ g ∈ Finset.antidiagonal f.2, F f.1 g.1 g.2 =
      ∑ a ∈ Finset.range (t + 1).toNat, ∑ b ∈ Finset.range ((t + 1).toNat - a),
        F a b ((t + 1).toNat - 1 - a - b) := by
  rw [sum_dotSplits t fun a s => ∑ g ∈ Finset.antidiagonal s, F a g.1 g.2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a < (t + 1).toNat := Finset.mem_range.1 ha
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (F a),
    show ((t + 1).toNat - 1 - a).succ = (t + 1).toNat - a by omega]

end Series

section Datum

variable {I : Type u} (k : Type w) [CommSemiring k] (C : CartanDatum I)

/-- A double crossing of two strands with the same label vanishes: `Q i i = 0`. -/
theorem standardDatum_self (i : I) : standardDatum k C i i = 0 := by
  simp [standardDatum]

/-- For orthogonal labels, `a i j = 0`, a double crossing is the identity: `Q i j = 1`. -/
theorem standardDatum_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) :
    standardDatum k C i j = 1 := by
  simp [standardDatum, hij, h]

/-- For labels that are not orthogonal, `Q i j = u ^ (-a i j) + v ^ (-a j i)`. -/
theorem standardDatum_of_cartan_ne_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j ≠ 0) :
    standardDatum k C i j =
      MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat := by
  simp [standardDatum, hij, h]

variable {M : Type*} [AddCommMonoid M] [Module k M]

/-- A sum over the monomials of the polynomial `1` is the term of the monomial `1`. -/
theorem sum_support_one (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (1 : MvPolynomial (Fin 2) k).support, (1 : MvPolynomial (Fin 2) k).coeff m • f m =
      f 0 := by
  have h := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := 0) (r := 1)
    (b := fun m a => a • f m) (by simp)
  rw [MvPolynomial.sum_def] at h
  simpa using h

/-- A sum over the monomials of `u ^ a + v ^ b` has the two terms of `u ^ a` and `v ^ b`. -/
theorem sum_support_pow_add_pow (a b : ℕ) (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).support,
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).coeff m • f m =
      f (Finsupp.single 0 a) + f (Finsupp.single 1 b) := by
  rw [← MvPolynomial.sum_def (b := fun m r => r • f m)]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  have h1 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 0 a)
    (r := 1) (b := fun m a => a • f m) (by simp)
  have h2 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 1 b)
    (r := 1) (b := fun m a => a • f m) (by simp)
  simp only [one_smul] at h1 h2
  rw [← h1, ← h2]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

end Datum

section Braid

variable {I : Type u} (k : Type w) [CommRing k] (C : CartanDatum I) {A : Type*} [Semiring A]
  [Algebra k A]

/-- Relation (3.16) of Khovanov and Lauda: for orthogonal labels the correction term of the
braid relation, the divided difference of `Q i j` in its first variable, vanishes. -/
theorem divDiff_standardDatum_of_cartan_eq_zero {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j = 0) (e x y z : A) :
    KLRAlgebra.divDiff (standardDatum k C i j) e x y z = 0 := by
  rw [standardDatum_of_cartan_eq_zero k C hij h0]
  unfold KLRAlgebra.divDiff
  rw [sum_support_one]
  simp

/-- The divided difference of `Q i j` vanishes unless `i ≠ j` and `a_ij ≠ 0`. -/
theorem divDiff_standardDatum_of_not {A : Type*} [Semiring A] [Algebra k A] {i j : I}
    (hc : ¬(i ≠ j ∧ C.cartan i j ≠ 0)) (x y z : A) :
    KLRAlgebra.divDiff (standardDatum k C i j) 1 x y z = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [standardDatum_self]
    simp [KLRAlgebra.divDiff]
  · exact divDiff_standardDatum_of_cartan_eq_zero k C hij
      (not_not.1 fun h0 => hc ⟨hij, h0⟩) 1 x y z

end Braid

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (C : CartanDatum I)

/-- The bubble `cw_n(i, λ)` is the span of diagrams `KacMoody.cwBubble` of the relations of
`KacMoody.U`, with the bubble parameters one. -/
theorem cwOfDegree_eq_cwBubble (lam : X) (i : I) (n : ℕ) :
    cwOfDegree k α h lam i n = cwBubble k α h (fun _ _ => 1) lam i n := by
  rw [cwOfDegree, cwBubble]
  split_ifs
  · rfl
  · rw [Units.val_one, invSeries_one_eq_inverseCoeff]

/-- The bubble `ccw_n(i, λ)` is the span of diagrams `KacMoody.ccwBubble` of the relations of
`KacMoody.U`, with the bubble parameters one. -/
theorem ccwOfDegree_eq_ccwBubble (lam : X) (i : I) (n : ℕ) :
    ccwOfDegree k α h lam i n = ccwBubble k α h (fun _ _ => 1) lam i n := by
  rw [ccwOfDegree, ccwBubble]
  split_ifs
  · rfl
  · rw [inv_one, Units.val_one, invSeries_one_eq_inverseCoeff]

/-- The sum of the clockwise curl relation, in the form of `KacMoody.extendedRel`. -/
theorem sum_curl_cw (lam : X) (i : I) :
    ∑ f ∈ dotSplits (-h i lam), gen k α lam [] (Gen.dot i) [] ^ f.1 *
        whisk k [(1, i)] [] (cwOfDegree k α h lam i f.2) =
      ∑ f ∈ Finset.range (1 - h i lam).toNat,
        gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
          whisk k [(1, i)] [] (cwBubble k α h (fun _ _ => 1) lam i f) := by
  rw [sum_dotSplits_swap (-h i lam) fun a b => gen k α lam [] (Gen.dot i) [] ^ a *
    whisk k [(1, i)] [] (cwOfDegree k α h lam i b), show -h i lam + 1 = 1 - h i lam by ring]
  exact Finset.sum_congr rfl fun f _ => by rw [cwOfDegree_eq_cwBubble]

/-- The sum of the counterclockwise curl relation, in the form of `KacMoody.extendedRel`. -/
theorem sum_curl_ccw (hα : ∀ i, h i (α i) = 2) (lam : X) (i : I) :
    ∑ f ∈ dotSplits (h i lam + 2),
        whisk k [] [(1, i)] (ccwOfDegree k α h (lam + α i) i f.2) *
          gen k α lam [] (Gen.dot i) [] ^ f.1 =
      ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
        whisk k [] [(1, i)] (ccwBubble k α h (fun _ _ => 1) (act α (1, i) lam) i g) *
          gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g) := by
  rw [sum_dotSplits_swap (h i lam + 2) fun a b =>
    whisk k [] [(1, i)] (ccwOfDegree k α h (lam + α i) i b) * gen k α lam [] (Gen.dot i) [] ^ a,
    act_one, map_add, hα]
  exact Finset.sum_congr rfl fun f _ => by rw [ccwOfDegree_eq_ccwBubble]

/-- The sum of the relation on `E_i F_i`, in the form of `KacMoody.extendedRel`. -/
theorem sum_decomp_EF (lam : X) (i : I) :
    ∑ f ∈ dotSplits (h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f.1 * gen k α lam [] (Gen.counit i) [] *
          ccwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ g.2 =
      ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h (fun _ _ => 1) lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) := by
  rw [sum_dotSplits_antidiagonal (h i lam - 1) fun a b c =>
    gen k α lam [] (Gen.dot i) [(-1, i)] ^ a * gen k α lam [] (Gen.counit i) [] *
      ccwOfDegree k α h lam i b * gen k α lam [] (Gen.lunit i) [] *
      gen k α lam [] (Gen.dot i) [(-1, i)] ^ c, sub_add_cancel]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [ccwOfDegree_eq_ccwBubble]

/-- The sum of the relation on `F_i E_i`, in the form of `KacMoody.extendedRel`. -/
theorem sum_decomp_FE (lam : X) (i : I) :
    ∑ f ∈ dotSplits (-h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ f.1 * gen k α lam [] (Gen.lcounit i) [] *
          cwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g.2 =
      ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h (fun _ _ => 1) lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) := by
  rw [sum_dotSplits_antidiagonal (-h i lam - 1) fun a b c =>
    gen k α lam [(-1, i)] (Gen.dot i) [] ^ a * gen k α lam [] (Gen.lcounit i) [] *
      cwOfDegree k α h lam i b * gen k α lam [] (Gen.unit i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ c, sub_add_cancel]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [cwOfDegree_eq_cwBubble]

/-- For a root datum, with `⟨h_i, α_j⟩ = a_ij`, the relations of Khovanov and Lauda are the
relations that present the 2-category `KacMoody.U` for the matrix `KacMoody.standardDatum` of the
Cartan datum and the bubble parameters one: the common relations `KacMoody.coreRel` together with
the relations `KacMoody.extendedRel`. -/
theorem khovanovLaudaRel_eq_union (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (x y : List (Letter I)) :
    khovanovLaudaRel k α h C lam x y =
      coreRel k α (standardDatum k C) lam x y ∪
        extendedRel k α h (fun _ _ => 1) lam x y := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => (hα i i).trans (C.cartan_diag i)
  ext ρ
  constructor
  · rintro ⟨-, ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
      ⟨i, j, l, hc, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl,
        rfl⟩))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, rfl, rfl,
        rfl⟩)))))))))
    · exact Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw
        [Units.val_one, map_one]⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl,
        rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl,
        rfl, by rw [inv_one, Units.val_one, map_one]⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_cw]⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_ccw k α h hα']⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_decomp_EF]⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (⟨i, rfl, rfl, by rw [sum_decomp_FE]⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j,
        hij, rfl, rfl, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))
    · exact Or.inl (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
    · exact Or.inl (Or.inl ⟨i, i, rfl, rfl, by rw [standardDatum_self, KLRAlgebra.evalTwo_zero,
        sub_zero]⟩)
    · exact Or.inl (Or.inl ⟨i, j, rfl, rfl, by rw [standardDatum_of_cartan_eq_zero k C hij.symm
        ((cartan_eq_zero_comm C i j).1 h0), KLRAlgebra.evalTwo_one]⟩)
    · exact Or.inl (Or.inl ⟨i, j, rfl, rfl, by
        rw [standardDatum_of_cartan_ne_zero k C hij.symm (mt (cartan_eq_zero_comm C i j).2 h0),
          evalTwo_pow_add_pow]
        exact congrArg _ (add_comm _ _)⟩)
    · by_cases hil : i = l
      · subst hil
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, by rw
            [divDiff_standardDatum_of_not k C (fun e => (hc.resolve_left (not_not.2 rfl)).elim (fun
            e' => e.1 e') fun e' => e.2 e'), sub_zero]⟩)))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl,
          rfl⟩))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, by rw
        [standardDatum_of_cartan_ne_zero k C hij h0, divDiff_pow_add_pow]⟩)))))))
  · intro hρ
    refine And.intro hα ?_
    revert hρ
    rintro ((⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩) |
      (⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩))
    · by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨i, rfl, rfl, by rw [standardDatum_self, KLRAlgebra.evalTwo_zero,
            sub_zero]⟩))))))))))))))))))))
      · by_cases h0 : C.cartan i j = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨i, j, hij, h0, rfl, rfl, by rw [standardDatum_of_cartan_eq_zero k C
            (Ne.symm hij) ((cartan_eq_zero_comm C i j).1 h0),
            KLRAlgebra.evalTwo_one]⟩)))))))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨i, j, hij, h0, rfl, rfl, by
              rw [standardDatum_of_cartan_ne_zero k C (Ne.symm hij)
                (mt (cartan_eq_zero_comm C i j).2 h0), evalTwo_pow_add_pow]
              exact congrArg _ (add_comm _ _)⟩))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl,
        rfl⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl,
        rfl⟩))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl,
        rfl⟩)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, j, l, Or.inl hil, rfl, rfl, rfl⟩)))))))))))))))))))))))
    · by_cases hc : i ≠ j ∧ C.cartan i j ≠ 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (⟨i, j, hc.1, hc.2, rfl, rfl, by rw
          [standardDatum_of_cartan_ne_zero k C hc.1 hc.2,
          divDiff_pow_add_pow]⟩))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨i, j, i, Or.inr (by by_contra e; exact hc ⟨fun e' => e (Or.inl
          e'), fun e' => e (Or.inr e')⟩), rfl, rfl, by rw [divDiff_standardDatum_of_not k C hc,
          sub_zero]⟩)))))))))))))))))))))))
    · exact Or.inl ⟨i, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw
        [Units.val_one, map_one]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by
        rw [inv_one, Units.val_one, map_one]⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by
        rw [sum_curl_cw]⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl,
        rfl, by rw [sum_curl_ccw k α h hα']⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, rfl, rfl, by rw [sum_decomp_EF]⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, by rw [sum_decomp_FE]⟩)))))))))))

/-- For a root datum, every relation of Khovanov and Lauda is a span of diagrams between its two
words, for the sources and targets of the generating 2-morphisms of `KacMoody.U`: none is
ignored by a presentation. -/
theorem khovanovLaudaRel_subset_cells (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ khovanovLaudaRel k α h C lam x y) :
    ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y := by
  have hα : ∀ i j, h i (α j) = C.cartan i j := hρ.1
  rw [khovanovLaudaRel_eq_union k α h C hα] at hρ
  exact hρ.elim (coreRel_subset_cells _ lam x y) (extendedRel_subset_cells h _ lam x y)

/-- For a root datum of type `(I, ·)`, with `⟨h_i, α_j⟩ = a_ij`, every relation of Khovanov and
Lauda is homogeneous for their grading: a dot on `E_i` has degree `i · i = 2 d_i`, a crossing of
`E_i` and `E_j` has degree `-(i · j)`, the cups and caps `η_{i,λ}` and `ε'_{i,λ}` have degree
`d_i (1 + λ_i)`, and `ε_{i,λ}` and `η'_{i,λ}` have degree `d_i (1 - λ_i)`. -/
theorem khovanovLaudaRel_homogeneous (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ khovanovLaudaRel k α h C lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := by
  rw [khovanovLaudaRel_eq_union k α h C hα] at hρ
  exact hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C (standardDatum_isWeightedHomogeneous k C))
      (standardDatum_self k C) lam x y)
    (extendedRel_homogeneous hα _ lam x y)

end KacMoody.KLGraded
