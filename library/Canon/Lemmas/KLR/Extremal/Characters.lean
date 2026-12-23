import Canon.Lemmas.FurtherTheory.Webster.ExtremalRanks
import Canon.Lemmas.KLR.Extremal.CornerMap
import Canon.Lemmas.KLR.Extremal.Homogeneous
import Canon.Lemmas.KLR.NilHeckeCorner
import Canon.Lemmas.KLR.RestrictionWord

/-!
# Words in a two-sided ideal that contains the cyclotomic one

The words whose idempotents are in a two-sided ideal above the cyclotomic ideal of a weight `λ` are
those on whose monomials a linear functional on `V(λ)` vanishes. So relations between the monomials
in `V(λ)` give relations between the ideals of words.

## Main results

* `KLR.Extremal.wordIdem_replicate_append_mem_cycIdeal`: a word that begins with too many equal
  letters.
* `KLR.Extremal.finite_degree`: there are finitely many degrees outside the cyclotomic ideal.
* `KLR.Extremal.exists_functional_wordIdem`: the functional.
-/

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster FurtherTheory.Webster FloerLinks.Webster QuantumGroup
open KacMoody (wordIdem)

section Word

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {n : I → ℕ}
  {ν : Multiset I}

/-- One strand more of one label than the weight allows. -/
theorem one_mem_cycIdeal_nsmul (i : I) :
    (1 : KLRAlgebra Q ((n i + 1) • ({i} : Multiset I))) ∈ cycIdeal Q n _ := by
  have hmem := forall_eq_nsmul_singleton i (n i + 1)
  have hcard : Multiset.card ((n i + 1) • ({i} : Multiset I)) = n i + 1 := by simp
  obtain ⟨s⟩ := Seq.nonempty ((n i + 1) • ({i} : Multiset I))
  have h0 : dotAt Q ((n i + 1) • ({i} : Multiset I)) 0 ^ n i ∈ cycIdeal Q n _ := by
    have h1 : label s 0 = some i := (label_of_lt s (by omega)).trans
      (congrArg some (Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 (s.mem _)).2))
    have h2 := dotAt_pow_mul_idem_mem_cycIdeal (Q := Q) (lam := n) h1
    rwa [idem_eq_one_of_forall_eq Q hmem, mul_one] at h2
  obtain ⟨ι, _, a, b, h1⟩ := exists_sum_mul_stairDots_mul_longCross_mul_eq_one Q hmem
  rw [← h1]
  refine Ideal.sum_mem _ fun c _ => ?_
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_))
  rw [stairDots_eq, nilStair_eq_prod _ _ (fun a b ha hb => by
    rw [dotAt_of_lt Q ha, dotAt_of_lt Q hb, dotSum_comm]) _ le_rfl, hcard, List.range_succ_eq_map,
    List.map_cons, List.prod_cons]
  exact Ideal.mul_mem_right _ _ h0

/-- **A word that begins with too many equal letters** is in the cyclotomic ideal. -/
theorem wordIdem_replicate_append_mem_cycIdeal (i : I) (L : List I) :
    wordIdem Q ν (List.replicate (n i + 1) i ++ L) ∈ cycIdeal Q n ν := by
  by_cases h : ((List.replicate (n i + 1) i ++ L : List I) : Multiset I) = ν
  · obtain rfl : (n i + 1) • ({i} : Multiset I) + L = ν := by
      rw [← h, Multiset.nsmul_singleton]
      rfl
    obtain ⟨t⟩ := Seq.nonempty ((n i + 1) • ({i} : Multiset I))
    have ht : List.ofFn t.1 = List.replicate (n i + 1) i :=
      List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
        obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 (t.mem b)).2⟩
    have hs : List.ofFn (t.append (Seq.ofWord L rfl)).1 = List.replicate (n i + 1) i ++ L := by
      rw [Seq.ofFn_append, ht]
      exact congrArg _ List.ofFn_getElem
    rw [← hs, KacMoody.wordIdem_ofFn, ← splitIdem_mul_idem_append, ← juxtFirst_one]
    exact Ideal.mul_mem_right _ _ (juxtFirst_mem_cycIdeal _ (one_mem_cycIdeal_nsmul i))
  · rw [KacMoody.wordIdem_of_ne h]
    exact zero_mem _

end Word

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {n : I → ℕ} {ν : Multiset I}

variable (C Q n ν) in
/-- **There are finitely many degrees** outside the cyclotomic ideal. -/
theorem finite_degree : {d | ∃ x ∈ grading C.pairing Q ν d, x ∉ cycIdeal Q n ν}.Finite := by
  have := finite_quotient_cycIdeal C (Q := Q) (ν := ν) n
  choose x hx hxJ using fun d : {d | ∃ x ∈ grading C.pairing Q ν d, x ∉ cycIdeal Q n ν} => d.2
  refine Set.finite_coe_iff.1 ?_
  have hli : LinearIndependent k fun d => Ideal.Quotient.mkₐ k (cycIdeal Q n ν) (x d) := by
    refine linearIndependent_iff'.2 fun s g hg d hd => ?_
    simp only [← map_smul, ← map_sum] at hg
    have h1 := proj_mem_of_mem_homogeneousPart (c := C.pairing)
      (mem_homogeneousPart_of_mem_cycIdeal (Ideal.Quotient.eq_zero_iff_mem.1 hg)) d
    rw [map_sum, Finset.sum_eq_single d (fun d' _ hd' => ?_) fun h => absurd hd h, map_smul,
      GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ (hx d)] at h1
    · by_contra h2
      have h3 := Submodule.smul_of_tower_mem _ (g d)⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
      exact hxJ d h3
    · rw [map_smul, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ (hx d')
        fun h => hd' (Subtype.ext h), smul_zero]
  exact hli.finite_of_isNoetherian

omit hQ in
/-- Only zero has no character on the whole algebra. -/
theorem character_top_eq_zero_iff {A : Type*} [Ring A] [Algebra k A] [Module.Finite k A]
    {φ : KLRAlgebra Q ν →ₙₐ[k] A} (hφ : {d | ∃ x ∈ grading C.pairing Q ν d, φ x ≠ 0}.Finite)
    (h1 : φ 1 = 1) {x : A} : character C φ ⊤ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    let κ : LaurentPolynomial ℤ →+ ℤ :=
      (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    have h2 : ∀ m : ℤ, κ ((rankOn x (degreePiece C φ ⊤ m) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T m) = rankOn x (degreePiece C φ ⊤ m) * if m = 0 then 1 else 0 :=
      fun m => by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
        exact congrArg _ (LaurentPolynomial.T_apply 0 m)
    have h3 := congrArg κ h
    rw [FurtherTheory.Webster.character, κ.map_finsum ((finite_rankOn ⊤ hφ x).subset fun m hm h =>
      hm (by rw [h, Nat.cast_zero, zero_mul])), finsum_eq_single _ 0 fun m hm => by
        rw [h2, if_neg hm, mul_zero], h2, if_pos rfl, mul_one, map_zero, Nat.cast_eq_zero] at h3
    simpa using rankOn_eq_zero.1 h3 1 (Submodule.subset_span
      ⟨1, one_mem_grading _ Q ν, 1, Submodule.mem_top, by rw [h1, one_mul]⟩)
  · rintro rfl
    exact finsum_eq_zero_of_forall_eq_zero fun m => by
      rw [rankOn_eq_zero.2 fun x _ => zero_mul x, Nat.cast_zero, zero_mul]

variable {J : Ideal (KLRAlgebra Q ν)} [J.IsTwoSided] (hJ : cycIdeal Q n ν ≤ J)
include hQ hJ

variable (C) in
/-- **The words in the ideal** are those on whose monomials some functional on `V(λ)` vanishes. -/
theorem exists_functional_wordIdem :
    ∃ ℓ : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ, ∀ L : List I,
      ℓ (monomialVector C n L) = 0 ↔ wordIdem Q ν L ∈ J := by
  have := finite_quotient_cycIdeal C (Q := Q) (ν := ν) n
  have : Module.Finite k (KLRAlgebra Q ν ⧸ J) := Module.Finite.of_surjective
      ((Submodule.mapQ (cycIdeal Q n ν) J LinearMap.id hJ).restrictScalars k) fun x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  let φ : KLRAlgebra Q ν →ₙₐ[k] KLRAlgebra Q ν ⧸ J := Ideal.Quotient.mkₐ k J
  have h0 : ∀ x, φ x = 0 ↔ x ∈ J := fun x => Ideal.Quotient.eq_zero_iff_mem
  have hφ : {d | ∃ x ∈ grading C.pairing Q ν d, φ x ≠ 0}.Finite :=
    (finite_degree C Q n ν).subset fun d ⟨x, hx, h⟩ => ⟨x, hx, fun h1 => h ((h0 x).2 (hJ h1))⟩
  obtain ⟨ℓ, hℓ⟩ := exists_functional_character hQ.out hφ (n := n) (fun i L =>
    (h0 _).2 (hJ (wordIdem_replicate_append_mem_cycIdeal i L))) ⊤
  refine ⟨ℓ, fun L => ?_⟩
  rw [hℓ, ← h0, ← character_top_eq_zero_iff hφ (map_one (Ideal.Quotient.mkₐ k J)),
    ZeroMemClass.coe_eq_zero]
  exact map_eq_zero_iff _ laurentEquiv.injective

end KLR.Extremal
