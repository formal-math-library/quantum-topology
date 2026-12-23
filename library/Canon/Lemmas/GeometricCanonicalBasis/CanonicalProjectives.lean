import Canon.Lemmas.GeometricCanonicalBasis.FrameIdempotents
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.QuiverAlgebras
import Canon.Lemmas.QuantumGroup.IdempotentedLeadingTerm

/-!
# The canonical basis and decompositions of projective modules

Over a field of characteristic zero Lusztig's canonical basis consists of the classes of the
self-dual indecomposable projective modules over the Khovanov–Lauda–Rouquier algebras `R(ν)` of a
quiver. So the module `R(ν) 1_i` of a sequence `i` is a direct sum of shifts of these modules in the
same way as the monomial of `i` is a sum of multiples of members of the canonical basis.

## Main results

* `IsRealisation.exists_projectives`: the decomposition of the modules `R(ν) 1_i`.
* `IsRealisation.exists_isGradedDecomposition`: the elements of `R(ν)` that give it.
-/

universe u v

open CategoryTheory CategoryTheory.Limits IdemModule KLRAlgebra QuantumGroup LusztigAlgebraB
open FurtherTheorems.CanonicalBasis
open scoped DirectSum LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous C.pairing Q)]
  [hd : Fact (∀ i, C.pairing i i = 2)]

/-- An isomorphism of Lusztig's integral form with the Grothendieck ring of the algebras `R(ν)`. -/
structure IsRealisation (γ : integralForm C ≃+* grothendieckAlgebra C.pairing Q) : Prop where
  map_smul (s : laurentSubalgebra ℤ ℚ) (x) : γ (s • x) = laurentEquiv.symm s • γ x
  map_dividedPower (p) : γ (dividedPower C p) = K0.divClass C.pairing Q [p]

variable {γ : integralForm C ≃+* grothendieckAlgebra C.pairing Q} (hγ : IsRealisation γ)

include hγ

/-- The isomorphism is linear over the Laurent polynomials. -/
theorem IsRealisation.symm_smul (r : ℤ[T;T⁻¹]) (z) :
    γ.symm (r • z) = laurentEquiv r • γ.symm z := by
  rw [RingEquiv.symm_apply_eq, hγ.map_smul, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

/-- The class of a sequence of divided powers goes to the product of the divided powers. -/
theorem IsRealisation.symm_divClass (w : List (I × ℕ)) :
    γ.symm (K0.divClass C.pairing Q w) = (w.map (dividedPower C)).prod := by
  induction w with
  | nil => exact (congrArg γ.symm (K0.divClass_nil _ _)).trans (map_one γ.symm)
  | cons p w ih =>
    refine (congrArg γ.symm (K0.divClass_cons _ _ p w)).trans ((map_mul γ.symm _ _).trans ?_)
    rw [ih, ← hγ.map_dividedPower, RingEquiv.symm_apply_apply, List.map_cons, List.prod_cons]

omit [Fact (IsHomogeneous C.pairing Q)] hd hγ in
/-- The product of the divided powers of a sequence has the weight of the sequence. -/
theorem prod_dividedPower_mem_weightSpace (w : List (I × ℕ)) :
    ((w.map (dividedPower C)).prod : LusztigAlgebraB C) ∈
      weightSpace C (Multiset.toFinsupp (divContent w)) := by
  induction w with
  | nil => simpa [divContent] using one_mem_weightSpace C
  | cons p w ih =>
    have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1) p.1 p.2) ih
    have h1 : Finsupp.single p.1 p.2 + Multiset.toFinsupp (divContent w) =
        Multiset.toFinsupp (divContent (p :: w)) := by
      simp [divContent, Multiset.toFinsupp_singleton, Finsupp.smul_single]
    rw [← h1]
    exact h

/-- The isomorphism respects the weights. -/
theorem IsRealisation.symm_of_mem_weightSpace (ν : Multiset I) (x : K₀ C.pairing Q ν) :
    (γ.symm (DirectSum.of (K₀ C.pairing Q) ν x) : LusztigAlgebraB C) ∈
      weightSpace C (Multiset.toFinsupp ν) := by
  have key : ∀ z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass C.pairing Q)),
      (γ.symm (DirectSum.of (K₀ C.pairing Q) ν (z ν)) : LusztigAlgebraB C) ∈
        weightSpace C (Multiset.toFinsupp ν) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      by_cases h : divContent w = ν
      · subst h
        have h1 : DirectSum.of (K₀ C.pairing Q) _ (K0.divClass C.pairing Q w (divContent w)) =
            K0.divClass C.pairing Q w := congrArg _ (DirectSum.of_eq_same _ _)
        rw [h1]
        exact (hγ.symm_divClass w).symm ▸ prod_dividedPower_mem_weightSpace w
      · have h1 : K0.divClass C.pairing Q w ν = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
        rw [h1, map_zero]
        exact (map_zero γ.symm).symm ▸ zero_mem _
    | zero =>
      rw [DirectSum.zero_apply, map_zero]
      exact (map_zero γ.symm).symm ▸ zero_mem _
    | add y z _ _ hy hz =>
      rw [DirectSum.add_apply, map_add]
      exact (map_add γ.symm _ _).symm ▸ add_mem hy hz
    | smul r z _ hz =>
      have h1 : DirectSum.of (K₀ C.pairing Q) ν ((r • z) ν) =
          r • DirectSum.of (K₀ C.pairing Q) ν (z ν) :=
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ C.pairing Q) ν).map_smul r (z ν)
      rw [h1]
      exact (hγ.symm_smul r _).symm ▸ Submodule.smul_mem _ (laurentEquiv r : RatFunc ℚ) hz
  have h := key (DirectSum.of (K₀ C.pairing Q) ν x) (K0.span_divClass C.pairing Q ▸ trivial)
  rwa [DirectSum.of_eq_same] at h

omit hγ [Fact (IsHomogeneous C.pairing Q)] hd [DecidableEq I] in
/-- The product of the divided powers of a word is the monomial of the word. -/
theorem prod_dividedPower_simpleWord (w : List I) :
    (((simpleWord w).map (dividedPower C)).prod : integralForm C) = integralWord C w := by
  induction w with
  | nil => exact Subtype.ext (map_one (mk C)).symm
  | cons i w ih =>
    have h : ((simpleWord (i :: w)).map (dividedPower C)).prod =
        dividedPower C (i, 1) * ((simpleWord w).map (dividedPower C)).prod := List.prod_cons
    rw [h, ih]
    refine Subtype.ext ?_
    rw [coe_integralWord, LusztigFree.word_cons, map_mul, mk_ι]
    exact congrArg (· * _) (dividedPower_one _ _)

/-- The class of the module `R(ν) 1_s` of a sequence `s` goes to the monomial of `s`. -/
theorem IsRealisation.symm_idem {ν : Multiset I} (s : Seq ν) :
    (γ.symm (DirectSum.of (K₀ C.pairing Q) ν (KTheory.GradedK0.of (Datum.single (idem Q s)
      (KLRAlgebra.idem_mul_idem Q s) (idem_mem_grading C.pairing Q ν s) 0).module
        (Datum.isFGProjective_module _))) : LusztigAlgebraB C) =
      LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn s.1)) := by
  obtain ⟨ν', s', h, hs, e⟩ := K0.exists_seq_divClass_simpleWord C.pairing Q s.1
  have h1 : List.ofFn s'.1 = List.ofFn s.1 := by
    rw [List.ofFn_congr h]
    exact congrArg List.ofFn (funext fun a => hs _)
  obtain rfl : ν' = ν := by
    rw [← s.2, ← s'.2, Fin.univ_val_map, Fin.univ_val_map, h1]
  obtain rfl : s' = s := Subtype.ext (List.ofFn_injective h1)
  rw [← coe_integralWord, ← prod_dividedPower_simpleWord, ← hγ.symm_divClass, e]
  rfl

section Projectives

/-- The members of the canonical basis whose weight is given by a multiset. -/
abbrev MultisetMember (C : CartanDatum I) (ν : Multiset I) :=
  {b : LusztigAlgebraB C // b ∈ canonicalBasis C ∧ b ∈ weightSpace C (Multiset.toFinsupp ν)}

variable {ν : Multiset I}
  (hγc : ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔
    ∃ P : IndecomposableProjective C.pairing Q, P.IsSelfDualShift 0 ∧ γ x = P.k0)

include hγc in
/-- The members of the canonical basis are the classes of the self-dual indecomposable projective
modules. -/
theorem IsRealisation.exists_module (b : MultisetMember C ν) :
    ∃ (X : GradedModuleCatB (grading C.pairing Q ν)) (hX : GradedModuleCatB.isFGProjective _ X),
      Indecomposable X ∧ IsSelfDual C.pairing Q ν X ∧
        γ.symm (DirectSum.of (K₀ C.pairing Q) ν (KTheory.GradedK0.of X hX)) = b.1 := by
  obtain ⟨b, hb, hν⟩ := b
  obtain ⟨⟨ν', X, hX, hXi⟩, hP, h⟩ := (hγc ⟨b, mem_integralForm_of_mem_canonicalBasis C hb⟩).1 hb
  have h1 : (γ.symm (DirectSum.of (K₀ C.pairing Q) ν' (KTheory.GradedK0.of X hX)) :
      LusztigAlgebraB C) = b := congrArg Subtype.val (γ.symm_apply_eq.2 h.symm)
  have h2 := hγ.symm_of_mem_weightSpace ν' (KTheory.GradedK0.of X hX)
  rw [h1] at h2
  obtain rfl : ν' = ν := by
    by_contra hne
    refine form_self_ne_zero_of_mem_canonicalBasis C hb ?_
    have h3 : b = 0 := ((iSupIndep_weightSpace C).pairwiseDisjoint fun h =>
      hne (Multiset.toFinsupp.injective h)).le_bot ⟨h2, hν⟩
    rw [h3, map_zero]
  exact ⟨X, hX, hXi, isSelfDual_of_isSelfDualShift_zero hP, h1⟩

variable (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading C.pairing Q ν))

include h hγc in
/-- There are indecomposable projective modules `P b`, for the members `b` of the canonical basis of
weight `ν`, such that every module `R(ν) 1_i` is a direct sum of shifts of the `P b` in the same way
as the monomial of `i` is a sum of multiples of the `b`. -/
theorem IsRealisation.exists_projectives (ν : Multiset I) :
    ∃ P : MultisetMember C ν → GradedModuleCatB (grading C.pairing Q ν),
      (∀ b, GradedModuleCatB.isFGProjective _ (P b) ∧ Indecomposable (P b)) ∧
      ∀ i : Seq ν, ∃ (n : ℕ) (b : Fin n → MultisetMember C ν) (s : Fin n → ℤ),
        Nonempty ((Datum.single (idem Q i) (KLRAlgebra.idem_mul_idem Q i)
          (idem_mem_grading C.pairing Q ν i) 0).module ≅ ⨁ fun j => (P (b j)).shift (s j)) ∧
        LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn i.1)) =
          ∑ j, (RatFunc.X : RatFunc ℚ) ^ s j • ((b j).1 : LusztigAlgebraB C) := by
  classical
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos C.pairing Q fun i => by
    rw [hd.out i]
    norm_num
  obtain ⟨-, -, hfin⟩ := bddBelow_and_finite_grading (c := C.pairing) (Q := Q) (ν := ν)
  choose P hP hPi hPd hPc using hγ.exists_module (ν := ν) hγc
  refine ⟨P, fun b => ⟨hP b, hPi b⟩, fun i => ?_⟩
  let D := Datum.single (idem Q i) (KLRAlgebra.idem_mul_idem Q i)
    (idem_mem_grading C.pairing Q ν i) 0
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := GradedModuleCatB.exists_iso_biproduct_isLocalRing_end hfin D.obj
  have hYi (j) : Indecomposable (Y j).obj := K0.indecomposable_of_isLocalRing_end _ (hY j)
  choose t ht using fun j => (existsUnique_isSelfDualShift_of_hasPositiveFrame h
    ⟨ν, (Y j).obj, (Y j).property, hYi j⟩).exists
  have hsh (j) : GradedModuleCatB.isFGProjective _ ((Y j).obj.shift (t j)) :=
    (GradedModuleCatB.isFGProjective_shift_iff _ _).2 (Y j).property
  let x (j) : integralForm C := γ.symm (DirectSum.of (K₀ C.pairing Q) ν
    (KTheory.GradedK0.of ((Y j).obj.shift (t j)) (hsh j)))
  have hx (j) : (x j : LusztigAlgebraB C) ∈ canonicalBasis C :=
    (hγc _).2 ⟨⟨ν, (Y j).obj.shift (t j), hsh j, GradedModuleCatB.indecomposable_shift (hYi j) _⟩,
      IsSelfDual.of_iso _ _ _ (ht j) (GradedModuleCatB.shiftZeroIso _).symm,
      γ.apply_symm_apply _⟩
  let b (j) : MultisetMember C ν := ⟨x j, hx j, hγ.symm_of_mem_weightSpace ν _⟩
  have hiso (j) : Nonempty (P (b j) ≅ (Y j).obj.shift (t j)) := by
    have h1 : DirectSum.of (K₀ C.pairing Q) ν (KTheory.GradedK0.of (P (b j)) (hP (b j))) =
        DirectSum.of (K₀ C.pairing Q) ν (KTheory.GradedK0.of _ (hsh j)) :=
      γ.symm.injective (Subtype.ext (hPc (b j)))
    have hZi := GradedModuleCatB.indecomposable_shift (hYi j) (t j)
    refine (coeff_pairing_of_isSelfDual (h ν) hB (hP _) (hsh j) (hPi _) hZi (hPd _) (ht j)).2.1 ?_
    rw [h1, (coeff_pairing_of_isSelfDual (h ν) hB (hsh j) (hsh j) hZi hZi (ht j) (ht j)).2.2
      ⟨Iso.refl _⟩]
    exact one_ne_zero
  refine ⟨n, b, fun j => -t j, ⟨?_⟩, ?_⟩
  · exact (GradedModuleCatB.isFGProjective _).ι.mapIso e ≪≫ GradedModuleCatB.biproductObjIso Y ≪≫
      biproduct.mapIso fun j => (GradedModuleCatB.shiftShiftNegIso _ (t j)).symm ≪≫
        (CategoryTheory.shiftFunctor _ (-t j)).mapIso (hiso j).some.symm
  · rw [← hγ.symm_idem i]
    have h1 : (KTheory.GradedK0.of D.module D.isFGProjective_module : K₀ C.pairing Q ν) =
        ∑ j, (LaurentPolynomial.T (-t j) : ℤ[T;T⁻¹]) • KTheory.GradedK0.of _ (hsh j) :=
      ((KTheory.SplitK0.of_iso e).trans (KTheory.SplitK0.of_biproduct Y)).trans
        (Finset.sum_congr rfl fun j _ => KTheory.GradedK0.of_eq_T_smul_of_iso_shift _ (hsh j)
          (GradedModuleCatB.shiftShiftNegIso _ (t j)).symm)
    have h2 := congrArg (fun z => γ.symm (DirectSum.of (K₀ C.pairing Q) ν z)) h1
    refine (congrArg Subtype.val h2).trans ?_
    have h3 : γ.symm (DirectSum.of (K₀ C.pairing Q) ν (∑ j,
        (LaurentPolynomial.T (-t j) : ℤ[T;T⁻¹]) • KTheory.GradedK0.of _ (hsh j))) =
          ∑ j, laurentEquiv (LaurentPolynomial.T (-t j)) • x j := by
      refine (congrArg γ.symm (map_sum (DirectSum.of (K₀ C.pairing Q) ν) _ _)).trans
        ((map_sum γ.symm _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
      exact (congrArg γ.symm (DirectSum.of_smul ℤ[T;T⁻¹] ν _ _)).trans (hγ.symm_smul _ _)
    rw [h3, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← coe_laurentEquiv_T]
    rfl

include hγ h hγc in
/-- There are idempotents `ε b` of `R(ν)`, for the members `b` of the canonical basis, such that
every module `R(ν) 1_i` is a direct sum of shifts of the modules `R(ν) ε b` in the same way as the
monomial of `i` is a sum of multiples of the `b`. -/
theorem IsRealisation.exists_isGradedDecomposition (ν : Multiset I) :
    ∃ (ε : MultisetMember C ν → KLRAlgebra Q ν) (a : MultisetMember C ν → ℤ),
      (∀ b, ε b ∈ grading C.pairing Q ν 0 ∧ ε b * ε b = ε b) ∧
      ∀ i : Seq ν, ∃ (n : ℕ) (b : Fin n → MultisetMember C ν) (s : Fin n → ℤ),
        IsGradedDecomposition (grading C.pairing Q ν) (idem Q i) ε a b s ∧
        LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn i.1)) =
          ∑ j, (RatFunc.X : RatFunc ℚ) ^ s j • ((b j).1 : LusztigAlgebraB C) := by
  obtain ⟨P, hP, hPw⟩ := hγ.exists_projectives hγc h ν
  obtain ⟨-, -, hfin⟩ := bddBelow_and_finite_grading (c := C.pairing) (Q := Q) (ν := ν)
  obtain ⟨r, e, -, he, h0, hs, -⟩ := h ν
  choose l a _ f using fun b => GradedModuleCatB.exists_iso_single hfin he h0 hs (hP b).1 (hP b).2
  refine ⟨fun b => e (l b), a, fun b => ⟨h0 _, he.idem _⟩, fun i => ?_⟩
  obtain ⟨n, b, s, ⟨Φ⟩, hw⟩ := hPw i
  refine ⟨n, b, s, isGradedDecomposition_of_iso (fun b => he.idem (l b)) (fun b => h0 (l b)) _ _
    (Φ ≪≫ biproduct.mapIso fun j => ?_), hw⟩
  exact (CategoryTheory.shiftFunctor _ (s j)).mapIso (f (b j)).some ≪≫
    (GradedModuleCatB.nonempty_single_shift_iso _ _ _ _ _).some

end Projectives

end ComparisonTheorems.GeometricCanonicalBasis
