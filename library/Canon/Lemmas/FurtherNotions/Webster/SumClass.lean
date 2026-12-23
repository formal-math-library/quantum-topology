import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.ClassRealised
import Canon.Lemmas.FloerLinks.Webster.ClassScalars
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules

/-!
# The class of a complex of projective modules of triples

The class of a complex of `C↑` whose terms are finite sums of the modules `T^λ e(t)` with shifted
degrees is the alternating sum of the vectors of the triples, with the powers of `q` of the shifts
as coefficients.

## Main definitions

* `FurtherNotions.WebsterClass.TripleComplex`: the complexes of sums of shifted modules of triples.
* `FurtherNotions.WebsterClass.TripleComplex.coefficient`: the coefficient of a triple.
* `FurtherNotions.WebsterClass.TripleComplex.alternatingSum`: the alternating sum of the terms.

## Main result

* `FurtherNotions.WebsterClass.TripleComplex.isClass`: the class of such a complex.
-/

noncomputable section

universe u v

open CategoryTheory Limits

open scoped LaurentPolynomial TensorProduct

namespace FurtherNotions.WebsterClass

open KLR KLR.CupCap FoamCat.Webster QuantumGroup FloerLinks.Webster

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A complex of `C↑` in each block whose terms are finite sums of the projective modules `T^λ e(t)`
of triples, with the degrees raised by `deg`. The idempotents `e(t)` are not zero, and only finitely
many blocks occur. -/
structure TripleComplex {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] {l : ℕ}
    (ls : Fin l → I → ℕ) where
  /-- The complexes. -/
  cplx (ν : Multiset I) : Cplx C Q D ls ν
  /-- The number of the summands of a term. -/
  num (ν : Multiset I) (i : ℤ) : ℕ
  /-- The triples of the summands. -/
  triple (ν : Multiset I) (i : ℤ) : Fin (num ν i) → StendhalTriple ls ν
  /-- The shifts of the summands. -/
  deg (ν : Multiset I) (i : ℤ) : Fin (num ν i) → ℤ
  /-- The terms are the sums. -/
  iso (ν : Multiset I) (i : ℤ) : (cplx ν).obj.X i ≅
    ⨁ fun x => (gradingShift C Q D ls ν (deg ν i x)).obj (projObj C Q D (triple ν i x))
  /-- The idempotents are not zero. -/
  idem_ne_zero (ν : Multiset I) (i : ℤ) (x : Fin (num ν i)) :
    TensorProductAlgebra.idem Q ls (triple ν i x) ≠ 0
  /-- Only finitely many blocks occur. -/
  finite : {ν | ∃ i, num ν i ≠ 0}.Finite

namespace TripleComplex

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {l : ℕ}
  {ls : Fin l → I → ℕ} (R : TripleComplex C Q D ls) {ν : Multiset I}

/-- The graded dimensions of a term. -/
theorem pieceSeries_eq (s : StendhalTriple ls ν) (i : ℤ) :
    pieceSeries s ((R.cplx ν).obj.X i) =
      ∑ x, shiftSeries (R.deg ν i x) * gram C Q D ls s (R.triple ν i x) := by
  refine qSeries_ext fun j => ?_
  rw [coeff_pieceSeries, ((piece C Q D ls s j).mapIso (R.iso ν i)).toLinearEquiv.finrank_eq]
  refine (congrArg Nat.cast (finrank_piece_biproduct _ s j)).trans ?_
  rw [Nat.cast_sum, coeff_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finrank_piece_gradingShift, ← pieceSeries_projObj]
  exact (HahnSeries.coeff_single_mul.trans (one_mul _)).symm

/-- The projective module of a triple is not zero in degree `0` if its idempotent is not zero. -/
theorem gramDim_self_ne_zero {s : StendhalTriple ls ν} (hs : TensorProductAlgebra.idem Q ls s ≠ 0) :
    gramDim C Q D s s 0 ≠ 0 := by
  have : IsNoetherian k (TensorProductAlgebra Q ls ν) :=
    @isNoetherian_of_isNoetherianRing_of_finite k _ _
      (instRingTensorProductAlgebra Q ls ν).toAddCommGroup
      (instAlgebraTensorProductAlgebra Q ls ν).toModule _
      (TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _)
  have : Module.Finite k ((grading C Q D ls ν 0).map (cutMap Q ls s s)) :=
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  have h : TensorProductAlgebra.idem Q ls s ∈ (grading C Q D ls ν 0).map (cutMap Q ls s s) :=
    ⟨_, TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q ls s, by
      show TensorProductAlgebra.idem Q ls s * TensorProductAlgebra.idem Q ls s *
        TensorProductAlgebra.idem Q ls s = _
      rw [TensorProductAlgebra.idem_mul_idem Q ls s, TensorProductAlgebra.idem_mul_idem Q ls s]⟩
  intro h0
  have := Module.finrank_zero_iff.1 h0
  exact hs (congrArg Subtype.val (Subsingleton.elim (⟨_, h⟩ :
    (grading C Q D ls ν 0).map (cutMap Q ls s s)) 0))

/-- A term is not zero in the degree of the shift of a summand. -/
theorem deg_ne_bot (i : ℤ) (x : Fin (R.num ν i)) :
    ((R.cplx ν).obj.X i).obj.deg (R.deg ν i x) ≠ ⊥ := by
  intro h
  have := subsingleton_piece_of_deg (R.triple ν i x) (R.deg ν i x) _ h
  have h0 : QSeries.coeff (pieceSeries (R.triple ν i x) ((R.cplx ν).obj.X i))
      (R.deg ν i x) = 0 := by
    rw [coeff_pieceSeries, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hterm (y) : QSeries.coeff (shiftSeries (R.deg ν i y) *
      gram C Q D ls (R.triple ν i x) (R.triple ν i y)) (R.deg ν i x) =
        (gramDim C Q D (R.triple ν i x) (R.triple ν i y) (R.deg ν i x - R.deg ν i y) : ℤ) :=
    HahnSeries.coeff_single_mul.trans ((one_mul _).trans (coeff_gram _ _ _))
  rw [R.pieceSeries_eq, coeff_finsetSum, Finset.sum_congr rfl fun y _ => hterm y] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Int.natCast_nonneg _).1 h0 x
    (Finset.mem_univ x)
  rw [sub_self] at h1
  exact gramDim_self_ne_zero (R.idem_ne_zero ν i x) (Int.natCast_eq_zero.1 h1)

/-- The shifts are bounded below. -/
theorem exists_lt_deg (ν : Multiset I) : ∃ B : ℤ, ∀ i x, B < R.deg ν i x := by
  obtain ⟨M, N, h⟩ := (R.cplx ν).property
  refine ⟨M - D * N, fun i x => ?_⟩
  have hx := R.deg_ne_bot i x
  have h1 : ¬(N ≤ i ∨ D * i + R.deg ν i x ≤ M) := fun h0 => hx (h i _ h0)
  push Not at h1
  have := Int.mul_le_mul_of_nonneg_left h1.1.le (Int.natCast_nonneg D)
  omega

open scoped Classical in
/-- The part of a triple in a term: the sum of the `q^(-d/D)` for its summands with shift `d`. -/
def part (u : StendhalTriple ls ν) (i : ℤ) : QSeries :=
  ∑ x with R.triple ν i x = u, shiftSeries (R.deg ν i x)

open scoped Classical in
/-- The coefficient of a triple: the alternating sum of the powers `q^(-d/D)` for the shifts `d` of
the summands of the triple. -/
def coefficient (u : StendhalTriple ls ν) : QSeries :=
  (⟨fun j => ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      ((Finset.univ.filter fun x => R.triple ν i x = u ∧ R.deg ν i x = j).card : ℤ), by
    obtain ⟨B, hB⟩ := R.exists_lt_deg ν
    refine (BddBelow.isWF ⟨B, fun j hj => le_of_not_gt fun hlt => Function.mem_support.1 hj
      (finsum_eq_zero_of_forall_eq_zero fun i => ?_)⟩).isPWO
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx =>
      (hlt.trans (hB i x)).ne' hx.2), Nat.cast_zero, mul_zero]⟩ : LaurentSeries ℤ)

/-- Up to a given degree the coefficient of a triple is the alternating sum of finitely many
parts. -/
theorem coeff_coefficient (u : StendhalTriple ls ν) {S : Finset ℤ} {j : ℤ}
    (hS : ∀ i x, R.deg ν i x ≤ j → i ∈ S) :
    QSeries.coeff (R.coefficient u) j =
      QSeries.coeff (∑ i ∈ S, (i.negOnePow : ℤ) • R.part u i) j := by
  classical
  rw [coeff_finsetSum]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  · by_contra hc
    refine hi ?_
    show _ * _ = (0 : ℤ)
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => hc (hS i x hx.2.le)),
      Nat.cast_zero, mul_zero]
  · rw [coeff_zsmul, part, coeff_finsetSum, ← Finset.filter_filter, Finset.card_filter,
      Nat.cast_sum]
    refine congrArg ((i.negOnePow : ℤ) * ·) (Finset.sum_congr rfl fun x _ => ?_)
    refine Eq.trans ?_ (HahnSeries.coeff_single (a := R.deg ν i x) (b := j) (r := (1 : ℤ))).symm
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h : R.deg ν i x = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

variable [NeZero D]

/-- Only finitely many terms have a summand with a shift up to a given one. -/
theorem finite_deg_le (ν : Multiset I) (J : ℤ) : {i | ∃ x, R.deg ν i x ≤ J}.Finite := by
  obtain ⟨M, N, h⟩ := (R.cplx ν).property
  refine (Set.finite_Icc (-|M - J|) N).subset fun i ⟨x, hx⟩ => ?_
  have h1 : ¬(N ≤ i ∨ D * i + R.deg ν i x ≤ M) := fun h0 => R.deg_ne_bot i x (h i _ h0)
  push Not at h1
  refine ⟨?_, h1.1.le⟩
  by_contra hlt
  push Not at hlt
  have hD : (1 : ℤ) ≤ D := by exact_mod_cast NeZero.one_le
  nlinarith [le_abs_self (M - J), neg_abs_le (M - J), abs_nonneg (M - J)]

/-- **The Euler characteristics of the complex** are the combination of the graded dimensions with
the coefficients of the triples. -/
theorem eulerSeries_eq (s : StendhalTriple ls ν) :
    eulerSeries s ((scaledQuasiIso C Q D ls ν).Q.obj (R.cplx ν)) =
      ∑ u, R.coefficient u * gram C Q D ls s u := by
  classical
  obtain ⟨B, hB⟩ := exists_forall_coeff_eq_zero fun u => gram C Q D ls s u
  refine qSeries_ext fun J => ?_
  obtain ⟨S₀, hS₀⟩ := exists_coeff_eulerSeries_eq_sum s (R.cplx ν) J
  let S := S₀ ∪ (R.finite_deg_le ν (J - B)).toFinset
  refine (coeff_eulerSeries s _ J).trans ((hS₀ S Finset.subset_union_left J le_rfl).trans ?_)
  have h1 (i : ℤ) : pieceSeries s ((R.cplx ν).obj.X i) =
      ∑ u, R.part u i * gram C Q D ls s u := by
    rw [R.pieceSeries_eq, ← Finset.sum_fiberwise _ (R.triple ν i)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [part, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have h2 : ∑ i ∈ S, (i.negOnePow : ℤ) • pieceSeries s ((R.cplx ν).obj.X i) =
      ∑ u, (∑ i ∈ S, (i.negOnePow : ℤ) • R.part u i) * gram C Q D ls s u := by
    simp only [h1, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm
  rw [h2, coeff_finsetSum, coeff_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm, mul_comm (R.coefficient u)]
  refine coeff_mul_congr (hB u) fun j hj => (R.coeff_coefficient u fun i x hx => ?_).symm
  exact Finset.mem_union_right _ ((R.finite_deg_le ν (J - B)).mem_toFinset.2 ⟨x, hx.trans hj⟩)

end TripleComplex

section Class

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w) {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- The object of `𝒱^λ` that the complex represents. -/
def TripleComplex.toCat {ls : Fin n → I → ℕ} (R : TripleComplex C Q D ls) : Cat C Q D ls :=
  fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (R.cplx ν)

/-- The alternating sum of the classes of the terms: the sum of the vectors of the triples with
their coefficients. -/
def TripleComplex.alternatingSum (R : TripleComplex C Q D (labels C w r)) : Completion col r :=
  ∑ᶠ ν, ∑ᶠ t : StendhalTriple (labels C w r) ν,
    R.coefficient t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t

/-- **The class of a complex of projective modules of triples** is the alternating sum of the
classes of its terms. -/
theorem TripleComplex.isClass [NeZero D] (R : TripleComplex C Q D (labels C w r))
    (hD : (D : ℤ) = C.index) : IsClass Q D col R.toCat (R.alternatingSum col) := by
  refine (isClass_iff_of_eq_index hD).2 ⟨fun ν t => R.coefficient t, R.finite.subset ?_,
    fun ν s j => ?_, rfl⟩
  · rintro ν ⟨t, ht⟩
    by_contra hc
    refine ht (qSeries_ext fun j => finsum_eq_zero_of_forall_eq_zero fun i => ?_)
    have h0 : R.num ν i = 0 := by
      by_contra h0
      exact hc ⟨i, h0⟩
    have : IsEmpty (Fin (R.num ν i)) := by
      rw [h0]
      exact Fin.isEmpty'
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
  · rw [finsum_eq_sum_of_fintype, ← R.eulerSeries_eq]
    exact coeff_eulerSeries s _ j

end Class

end FurtherNotions.WebsterClass

end
