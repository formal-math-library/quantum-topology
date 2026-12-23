import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.KTheory.EulerFormBasis
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Character
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.ShortProofs.Webster.ClassExamples

/-!
# Classes of simple modules with one black strand

A character of a block that vanishes in the degrees other than `0` gives a graded module on the
ground field. For two red strands of weight `1` at `i` and one black strand `i` these are the two
simple modules. The one of the black strand at the right end has the class `F_i v₁ ⊗ v₀`, a pure
tensor, and the one of the black strand between the red ones `v₁ ⊗ F_i v₀ - q^(-d_i) F_i v₁ ⊗ v₀`.

## Main definitions

* `FurtherTheory.WebsterClass.characterModule`: the module of a character.
* `FurtherTheory.WebsterClass.simpleModule`: the simple module of a position of the black strand.

## Main results

* `FurtherTheory.WebsterClass.gram_onePos`: the graded dimensions for one black strand.
* `FurtherTheory.WebsterClass.isClass_moduleObject_sum`: the class of a module whose graded
  dimensions are a combination of those of projective modules.
* `FurtherTheory.WebsterClass.pieceSeries_simpleModule_two`: for two red strands the graded
  dimensions of the simple modules are such combinations.
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FurtherTheory.WebsterClass

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup FloerLinks.Webster
  ShortProofs.WebsterClass

section Character

variable {I k : Type u} [Field k] (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}
  (χ : TensorProductAlgebra Q ls ν →ₐ[k] k)
  (hχ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ grading C Q D ls ν n, χ x = 0)

/-- The ground field as a graded module on which a block acts by a character. -/
def characterCarrier : GradedModuleCatB (grading C Q D ls ν) where
  carrier := k
  isModule := Module.compHom k (χ : TensorProductAlgebra Q ls ν →+* k)
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := fun {m n a x} ha hx => (GradedModule.smul_mem_concentratedAt (K := k) (V := k) 0
    (show χ a ∈ GradedModule.trivialGrading k m by
      by_cases hm : m = 0
      · rw [hm]
        exact GradedModule.mem_trivialGrading_zero _
      · exact (GradedModule.mem_trivialGrading_of_ne hm).2 (hχ m hm a ha)) hx :)

/-- Over the ground field it is the ground field. -/
def characterEquiv : RestrictScalars k (TensorProductAlgebra Q ls ν)
    (characterCarrier C Q D ls χ hχ) ≃ₗ[k] k :=
  { RestrictScalars.addEquiv k (TensorProductAlgebra Q ls ν) (characterCarrier C Q D ls χ hχ) with
    map_smul' := fun r x => by
      let x' : k := x
      show χ (algebraMap k _ r) * x' = r * x'
      rw [AlgHom.commutes]
      rfl }

/-- The finite-dimensional graded module of a character. -/
def characterModule : Mod C Q D ls ν :=
  ⟨characterCarrier C Q D ls χ hχ, Module.Finite.equiv (characterEquiv C Q D ls χ hχ).symm⟩

/-- The module is one dimension in degree `0` at the triples on whose idempotent the character is
`1`, and zero elsewhere. -/
theorem finrank_piece_characterModule (s : StendhalTriple ls ν) (j : ℤ)
    [Decidable (χ (idem Q ls s) = 1)] :
    Module.finrank k ((piece C Q D ls s j).obj (characterModule C Q D ls χ hχ)) =
      if χ (idem Q ls s) = 1 ∧ j = 0 then 1 else 0 := by
  let M := characterModule C Q D ls χ hχ
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    let one : pieceSubspace C Q D ls s 0 M :=
      ⟨(1 : k), GradedModule.mem_concentratedAt_self (G := k) 0 1, by
        show χ (idem Q ls s) * (1 : k) = 1
        rw [h1, one_mul]⟩
    refine finrank_eq_one one (fun h => one_ne_zero (α := k) (congrArg Subtype.val h)) fun x => ?_
    refine ⟨(show k from x.1), Subtype.ext ?_⟩
    show χ (algebraMap k _ (show k from x.1)) * (1 : k) = _
    rw [AlgHom.commutes]
    exact mul_one _
  · have hz : ∀ x : pieceSubspace C Q D ls s j M, (show k from x.1) = 0 := fun x => by
      by_contra hx
      refine h ⟨?_, ?_⟩
      · have h2 : χ (idem Q ls s) * (show k from x.1) = (show k from x.1) := x.2.2
        exact mul_right_cancel₀ hx (h2.trans (one_mul _).symm)
      · by_contra hj
        exact hx ((GradedModule.mem_concentratedAt_of_ne hj).1 x.2.1)
    have : Subsingleton (pieceSubspace C Q D ls s j M) :=
      ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
    exact Module.finrank_zero_of_subsingleton (M := pieceSubspace C Q D ls s j M)

end Character

section Gram

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (ls : Fin l → I → ℕ)

/-- The graded dimension of `e(s) T^λ e(t)` from a basis of homogeneous elements. -/
theorem gram_of_basis {ν : Multiset I} (s t : StendhalTriple ls ν) {J : Type} [Fintype J]
    (b : J → TensorProductAlgebra Q ls ν) (deg : J → ℤ) (hli : LinearIndependent k b)
    (hspan : ∀ x, idem Q ls s * x * idem Q ls t = x ↔ x ∈ Submodule.span k (Set.range b))
    (hdeg : ∀ j, b j ∈ grading C Q D ls ν (deg j)) :
    gram C Q D ls s t = ∑ j, QSeries.single (deg j) 1 := by
  classical
  refine qSeries_ext fun m => ?_
  have hcorner : (grading C Q D ls ν m).map (cutMap Q ls s t) =
      IdemModule.corner (grading C Q D ls ν) (idem Q ls s) (idem Q ls t) m := by
    refine le_antisymm ?_ fun x ⟨hx, hxm⟩ => ⟨x, hxm, hx⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · show idem Q ls s * (idem Q ls s * x * idem Q ls t) * idem Q ls t =
        idem Q ls s * x * idem Q ls t
      rw [← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc (_ * x), idem_mul_idem]
    · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
        (idem_mem_grading (form C D) (symmetrizer C D) Q ls s) hx)
        (idem_mem_grading (form C D) (symmetrizer C D) Q ls t)
      rw [zero_add, add_zero] at h
      exact h
  rw [coeff_gram, gramDim, hcorner, IdemModule.finrank_corner_of_basis _ _ b deg hli hspan hdeg,
    coeff_finsetSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = HahnSeries.coeff (HahnSeries.single _ (1 : ℤ)) m
  rw [HahnSeries.coeff_single]
  by_cases h : deg j = m
  · rw [if_pos h, if_pos h.symm, Nat.cast_one]
  · rw [if_neg h, if_neg (Ne.symm h), Nat.cast_zero]

/-- The graded dimensions for one black strand. -/
theorem gram_onePos (i : I) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    gram C Q D ls (StendhalTriple.onePos ls i q) (StendhalTriple.onePos ls i p) =
      ∑ a ∈ Finset.range (min (lamSum ls i p) (lamSum ls i q)),
        QSeries.single (2 * symmetrizer C D i * (a : ℕ) +
          symmetrizer C D i * |(lamSum ls i q : ℤ) - lamSum ls i p|) 1 :=
  (gram_of_basis C Q D ls _ _ (oneBasis Q ls i p q) _ (linearIndependent_oneBasis Q ls i hp hq)
    (idem_mul_mul_idem_eq_iff Q ls i hp hq) (oneBasis_mem_grading Q ls i _ _ hp hq)).trans
    (Fin.sum_univ_eq_sum_range (fun a : ℕ => QSeries.single (2 * symmetrizer C D i * (a : ℕ) +
      symmetrizer C D i * |(lamSum ls i q : ℤ) - lamSum ls i p|) 1) _)

end Gram

section Combination

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)] {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- A module whose graded dimensions are a combination of those of projective modules has the same
combination of the vectors of their triples as class. -/
theorem isClass_moduleObject_sum (hD : (D : ℤ) = C.index) {ν : Multiset I}
    (M : Mod C Q D (labels C w r) ν)
    (f : StendhalTriple (labels C w r) ν → QSeries)
    (hM : ∀ s, pieceSeries s M = ∑ t, f t * gram C Q D (labels C w r) s t) :
    IsClass Q D col (moduleObject C Q D (labels C w r) M)
      (∑ t, (f t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) := by
  classical
  let a : ∀ μ : Multiset I, StendhalTriple (labels C w r) μ → QSeries := fun μ u =>
    if h : μ = ν then f (h ▸ u) else 0
  refine (isClass_iff_of_eq_index hD).2 ⟨a, (Set.finite_singleton ν).subset fun μ ⟨u, hu⟩ =>
    by_contra fun h => hu (dif_neg h), fun μ s j => ?_, ?_⟩
  · by_cases hμ : μ = ν
    · subst hμ
      rw [eulerCoeff_moduleObject, hM, finsum_eq_sum_of_fintype]
      simp [a]
    · rw [eulerCoeff_moduleObject_of_ne C Q D _ M hμ,
        finsum_eq_zero_of_forall_eq_zero fun u => by simp [a, hμ]]
      exact HahnSeries.coeff_zero
  · rw [finsum_eq_single _ ν fun μ hμ => finsum_eq_zero_of_forall_eq_zero fun u => by
        simp only [a, dif_neg hμ]; exact TensorProduct.zero_tmul _ _, finsum_eq_sum_of_fintype]
    simp only [a, dif_pos]
    rfl

/-- The case of two triples. -/
theorem isClass_moduleObject_add (hD : (D : ℤ) = C.index) {ν : Multiset I}
    (M : Mod C Q D (labels C w r) ν)
    (t₁ t₂ : StendhalTriple (labels C w r) ν) (f₁ f₂ : QSeries)
    (hM : ∀ s, pieceSeries s M = f₁ * gram C Q D (labels C w r) s t₁ +
      f₂ * gram C Q D (labels C w r) s t₂) :
    IsClass Q D col (moduleObject C Q D (labels C w r) M)
      (f₁ ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t₁ + f₂ ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t₂ :
        Completion col r) := by
  classical
  have h := isClass_moduleObject_sum col Q D hD M
    (fun t => (if t = t₁ then f₁ else 0) + if t = t₂ then f₂ else 0) fun s => by
      simp [hM, add_mul, Finset.sum_add_distrib]
  have e : ∀ (t₀ : StendhalTriple (labels C w r) ν) (f : QSeries),
      ∑ t, ((if t = t₀ then f else 0 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t :
        Completion col r) = f ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t₀ := fun t₀ f => by
    refine (Finset.sum_eq_single t₀ (fun t _ ht => ?_)
      fun ht => absurd (Finset.mem_univ _) ht).trans (by rw [if_pos rfl])
    rw [if_neg ht]
    exact TensorProduct.zero_tmul _ _
  rw [← e t₁ f₁, ← e t₂ f₂]
  exact Eq.subst (motive := IsClass Q D col _) ((Finset.sum_congr rfl fun t _ =>
    TensorProduct.add_tmul _ _ _).trans Finset.sum_add_distrib) h

end Combination

section Simple

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)]

/-- The simple module of a position of the black strand among red strands of positive weights. -/
def simpleModule {l : ℕ} (ls : Fin l → I → ℕ) (i : I) (hls : ∀ m, 1 ≤ ls m i) {p : ℕ}
    (hp : p ≤ l) (hp0 : p ≠ 0) : Mod C Q D ls ({i} : Multiset I) :=
  characterModule C Q D ls (KhovanovStudies.WebsterCapBeside.positionCharacter Q ls i hls hp hp0)
    fun _ hn _ =>
      KhovanovStudies.WebsterCapBeside.positionCharacter_of_mem_grading Q ls i hls hp hp0 hn

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- It is one dimension in degree `0` at that position. -/
theorem finrank_piece_simpleModule {l : ℕ} (ls : Fin l → I → ℕ) (i : I) (hls : ∀ m, 1 ≤ ls m i)
    {p : ℕ} (hp : p ≤ l) (hp0 : p ≠ 0) (s : StendhalTriple ls ({i} : Multiset I)) (j : ℤ) :
    Module.finrank k ((piece C Q D ls s j).obj (simpleModule Q D ls i hls hp hp0)) =
      if s.pos = p ∧ j = 0 then 1 else 0 := by
  classical
  refine (finrank_piece_characterModule C Q D ls _ _ s j).trans ?_
  rw [KhovanovStudies.WebsterCapBeside.positionCharacter_idem]
  by_cases h : s.pos = p <;> simp [h]

variable (ls : Fin 2 → I → ℕ) (i : I) (h : ∀ m, ls m i = 1)

include h in
omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The graded dimensions for two red strands of weight `1` and one black strand. -/
theorem gram_two :
    (∀ s, gram C Q D ls (StendhalTriple.onePos ls i 0) s = 0) ∧
    (∀ s, gram C Q D ls s (StendhalTriple.onePos ls i 0) = 0) ∧
    gram C Q D ls (StendhalTriple.onePos ls i 1) (StendhalTriple.onePos ls i 1) = 1 ∧
    gram C Q D ls (StendhalTriple.onePos ls i 1) (StendhalTriple.onePos ls i 2) =
      QSeries.single (symmetrizer C D i) 1 ∧
    gram C Q D ls (StendhalTriple.onePos ls i 2) (StendhalTriple.onePos ls i 1) =
      QSeries.single (symmetrizer C D i) 1 ∧
    gram C Q D ls (StendhalTriple.onePos ls i 2) (StendhalTriple.onePos ls i 2) =
      1 + QSeries.single (2 * symmetrizer C D i) 1 := by
  have h0 : lamSum ls i 0 = 0 := lamSum_zero ls i
  have h1 : lamSum ls i 1 = 1 := (lamSum_succ ls i (p := 0) Nat.two_pos).trans
    (congrArg₂ (· + ·) h0 (h 0))
  have h2 : lamSum ls i 2 = 2 := (lamSum_succ ls i (p := 1) Nat.one_lt_two).trans
    (congrArg₂ (· + ·) h1 (h 1))
  have hz : idem Q ls (StendhalTriple.onePos ls i 0) = 0 := idem_eq_zero_of_isViolated Q ls
    ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le 2)).2 rfl)
  have hs : QSeries.single 0 1 = 1 := HahnSeries.single_zero_one
  refine ⟨fun s => gram_eq_zero C Q D ls _ s (Or.inl hz),
    fun s => gram_eq_zero C Q D ls s _ (Or.inr hz), ?_, ?_, ?_, ?_⟩
  · rw [gram_onePos C Q D ls i (by norm_num) (by norm_num), h1]
    simp [hs]
  · rw [gram_onePos C Q D ls i (by norm_num) (by norm_num), h1, h2]
    simp
  · rw [gram_onePos C Q D ls i (by norm_num) (by norm_num), h1, h2]
    simp
  · rw [gram_onePos C Q D ls i (by norm_num) (by norm_num), h2]
    simp [Finset.sum_range_succ, hs]

include h in
omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The graded dimensions of the simple modules are combinations of those of the projective
modules. -/
theorem pieceSeries_simpleModule_two (s : StendhalTriple ls ({i} : Multiset I)) :
    pieceSeries s (simpleModule Q D ls i (fun m => (h m).ge) le_rfl two_ne_zero : Mod C Q D ls _) =
        gram C Q D ls s (StendhalTriple.onePos ls i 2) -
          QSeries.single (symmetrizer C D i) 1 * gram C Q D ls s (StendhalTriple.onePos ls i 1) ∧
    pieceSeries s (simpleModule Q D ls i (fun m => (h m).ge) one_le_two one_ne_zero :
        Mod C Q D ls _) =
        (1 + QSeries.single (2 * symmetrizer C D i) 1) *
            gram C Q D ls s (StendhalTriple.onePos ls i 1) -
          QSeries.single (symmetrizer C D i) 1 *
            gram C Q D ls s (StendhalTriple.onePos ls i 2) := by
  have hpiece : ∀ {p : ℕ} (hp : p ≤ 2) (hp0 : p ≠ 0),
      pieceSeries s (simpleModule Q D ls i (fun m => (h m).ge) hp hp0 : Mod C Q D ls _) =
        if s.pos = p then 1 else 0 := fun {p} hp hp0 => qSeries_ext fun j => by
    have h1 : QSeries.coeff 1 j = if j = 0 then 1 else 0 :=
      (HahnSeries.coeff_one (R := ℤ) (Γ := ℤ) (a := j)).trans (by congr)
    rw [coeff_pieceSeries, finrank_piece_simpleModule]
    by_cases hs : s.pos = p
    · rw [if_pos hs, h1]
      simp [hs]
    · rw [if_neg hs, if_neg fun h' => hs h'.1]
      rfl
  obtain ⟨g0, -, g11, g12, g21, g22⟩ := gram_two (C := C) Q D ls i h
  have hmul : QSeries.single (symmetrizer C D i) 1 * QSeries.single (symmetrizer C D i) 1 =
      QSeries.single (2 * symmetrizer C D i) 1 := by
    refine (HahnSeries.single_mul_single).trans ?_
    rw [one_mul, ← two_mul]
    rfl
  rw [hpiece, hpiece]
  obtain hs | hs | hs : s.pos = 0 ∨ s.pos = 1 ∨ s.pos = 2 := by
    have := s.pos_le
    omega
  all_goals
    rw [s.eq_onePos, hs, StendhalTriple.pos_onePos (by norm_num)]
  · simp [g0]
  · rw [g11, g12, mul_one, mul_one, hmul]
    simp
  · rw [g21, g22, hmul]
    simp [mul_comm, mul_add]

end Simple

end FurtherTheory.WebsterClass
