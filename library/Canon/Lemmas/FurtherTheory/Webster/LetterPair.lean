import Canon.Lemmas.FurtherTheory.Webster.KernelBetween
import Canon.Lemmas.FurtherTheory.Webster.LetterBox
import Canon.Lemmas.FurtherTheory.Webster.PairProjection
import Canon.Lemmas.KLR.GrothendieckRing

/-!
# The module of a cap for a word of one letter
-/

universe u v

open QuantumGroup KLR KLR.CupCap LaurentPolynomial
open scoped LaurentPolynomial

namespace FurtherTheory.Webster

/-- The degrees of a graded module with a homogeneous basis are the exponents of its graded
dimension. -/
theorem deg_ne_bot_iff_of_basis {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (M : GradedModuleCatB 𝒜) {ι : Type} [Fintype ι]
    (b : Module.Basis ι k (RestrictScalars k A M)) {δ : ι → ℤ} (hb : ∀ j, b j ∈ M.deg (δ j))
    (n : ℤ) : M.deg n ≠ ⊥ ↔ (∑ j, T (δ j) : ℤ[T;T⁻¹]).coeff n ≠ 0 := by
  rw [KLRAlgebra.coeff_sum_T, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Fintype.card_pos_iff, nonempty_subtype]
  constructor
  · intro h
    by_contra! hn
    refine h ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
    rw [← GradedModule.component_of_mem M.isInternal hx]
    refine (congrArg (GradedModule.component M.isInternal n) (b.sum_repr x).symm).trans
      ((map_sum (GradedModule.component M.isInternal n) _ _).trans
        (Finset.sum_eq_zero fun j _ => ?_))
    refine GradedModule.component_of_mem_ne M.isInternal (n := 0 + δ j) ?_ (by simpa using hn j)
    exact M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 _) (hb j)
  · rintro ⟨j, rfl⟩ h
    exact b.ne_zero j ((AddSubgroup.eq_bot_iff_forall _).1 h _ (hb j))

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) {i : I} {lam mu : I → ℕ}

/-- The box fixes the crossing of all strands. -/
theorem boxIdem_mul_letterLong :
    boxIdem C Q [i] lam mu * letterLong C Q i lam mu = letterLong C Q i lam mu := by
  rw [boxIdem_letter, letterLong_mul_letterStair_mul_letterLong]

variable [Fact (IsParameterPolynomials C Q)]

/-- The triple with all strands between the red ones acts on `L_λ` as the identity. -/
theorem pairProj_idem_middleTriple_mul (x : Block C Q [i] lam mu) :
    pairProj C Q D [i] lam mu (TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) * x) =
      pairProj C Q D [i] lam mu x := by
  have h : ∀ s, s ≠ middleTriple C i lam mu →
      pairProj C Q D [i] lam mu (TensorProductAlgebra.idem Q _ s * x) = 0 := fun s hs => by
    rcases lt_or_ge (s.kappa 1 : ℕ) (Multiset.card (content C [i] lam)) with h1 | h1
    · exact pairProj_idem_mul C Q D [i] lam mu h1 x
    · by_cases h0 : (s.kappa 0 : ℕ) = 0
      · exact absurd (eq_middleTriple C i lam mu h0 (by have := (s.kappa 1).isLt; omega)) hs
      · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ (isViolated_of_kappa_zero_ne h0),
          zero_mul, map_zero]
  have hx : x = ∑ s, TensorProductAlgebra.idem Q ![lam, mu] s * x :=
    ((one_mul x).symm.trans (congrArg (· * x) (TensorProductAlgebra.sum_idem Q _).symm)).trans
      (Finset.sum_mul _ _ _)
  conv_rhs => rw [hx, map_sum]
  exact (Finset.sum_eq_single _ (fun s _ hs => h s hs) fun h => absurd (Finset.mem_univ _) h).symm

/-- **What is killed in `L_λ`** is zero between two copies of the crossing of all strands. -/
theorem pairProj_letter_eq_zero_iff (h : lam i ≤ mu i) (z : Block C Q [i] lam mu) :
    pairProj C Q D [i] lam mu z = 0 ↔ z ∈ kernelBetween (letterLong C Q i lam mu) := by
  constructor
  · intro hz
    refine (Submodule.span_le.2 ?_ : _ ≤ kernelBetween (letterLong C Q i lam mu))
      ((pairProj_eq_zero_iff C Q D [i] lam mu z).1 hz)
    rintro z (rfl | ⟨s, hs, n, y, -, rfl⟩) p
    · show letterLong C Q i lam mu * p * (1 - boxIdem C Q [i] lam mu) * letterLong C Q i lam mu = 0
      rw [mul_assoc, sub_mul, one_mul, boxIdem_mul_letterLong, sub_self, mul_zero]
    · show letterLong C Q i lam mu * p * (TensorProductAlgebra.idem Q _ s * y *
        boxIdem C Q [i] lam mu) * letterLong C Q i lam mu = 0
      have h1 := idem_mul_mul_idem_mul_mul_idem_eq_zero Q (eq_of_mem_content C i lam)
        (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu)
        (card_content_letter C i lam).ge ((card_content_letter C i lam).trans_le h) hs p y
      rw [← mul_assoc, mul_assoc _ (boxIdem C Q [i] lam mu), boxIdem_mul_letterLong, mul_assoc _ p,
        letterLong_mul_mul_letterLong]
      have h2 : TensorProductAlgebra.idem Q ![lam, mu] (middleTriple C i lam mu) *
          (p * (TensorProductAlgebra.idem Q ![lam, mu] s * y)) *
            TensorProductAlgebra.idem Q ![lam, mu] (middleTriple C i lam mu) = 0 := by
        simpa only [mul_assoc] using h1
      rw [h2, mul_zero, zero_mul]
  · intro hz
    obtain ⟨ι, _, _, u, v, e, -, hs, -⟩ := exists_letterLong_dual_bases C Q D i lam mu
    rw [← pairProj_mul_boxIdem, ← pairProj_idem_middleTriple_mul, boxIdem_letter, ← mul_assoc,
      ← mul_assoc, sum_mul_mul_eq_zero hs hz, zero_mul, map_zero]

omit [Fact (IsParameterPolynomials C Q)] in
/-- A module that is not zero has a vector that the box does not kill, if the triples with a black
strand on the right of both red strands act by zero. -/
theorem exists_boxIdem_smul_ne_zero {N : Type*} [AddCommGroup N] [Module (Block C Q [i] lam mu) N]
    [Nontrivial N] (hN : ∀ s : StendhalTriple ![lam, mu] (content C [i] lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C [i] lam) →
        ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0) :
    ∃ x : N, boxIdem C Q [i] lam mu • x ≠ 0 := by
  by_contra! hx
  obtain ⟨ι, _, _, u, v, e, -, hs, -⟩ := exists_letterLong_dual_bases C Q 0 i lam mu
  obtain ⟨x, hx0⟩ := exists_ne (0 : N)
  refine hx0 ?_
  rw [← one_smul (Block C Q [i] lam mu) x, ← TensorProductAlgebra.sum_idem Q]
  refine (Finset.sum_smul ..).trans (Finset.sum_eq_zero fun s _ => ?_)
  rcases lt_or_ge (s.kappa 1 : ℕ) (Multiset.card (content C [i] lam)) with h1 | h1
  · exact hN s h1 x
  · by_cases h0 : (s.kappa 0 : ℕ) = 0
    · rw [eq_middleTriple C i lam mu h0 (by have := (s.kappa 1).isLt; omega), ← hs]
      exact (Finset.sum_smul ..).trans (Finset.sum_eq_zero fun j _ =>
        mul_mul_smul_eq_zero (boxIdem_mul_letterLong C Q) hx _ _ x)
    · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ (isViolated_of_kappa_zero_ne h0),
        zero_smul]

variable (h : lam i ≤ mu i)
include h

/-- The left ideal of what is killed in `L_λ`. -/
theorem span_killed_letter : Submodule.span (Block C Q [i] lam mu)
    (killed C Q D [i] lam mu : Set (Block C Q [i] lam mu)) =
      kernelBetween (letterLong C Q i lam mu) :=
  Submodule.ext fun z => (pairProj_eq_zero_iff C Q D [i] lam mu z).symm.trans
    (pairProj_letter_eq_zero_iff C Q D h z)

/-- **The box has one simple quotient** (Webster, Lemma 7.3): what is killed in `L_λ` is the only
maximal left ideal that contains the complement of the box. -/
theorem isCoatom_iff_eq_span_killed
    {M : Submodule (Block C Q [i] lam mu) (Block C Q [i] lam mu)}
    (hM : (1 - boxIdem C Q [i] lam mu : Block C Q [i] lam mu) ∈ M) :
    IsCoatom M ↔ M = Submodule.span (Block C Q [i] lam mu)
      (killed C Q D [i] lam mu : Set (Block C Q [i] lam mu)) := by
  rw [boxIdem_letter] at hM
  rw [span_killed_letter C Q D h]
  exact isCoatom_iff_eq_kernelBetween (exists_letterLong_mul_eq_smul C Q i lam mu)
    (letterLong_mul_letterStair_mul_letterLong C Q i lam mu) (letterLong_ne_zero C Q i lam mu h) hM

/-- **`L_λ` is the only invariant simple module** (Webster, Lemma 7.3): a simple module of the block
is isomorphic to `L_λ` exactly when the triples with a black strand on the right of both red strands
act on it by zero. -/
theorem nonempty_equiv_pairModule_iff {N : Type*} [AddCommGroup N]
    [Module (Block C Q [i] lam mu) N] [IsSimpleModule (Block C Q [i] lam mu) N] :
    Nonempty (N ≃ₗ[Block C Q [i] lam mu] pairModule C Q D [i] lam mu) ↔
      ∀ s : StendhalTriple ![lam, mu] (content C [i] lam),
        (s.kappa 1 : ℕ) < Multiset.card (content C [i] lam) →
          ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0 := by
  constructor
  · rintro ⟨f⟩ s hs x
    obtain ⟨y, hy⟩ := pairProj_surjective C Q D [i] lam mu (f x)
    refine f.injective ((map_smul f _ x).trans (Eq.trans ?_ (map_zero f).symm))
    rw [← hy]
    exact (pairProj_mul C Q D [i] lam mu _ y).symm.trans (pairProj_idem_mul C Q D [i] lam mu hs y)
  · intro hN
    have := IsSimpleModule.nontrivial (Block C Q [i] lam mu) N
    obtain ⟨x, hx⟩ := exists_boxIdem_smul_ne_zero C Q hN
    refine nonempty_equiv_quotient ?_
      (fun M hM => (isCoatom_iff_eq_span_killed C Q D h hM).1) hx
    rw [boxIdem_letter, ← mul_assoc, letterLong_mul_letterStair_mul_letterLong]

/-- **The module `L_λ` is isomorphic to its reflected dual.** The isomorphism is read as a pairing
under which complementary degrees are dual to each other and the adjoint of a diagram is its
reflection. -/
theorem exists_pairModule_dual :
    ∃ δ : pairModule C Q D [i] lam mu →+ (RestrictScalars k (Block C Q [i] lam mu)
        (pairModule C Q D [i] lam mu) →ₗ[k] k),
      (∀ (b : Block C Q [i] lam mu) y (x : pairModule C Q D [i] lam mu), δ (b • y) x =
        δ y (TensorProductAlgebra.flip Q ![lam, mu] b • x : pairModule C Q D [i] lam mu)) ∧
        Function.Bijective δ ∧ ∀ m n, m + n ≠ 0 → ∀ y ∈ (pairModule C Q D [i] lam mu).deg m,
          ∀ x ∈ (pairModule C Q D [i] lam mu).deg n, δ y x = 0 := by
  have hL := letterLong_ne_zero C Q i lam mu h
  obtain ⟨B, hB, hB1, hB2, hB3⟩ := exists_form_of_line (exists_letterLong_mul_eq_smul C Q i lam mu)
    (TensorProductAlgebra.flip Q ![lam, mu]) (TensorProductAlgebra.flip_mul Q _)
    (TensorProductAlgebra.flip_flip Q _) (flip_letterLong C Q i lam mu) hL
  let L := pairModule C Q D [i] lam mu
  let _ : Module k L.carrier := Module.compHom L.carrier (algebraMap k (Block C Q [i] lam mu))
  let π : Block C Q [i] lam mu →ₗ[k] L.carrier := pairProj C Q D [i] lam mu
  have hfin : Module.Finite k L.carrier := finite_pairModule C Q D [i] lam mu
  have hker : ∀ x, π x = 0 ↔ x ∈ kernelBetween (letterLong C Q i lam mu) :=
    pairProj_letter_eq_zero_iff C Q D h
  obtain ⟨δ, hδ, hπ⟩ := exists_bijective_of_form π (pairProj_surjective C Q D [i] lam mu) B
    (fun x => (hB3 x).trans (hker x).symm) (fun y hy => (hB2 y).2 ((hker y).1 hy))
  refine ⟨δ.toAddMonoidHom, fun b y x => ?_, hδ, fun m n hmn y hy x hx => ?_⟩
  · obtain ⟨y', rfl⟩ := pairProj_surjective C Q D [i] lam mu y
    obtain ⟨x', rfl⟩ := pairProj_surjective C Q D [i] lam mu x
    refine (congrArg (fun z : L.carrier => δ z (π x'))
      (pairProj_mul C Q D [i] lam mu b y').symm).trans
        (((hπ _ _).trans (hB1 b y' x')).trans ((hπ _ _).symm.trans ?_))
    exact congrArg (δ (π y')) (pairProj_mul C Q D [i] lam mu _ x')
  · obtain ⟨y', hy', rfl⟩ := (mem_deg_pairModule_iff C Q D [i] lam mu).1 hy
    obtain ⟨x', hx', rfl⟩ := (mem_deg_pairModule_iff C Q D [i] lam mu).1 hx
    exact (hπ y' x').trans (form_eq_zero_of_mem (𝒜 := TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q ![lam, mu] (content C [i] lam)) (fun n x hx =>
        TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (fun i j => by
          simp only [form, CartanDatum.pairing, C.symm i j]) hx) hB hL
      (letterLong_mem_grading C Q D i lam mu) (by omega) hy' hx')

/-- **The divided power sees one line of `L_λ`**, in the degree opposite to that of the generator.
With the generator of the projective right module `P` of the divided power in the degree of that of
`L_λ`, this says that `P ⊗ L_λ` is the ground field in degree `0`. -/
theorem exists_line_pairModule :
    ∃ v ∈ (pairModule C Q D [i] lam mu).deg (D * boxShift C [i] lam), v ≠ 0 ∧
      (TensorProductAlgebra.flip Q ![lam, mu] (boxIdem C Q [i] lam mu) •
        (v : pairModule C Q D [i] lam mu) = v) ∧
      ∀ x : pairModule C Q D [i] lam mu, ∃ r : k,
        TensorProductAlgebra.flip Q ![lam, mu] (boxIdem C Q [i] lam mu) • x =
          algebraMap k (Block C Q [i] lam mu) r • v := by
  have hL := letterLong_mul_letterStair_mul_letterLong C Q i lam mu
  have hf : TensorProductAlgebra.flip Q ![lam, mu] (boxIdem C Q [i] lam mu) =
      letterStair C Q i lam mu * letterLong C Q i lam mu := by
    rw [boxIdem_letter, TensorProductAlgebra.flip_mul, flip_letterLong, flip_letterStair]
  have hS : ∀ r : k, pairProj C Q D [i] lam mu (r • (letterStair C Q i lam mu *
      letterLong C Q i lam mu * letterStair C Q i lam mu)) =
        r • pairProj C Q D [i] lam mu (letterStair C Q i lam mu) := fun r => by
    rw [map_smul, mul_assoc, ← boxIdem_letter, pairProj_mul_boxIdem]
  rw [hf]
  refine ⟨pairProj C Q D [i] lam mu (letterStair C Q i lam mu),
    (mem_deg_pairModule_iff C Q D [i] lam mu).2 ⟨_, ?_, rfl⟩, fun h0 => ?_, ?_, fun x => ?_⟩
  · rw [← two_mul]
    exact letterStair_mem_grading C Q D i lam mu
  · have h1 := (pairProj_letter_eq_zero_iff C Q D h _).1 h0 1
    rw [mul_one, hL] at h1
    exact letterLong_ne_zero C Q i lam mu h h1
  · refine (pairProj_mul C Q D [i] lam mu _ _).symm.trans ?_
    simpa using hS 1
  · obtain ⟨y, rfl⟩ := pairProj_surjective C Q D [i] lam mu x
    obtain ⟨r, hr⟩ := exists_letterLong_mul_eq_smul C Q i lam mu y
    refine ⟨r, (pairProj_mul C Q D [i] lam mu _ y).symm.trans (Eq.trans ?_ (hS r))⟩
    rw [← pairProj_mul_boxIdem, boxIdem_letter]
    refine congrArg _ ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hr]
    simp only [mul_assoc]

omit h [Fact (IsParameterPolynomials C Q)] in
/-- The quantum factorial in balanced form, with degrees in units of `1 / D`. -/
theorem T_mul_prod_sum_pow (i : I) (a : ℕ) : T (-(D * (C.d i * a.choose 2) : ℕ)) *
    ∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1), (T (form C D i i) : ℤ[T;T⁻¹]) ^ s =
      ∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1), T (D * C.d i * (2 * s - j)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih, Nat.choose_succ_succ' a 1,
      Nat.choose_one_right]
    have h2 : ∑ s ∈ Finset.range (a + 1), (T (D * C.d i * (2 * s - a)) : ℤ[T;T⁻¹]) =
        T (-(D * (C.d i * a) : ℕ)) * ∑ s ∈ Finset.range (a + 1), T (form C D i i) ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [T_pow, ← T_add, (fact_form_self C D).out i, symmetrizer]
      congr 1
      push_cast
      ring
    rw [h2, mul_add, mul_add, Nat.cast_add, neg_add, T_add]
    ring

/-- **The module `L_λ` of one letter** has a homogeneous basis. Its graded dimension is the quantum
factorial of the number of black strands. -/
theorem exists_basis_pairModule :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι k (RestrictScalars k (Block C Q [i] lam mu)
        (pairModule C Q D [i] lam mu))) (δ : ι → ℤ),
      (∀ j, b j ∈ (pairModule C Q D [i] lam mu).deg (δ j)) ∧
        ∑ j, T (δ j) = ∏ j ∈ Finset.range (lam i), ∑ s ∈ Finset.range (j + 1),
          (T (D * C.d i * (2 * s - j)) : ℤ[T;T⁻¹]) := by
  obtain ⟨ι, _, _, u, v, e, huv, hE, hu, he⟩ := exists_letterLong_dual_bases C Q D i lam mu
  let L := pairModule C Q D [i] lam mu
  let _ : Module k L.carrier := Module.compHom L.carrier (algebraMap k (Block C Q [i] lam mu))
  let π : Block C Q [i] lam mu →ₗ[k] L.carrier := pairProj C Q D [i] lam mu
  obtain ⟨hli, hspan⟩ := linearIndependent_and_span_eq_top (π := π)
    (exists_letterLong_mul_eq_smul C Q i lam mu) (letterLong_ne_zero C Q i lam mu h)
    (pairProj_surjective C Q D [i] lam mu) (pairProj_letter_eq_zero_iff C Q D h) huv hE
    (pairProj_idem_middleTriple_mul C Q D) fun x => by
      rw [← boxIdem_letter]
      exact pairProj_mul_boxIdem C Q D [i] lam mu x
  have hb : boxShift C [i] lam = C.d i * (lam i).choose 2 := Nat.add_zero _
  refine ⟨ι, inferInstance, Module.Basis.mk hli hspan.ge,
    fun j => -(D * boxShift C [i] lam : ℕ) + e j * form C D i i, fun j => ?_, ?_⟩
  · refine (mem_deg_pairModule_iff C Q D [i] lam mu).2
      ⟨u j, ?_, (Module.Basis.mk_apply hli hspan.ge j).symm⟩
    convert hu j using 2
    push_cast
    ring
  · have h1 := he ℤ[T;T⁻¹] (T (form C D i i))
    rw [← T_mul_prod_sum_pow, ← h1, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [T_add, T_pow]

/-- The module `L_λ` of `n` black strands of one letter has dimension `n!`. -/
theorem finrank_pairModule :
    Module.finrank k (RestrictScalars k (Block C Q [i] lam mu) (pairModule C Q D [i] lam mu)) =
      (lam i).factorial := by
  obtain ⟨ι, _, b, δ, -, hδ⟩ := exists_basis_pairModule C Q D h
  have h1 := congrArg (eval₂ (RingHom.id ℤ) 1) hδ
  simp only [map_sum, map_prod, eval₂_T, one_zpow, Units.val_one, Finset.sum_const,
    Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h1
  rw [Module.finrank_eq_card_basis b, ← Finset.prod_range_add_one_eq_factorial]
  exact_mod_cast h1

end FurtherTheory.Webster
