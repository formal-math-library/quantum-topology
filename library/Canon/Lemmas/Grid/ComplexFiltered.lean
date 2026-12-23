/-
The grid complex satisfies the laws of a filtered chain complex.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The grid complex as a filtered chain complex

For a grid diagram `G` and a commutative ring `k`, the Maslov pieces `G.maslovPiece k d`, the
Alexander filtration `G.alexanderFiltration k s` and the differential `G.differential k S` of the
grid complex satisfy the laws of `Grid.IsFilteredComplex` as soon as the differential squares to
zero (`Grid.Diagram.isFilteredComplex_of_comp_eq_zero`): the grid complex is the direct sum of
its Maslov pieces, the variables lower the Maslov grading by two and the filtration level by a
basis vector, the filtration is increasing and exhaustive, and the differential lowers the
Maslov grading by one and respects the filtration.
-/

namespace Grid

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- A variable times a generator `U^m · x` is the generator with the exponent of that variable
raised by one. -/
theorem X_smul_single_monomial (i : Fin n) (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • Finsupp.single x (monomial m (1 : k)) =
      Finsupp.single x (monomial (m + Finsupp.single i 1) 1) := by
  rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.X, monomial_mul, mul_one, add_comm]

/-- Every variable lowers the Maslov grading by two. -/
theorem X_smul_mem_maslovPiece (i : Fin n) {d : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.maslovPiece k d) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • c ∈ G.maslovPiece k (d - 2) := by
  unfold maslovPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, rfl⟩ := hc
    rw [X_smul_single_monomial]
    refine Submodule.subset_span ⟨x, m + Finsupp.single i 1, ?_, rfl⟩
    have h1 : ∑ j, ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℤ) = 1 := by
      simp [Finsupp.single_apply]
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, h1]
    linarith
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a c _ hc => rw [smul_comm]; exact Submodule.smul_mem _ _ hc

/-- The constants of the polynomial ring preserve the Maslov grading. -/
theorem C_smul_mem_maslovPiece (a : k) {d : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.maslovPiece k d) :
    (MvPolynomial.C a : MvPolynomial (Fin n) k) • c ∈ G.maslovPiece k d := by
  rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
  exact Submodule.smul_mem _ _ hc

/-- The Alexander filtration is increasing. -/
theorem alexanderFiltration_mono {s t : G.Component → ℚ} (h : s ≤ t) :
    G.alexanderFiltration k s ≤ G.alexanderFiltration k t := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, m, hm, rfl⟩
  exact ⟨x, m, fun comp => (hm comp).trans (h comp), rfl⟩

/-- The variable of column `i` lowers the Alexander filtration level by the basis vector of the
component of the `O` of that column. -/
theorem X_smul_mem_alexanderFiltration (i : Fin n) {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.alexanderFiltration k s) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • c ∈
      G.alexanderFiltration k (s - Pi.single (G.comp i) 1) := by
  unfold alexanderFiltration at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [X_smul_single_monomial]
    refine Submodule.subset_span ⟨x, m + Finsupp.single i 1, fun comp => ?_, rfl⟩
    have h1 : ∑ j ∈ G.columns comp, ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℚ) =
        (Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) comp := by
      rw [Pi.single_apply]
      simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_ite_eq, G.mem_columns]
      exact if_congr eq_comm rfl rfl
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, h1, Pi.sub_apply]
    linarith [hm comp]
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a c _ hc => rw [smul_comm]; exact Submodule.smul_mem _ _ hc

/-- The Alexander filtration is exhaustive: its large levels are the whole grid complex. -/
theorem exists_alexanderFiltration_eq_top :
    ∃ s₀ : G.Component → ℚ, ∀ s, s₀ ≤ s → G.alexanderFiltration k s = ⊤ := by
  refine ⟨fun comp => ∑ x : Equiv.Perm (Fin n), |G.alexander x comp|, fun s hs => ?_⟩
  rw [eq_top_iff]
  intro c _
  induction c using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | single x p =>
    have h1 : Finsupp.single x p = p • Finsupp.single x (monomial 0 (1 : k)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
      simp
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, 0, fun comp => ?_, rfl⟩)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
    exact (le_abs_self _).trans ((Finset.single_le_sum
      (fun y _ => abs_nonneg (G.alexander y comp)) (Finset.mem_univ x)).trans (hs comp))

/-- The grid complex is the direct sum of its Maslov pieces. -/
theorem maslovPiece_isInternal :
    DirectSum.IsInternal fun d : ℤ => (G.maslovPiece k d).toAddSubgroup := by
  have h := (Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
    MvPolynomial.basisMonomials (Fin n) k).isInternal_span_image_fiber
      (fun p => G.maslov p.1 - 2 * ∑ i, (p.2 i : ℤ))
  refine GradedModule.isInternal_of_coe_eq (fun d => ?_) h
  have h2 : ((Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
      MvPolynomial.basisMonomials (Fin n) k) ''
        ((fun p : (_ : Equiv.Perm (Fin n)) × (Fin n →₀ ℕ) =>
          G.maslov p.1 - 2 * ∑ i, (p.2 i : ℤ)) ⁻¹' {d})) =
      {c | ∃ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
        G.maslov x - 2 * ∑ i, (m i : ℤ) = d ∧
          c = Finsupp.single x (MvPolynomial.monomial m 1)} := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Finsupp.coe_basis,
      coe_basisMonomials, Sigma.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, m, h1, h2⟩ => ⟨x, m, h1, h2.symm⟩, fun ⟨x, m, h1, h2⟩ => ⟨x, m, h1, h2.symm⟩⟩
  rw [h2]
  rfl

/-- Membership in a level of the Alexander filtration, by coefficients: an element of the grid
complex lies in the level `s` exactly when every monomial `U^m` occurring in its coefficient at
a state `x` has filtration level `A(x) - ∑ m_i g(i)` at most `s`. -/
theorem mem_alexanderFiltration_iff {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} :
    c ∈ G.alexanderFiltration k s ↔ ∀ x, ∀ m ∈ (c x).support, ∀ comp : G.Component,
      G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp := by
  classical
  constructor
  · intro hc
    unfold alexanderFiltration at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x, m, hm, rfl⟩ := hc
      intro y m' hm' comp
      rw [Finsupp.single_apply] at hm'
      split_ifs at hm' with hxy
      · have h1 := MvPolynomial.support_monomial_subset hm'
        rw [Finset.mem_singleton] at h1
        subst hxy
        rw [h1]
        exact hm comp
      · simp at hm'
    | zero =>
      intro y m' hm'
      simp at hm'
    | add a b _ _ ha hb =>
      intro y m' hm' comp
      rw [Finsupp.add_apply] at hm'
      rcases Finset.mem_union.1 (MvPolynomial.support_add hm') with h1 | h1
      · exact ha y m' h1 comp
      · exact hb y m' h1 comp
    | smul p c _ hc =>
      intro y m' hm' comp
      rw [Finsupp.smul_apply, smul_eq_mul] at hm'
      obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p (c y) hm')
      refine le_trans ?_ (hc y b hb comp)
      have h1 : ∑ i ∈ G.columns comp, (b i : ℚ) ≤ ∑ i ∈ G.columns comp, ((a + b) i : ℚ) :=
        Finset.sum_le_sum fun i _ => by
          rw [Finsupp.add_apply]
          exact_mod_cast Nat.le_add_left _ _
      linarith
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← MvPolynomial.support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply,
      map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have h1 : Finsupp.singleAddHom x (monomial m (coeff m (c x))) =
        (C (coeff m (c x)) : MvPolynomial (Fin n) k) • Finsupp.single x (monomial m (1 : k)) := by
      rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, smul_eq_mul, C_mul_monomial, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, h x m hm, rfl⟩)

/-- Every level of the Alexander filtration is the sum of its homogeneous parts for the Maslov
grading. -/
theorem alexanderFiltration_le_iSup_inf_maslovPiece (s : G.Component → ℚ) :
    (G.alexanderFiltration k s).toAddSubgroup ≤
      ⨆ d : ℤ, (G.alexanderFiltration k s).toAddSubgroup ⊓ (G.maslovPiece k d).toAddSubgroup := by
  classical
  intro c hc
  have hc' := (G.mem_alexanderFiltration_iff k).1 hc
  rw [← Finsupp.sum_single c]
  refine sum_mem fun x _ => ?_
  rw [← MvPolynomial.support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply, map_sum]
  refine sum_mem fun m hm => ?_
  refine AddSubgroup.mem_iSup_of_mem (G.maslov x - 2 * ∑ i, (m i : ℤ)) ⟨?_, ?_⟩
  · have h1 : Finsupp.singleAddHom x (monomial m (coeff m (c x))) =
        (C (coeff m (c x)) : MvPolynomial (Fin n) k) • Finsupp.single x (monomial m (1 : k)) := by
      rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, smul_eq_mul, C_mul_monomial, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hc' x m hm, rfl⟩)
  · have h1 : Finsupp.singleAddHom x (monomial m (coeff m (c x))) =
        coeff m (c x) • Finsupp.single x (monomial m (1 : k)) := by
      rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, rfl, rfl⟩)

/-- **The grid complex is a filtered chain complex**, given that its differential squares to
zero: the Maslov pieces, the Alexander filtration and the differential satisfy the laws of
`Grid.IsFilteredComplex`, the variable of column `i` having as degree the basis vector of the
component of the `O` of that column. -/
theorem isFilteredComplex_of_comp_eq_zero
    (h : G.differential k S ∘ₗ G.differential k S = 0) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun d => (G.maslovPiece k d).toAddSubgroup) (G.alexanderFiltration k)
      (G.differential k S) where
  weight_nonneg _ := Pi.single_nonneg.2 zero_le_one
  grade_isInternal := G.maslovPiece_isInternal k
  C_smul_mem_grade a _ _ hm := G.C_smul_mem_maslovPiece k a hm
  X_smul_mem_grade i _ _ hm := G.X_smul_mem_maslovPiece k i hm
  level_mono _ _ hst := G.alexanderFiltration_mono k hst
  X_smul_mem_level i _ _ hm := G.X_smul_mem_alexanderFiltration k i hm
  exists_level_eq_top := G.exists_alexanderFiltration_eq_top k
  level_le_iSup_inf_grade := G.alexanderFiltration_le_iSup_inf_maslovPiece k
  d_mem_level _ _ hm := G.differential_mem_alexanderFiltration k S hm
  d_mem_grade _ _ hm := G.differential_mem_maslovPiece k S hm
  d_comp_d := h

/-- The variables act injectively on the grid complex. -/
theorem eq_zero_of_X_smul_eq_zero (i : Fin n) {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hc : (MvPolynomial.X i : MvPolynomial (Fin n) k) • c = 0) : c = 0 := by
  ext x m
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) k) * c x = 0 := by
    rw [← smul_eq_mul, ← Finsupp.smul_apply, hc, Finsupp.zero_apply]
  rw [← MvPolynomial.coeff_X_mul m i (c x), h1]
  rfl

/-- The variable of column `i` is strict for the Alexander filtration: an element whose product
with this variable lies in the level `s` lies in the level `s + g(i)`. -/
theorem mem_alexanderFiltration_of_X_smul_mem (i : Fin n) {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hc : (MvPolynomial.X i : MvPolynomial (Fin n) k) • c ∈ G.alexanderFiltration k s) :
    c ∈ G.alexanderFiltration k (s + Pi.single (G.comp i) 1) := by
  classical
  rw [mem_alexanderFiltration_iff] at hc ⊢
  intro x m hm comp
  have h0 : Finsupp.single i 1 + m ∈
      (((MvPolynomial.X i : MvPolynomial (Fin n) k) • c) x).support := by
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hm
  have h2 := hc x _ h0 comp
  have h1 : ∑ j ∈ G.columns comp, ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℚ) =
      (Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) comp := by
    rw [Pi.single_apply]
    simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_ite_eq, G.mem_columns]
    exact if_congr eq_comm rfl rfl
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, h1] at h2
  rw [Pi.add_apply]
  linarith

end Diagram

end Grid
