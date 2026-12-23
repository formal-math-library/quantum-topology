/-
A `LieAlgebra.Basis` of a Lie algebra of matrices from generators given as matrices.
-/
import Canon.Lemmas.LieAlgebra.Classification.TraceForm
import Mathlib.Algebra.Lie.Basis.Basic

/-!
# Bases of Lie algebras of matrices from generators

To identify a simple Lie algebra with an explicit Lie algebra `M` of matrices through
`LieAlgebra.Basis.equivOfReindex`, one needs a basis of `M` in the sense of `LieAlgebra.Basis`:
generators `h i`, `e i`, `f i` with the Chevalley relations for an integer matrix `A`. This file
builds such a basis from facts that are checked on matrices.

## Main results

* `LieAlgebra.nondegenerate_of_invariant_form`: the matrix `A` of the relations
  `⁅h j, e i⁆ = A i j • e i`, `⁅h j, f i⁆ = -A i j • f i` is non-degenerate when the `h j` are
  linearly independent, the `e i`, `f i` generate and there is a non-degenerate invariant
  bilinear form.
* `LieSubalgebra.exists_basis_of_generators`: the basis, for a Lie algebra of matrices with
  non-degenerate form `(X, Y) ↦ tr (X * Y)`.
-/

open Set

namespace LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- Let `h`, `e`, `f` be families in a Lie algebra with a non-degenerate invariant bilinear form
such that the `h j` are linearly independent, the `e i` and `f i` generate, and
`⁅h j, e i⁆ = A i j • e i`, `⁅h j, f i⁆ = -A i j • f i` for an integer matrix `A` without zero on
the diagonal. Then `A` is non-degenerate: an integer vector in its kernel gives a combination of
the `h j` that is central, hence orthogonal to all brackets and to the generators. -/
theorem nondegenerate_of_invariant_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (h e f : ι → L)
    (hspan : LieSubalgebra.lieSpan K L (range e ∪ range f) = ⊤)
    (hlin : LinearIndependent K h) (hdiag : ∀ i, A i i ≠ 0)
    (hhe : ∀ i j, ⁅h j, e i⁆ = A i j • e i) (hhf : ∀ i j, ⁅h j, f i⁆ = -A i j • f i)
    {Φ : LinearMap.BilinForm K L} (hΦ : Φ.Nondegenerate) (hinv : Φ.lieInvariant L) :
    A.Nondegenerate := by
  rw [Matrix.nondegenerate_iff_det_ne_zero]
  intro hdet
  obtain ⟨c, hc0, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set z : L := ∑ j, c j • h j with hz
  have hsum : ∀ i, ∑ j, (c j * A i j) = 0 := fun i => by
    have := congrFun hAc i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hze : ∀ i, ⁅z, e i⁆ = 0 := fun i => by
    simp only [hz, sum_lie, smul_lie, hhe, smul_smul]
    rw [← Finset.sum_smul, hsum, zero_smul]
  have hzf : ∀ i, ⁅z, f i⁆ = 0 := fun i => by
    simp only [hz, sum_lie, smul_lie, hhf, smul_smul]
    have h0 : ∑ j, c j * -A i j = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, hsum, neg_zero]
    rw [← Finset.sum_smul, h0, zero_smul]
  -- `z` is central
  have hzc : ∀ x : L, ⁅z, x⁆ = 0 := fun x => by
    have hx : x ∈ LieSubalgebra.lieSpan K L (range e ∪ range f) := by
      rw [hspan]; exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hze i
      · exact hzf i
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul t u _ hu => rw [lie_smul, hu, smul_zero]
    | lie u v _ _ hu hv => rw [leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero]
  -- hence orthogonal to all brackets, in particular to the generators
  have hbr : ∀ u v : L, Φ z ⁅u, v⁆ = 0 := fun u v => by
    have := hinv u z v
    rw [← lie_skew, hzc, neg_zero, map_zero, LinearMap.zero_apply] at this
    rw [← neg_eq_zero, ← this]
  have hscal : ∀ (a : ℤ) (x : L), a ≠ 0 → Φ z (a • x) = 0 → Φ z x = 0 := fun a x ha hx => by
    rw [← Int.cast_smul_eq_zsmul K, map_smul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast ha)
  have hzΦ : ∀ x : L, Φ z x = 0 := fun x => by
    have hx : x ∈ LieSubalgebra.lieSpan K L (range e ∪ range f) := by
      rw [hspan]; exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hscal _ _ (hdiag i) (hhe i i ▸ hbr _ _)
      · refine hscal _ _ (neg_ne_zero.mpr (hdiag i)) ?_
        have := hbr (h i) (f i)
        rwa [hhf i i] at this
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul t u _ hu => rw [map_smul, hu, smul_zero]
    | lie u v _ _ _ _ => exact hbr u v
  have hz0 : z = 0 := hΦ.1 z hzΦ
  refine hc0 (funext fun j => ?_)
  have := Fintype.linearIndependent_iff.mp hlin (fun j => (c j : K))
    (by simpa [hz, Int.cast_smul_eq_zsmul] using hz0) j
  exact_mod_cast this

end LieAlgebra

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Generation of a Lie subalgebra by two families of its elements can be checked in the ambient
Lie algebra. -/
lemma lieSpan_range_union_range_eq_top {ι : Type*} (L' : LieSubalgebra R L) (e f : ι → L')
    (h : lieSpan R L (range (fun i => (e i : L)) ∪ range fun i => (f i : L)) = L') :
    lieSpan R L' (range e ∪ range f) = ⊤ := by
  have h1 : range e ∪ range f = range (Sum.elim e f) := (Set.Sum.elim_range e f).symm
  have h2 : range (fun i => (e i : L)) ∪ range (fun i => (f i : L)) =
      range ((↑) ∘ Sum.elim e f) := by
    rw [← Set.Sum.elim_range]
    congr 1
    ext x
    cases x <;> rfl
  rw [h1, ← comap_lieSpan_range_eq, ← h2, h]
  ext x
  simp

section Matrix

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A basis of a Lie algebra of matrices from generators.** Let `M` be a Lie algebra of
matrices on which the trace form is non-degenerate, and let `h i`, `e i`, `f i` be matrices
such that the `e i` and `f i` generate `M`, the `h i` are linearly independent and commute,
`⁅e i, f i⁆ = h i`, `⁅e i, f j⁆ = 0` for `i ≠ j`, and `⁅h j, e i⁆ = A i j • e i`,
`⁅h j, f i⁆ = -A i j • f i` for an integer matrix `A` with diagonal entries `2`. Then `M` has a
basis in the sense of `LieAlgebra.Basis` with matrix `A` made of the matrices `h i`, `e i`,
`f i`. -/
theorem exists_basis_of_generators_coe (M : LieSubalgebra K (Matrix n n K)) (A : Matrix ι ι ℤ)
    (h e f : ι → Matrix n n K)
    (hspan : lieSpan K (Matrix n n K) (range e ∪ range f) = M)
    (hΦ : M.matrixTraceForm.Nondegenerate) (hlin : LinearIndependent K h)
    (hdiag : ∀ i, A i i = 2) (hef : ∀ i, ⁅e i, f i⁆ = h i) (hhh : ∀ i j, ⁅h i, h j⁆ = 0)
    (hhe : ∀ i j, ⁅h j, e i⁆ = A i j • e i) (hhf : ∀ i j, ⁅h j, f i⁆ = -A i j • f i)
    (hef0 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) :
    ∃ (H : LieSubalgebra K M) (b : LieAlgebra.Basis ι H), b.A = A ∧
      ∀ i, (b.h i : Matrix n n K) = h i ∧ (b.e i : Matrix n n K) = e i ∧
        (b.f i : Matrix n n K) = f i := by
  have heM : ∀ i, e i ∈ M := fun i => hspan ▸ subset_lieSpan (Or.inl (mem_range_self i))
  have hfM : ∀ i, f i ∈ M := fun i => hspan ▸ subset_lieSpan (Or.inr (mem_range_self i))
  have hhM : ∀ i, h i ∈ M := fun i => hef i ▸ M.lie_mem (heM i) (hfM i)
  let e' : ι → M := fun i => ⟨e i, heM i⟩
  let f' : ι → M := fun i => ⟨f i, hfM i⟩
  let h' : ι → M := fun i => ⟨h i, hhM i⟩
  have hspan' : lieSpan K M (range e' ∪ range f') = ⊤ :=
    lieSpan_range_union_range_eq_top M e' f' hspan
  have hlin' : LinearIndependent K h' := LinearIndependent.of_comp M.subtype hlin
  have hhe' : ∀ i j, ⁅h' j, e' i⁆ = A i j • e' i := fun i j => Subtype.ext (by simpa using hhe i j)
  have hhf' : ∀ i j, ⁅h' j, f' i⁆ = -A i j • f' i := fun i j =>
    Subtype.ext (by simpa using hhf i j)
  refine ⟨lieSpan K M (range h'),
    { A := A
      h := h'
      e := e'
      f := f'
      cartan_eq_lieSpan := rfl
      span_ef := hspan'
      linInd := hlin'
      nondegen := LieAlgebra.nondegenerate_of_invariant_form A h' e' f' hspan' hlin'
        (fun i => by rw [hdiag]; norm_num) hhe' hhf' hΦ M.matrixTraceForm_lieInvariant
      sl2 := fun i =>
        { h_ne_zero := hlin'.ne_zero i
          lie_e_f := Subtype.ext (hef i)
          lie_h_e_nsmul := by
            rw [hhe' i i, hdiag, two_zsmul, two_nsmul]
          lie_h_f_nsmul := by
            rw [hhf' i i, hdiag, neg_smul, two_zsmul, two_nsmul] }
      lie_h_h := fun i j => Subtype.ext (hhh i j)
      lie_h_e := hhe'
      lie_h_f := hhf'
      lie_e_f_ne := fun i j hij => Subtype.ext (hef0 i j hij) }, rfl, fun i => ⟨rfl, rfl, rfl⟩⟩

/-- A basis of a Lie algebra of matrices from generators, the generators forgotten. -/
theorem exists_basis_of_generators (M : LieSubalgebra K (Matrix n n K)) (A : Matrix ι ι ℤ)
    (h e f : ι → Matrix n n K)
    (hspan : lieSpan K (Matrix n n K) (range e ∪ range f) = M)
    (hΦ : M.matrixTraceForm.Nondegenerate) (hlin : LinearIndependent K h)
    (hdiag : ∀ i, A i i = 2) (hef : ∀ i, ⁅e i, f i⁆ = h i) (hhh : ∀ i j, ⁅h i, h j⁆ = 0)
    (hhe : ∀ i j, ⁅h j, e i⁆ = A i j • e i) (hhf : ∀ i j, ⁅h j, f i⁆ = -A i j • f i)
    (hef0 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) :
    ∃ (H : LieSubalgebra K M) (b : LieAlgebra.Basis ι H), b.A = A :=
  let ⟨H, b, hA, _⟩ := exists_basis_of_generators_coe M A h e f hspan hΦ hlin hdiag hef hhh hhe hhf
    hef0
  ⟨H, b, hA⟩

end Matrix

end LieSubalgebra
