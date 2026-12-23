/-
Chevalley generators of a simple Lie algebra with the Cartan datum of their matrix.
-/
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.RootSystem.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The Cartan datum of a simple Lie algebra

The matrix of Chevalley generators of a finite-dimensional Lie algebra over a field of
characteristic zero is symmetrizable, by the values of the trace form of the adjoint
representation on the `h i`.  For a simple Lie algebra over an algebraically closed field this
gives Chevalley generators indexed by `Fin r`, `0 < r`, whose matrix is that of an indecomposable
Cartan datum of finite type.

## Main results

* `LieAlgebra.Basis.exists_symmetrizer`: the symmetrizers.
* `LieAlgebra.IsSimple.exists_basis_cartanDatum`: the generators and the datum.
-/

open QuantumGroup

namespace LieAlgebra

namespace Basis

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)

omit [FiniteDimensional K L] in
/-- The diagonal entries of the matrix of Chevalley generators over a field of characteristic zero
are `2`. -/
theorem A_diag_eq_two_of_field (i : ι) : b.A i i = 2 := by
  have aux : ((b.A i i : K) - 2) • b.e i = 0 := by
    rw [sub_smul, Int.cast_smul_eq_zsmul, ← b.lie_h_e, (b.sl2 i).lie_h_e_nsmul, two_nsmul,
      two_smul, sub_self]
  have h2 := sub_eq_zero.1 ((smul_eq_zero.1 aux).resolve_right (b.sl2 i).e_ne_zero)
  exact_mod_cast h2

/-- **The matrix of Chevalley generators is symmetrizable.** -/
theorem exists_symmetrizer :
    ∃ d : ι → ℕ, (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * b.A j i = (d j : ℤ) * b.A i j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = b.finite_setOf_weightSpace_ne_bot.toFinset := ⟨_, rfl⟩
  let s : (ι → ℤ) → ι → ℤ := fun β j => ∑ l, β l * b.A l j
  let m : (ι → ℤ) → ℕ := fun β => Module.finrank K (b.weightSpace β)
  let G : ι → ι → ℤ := fun i j => ∑ β ∈ S, (m β : ℤ) * (s β i * s β j)
  have hG : ∀ i j, LieModule.traceForm K L L (b.h i) (b.h j) = (G i j : K) := fun i j => by
    rw [traceForm_h_h]
    simp [G, m, s, hS]
  have hdiag : ∀ i, b.A i i = 2 := b.A_diag_eq_two_of_field
  have hAG : ∀ i j, 2 * G i j = b.A i j * G i i := fun i j => by
    have h : ∀ l, LieModule.traceForm K L L (b.h i) (b.h l) =
        (b.A i l : K) * LieModule.traceForm K L L (b.f i) (b.e i) := fun l => by
      have h1 := b.apply_h_of_lieInvariant (B := LieModule.traceForm K L L)
        (LieModule.traceForm_lieInvariant K L L) i (b.h' l)
      rwa [b.baseSupp_apply_h'] at h1
    have h2 : (2 : K) * (G i j : K) = (b.A i j : K) * (G i i : K) := by
      rw [← hG, ← hG, h j, h i, hdiag i]
      push_cast
      ring
    exact_mod_cast h2
  have hsymm : ∀ i j, G i j = G j i := fun i j => Finset.sum_congr rfl fun β _ => by ring
  have hpos : ∀ i, 0 < G i i := by
    intro i
    have hne : b.weightSpace (Pi.single i 1) ≠ ⊥ := fun h =>
      (b.sl2 i).e_ne_zero ((Submodule.eq_bot_iff _).1 h _ (b.e_mem_weightSpace i))
    refine Finset.sum_pos' (fun β _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
      ⟨Pi.single i 1, by simpa [hS] using hne, mul_pos ?_ ?_⟩
    · exact_mod_cast Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.1 h)
    · have : s (Pi.single i 1) i = 2 := by simp [s, Pi.single_apply, hdiag]
      rw [this]
      norm_num
  refine ⟨fun i => ∏ l ∈ Finset.univ.erase i, (G l l).toNat,
    fun i => Finset.prod_pos fun l _ => Int.pos_iff_toNat_pos.1 (hpos l), fun i j => ?_⟩
  have hN : ∀ i, ((∏ l ∈ Finset.univ.erase i, (G l l).toNat : ℕ) : ℤ) * G i i =
      ∏ l, G l l := by
    intro i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_prod]
    exact congrArg (· * G i i)
      (Finset.prod_congr rfl fun l _ => Int.toNat_of_nonneg (hpos l).le)
  apply mul_right_cancel₀ (mul_ne_zero (hpos i).ne' (hpos j).ne')
  linear_combination (hN i) * b.A j i * G j j - (hN j) * b.A i j * G i i
    + (∏ l, G l l) * (hAG i j - hAG j i - 2 * hsymm i j)

end Basis

namespace IsSimple

variable (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsSimple K L]

/-- **A simple Lie algebra has Chevalley generators of the type of an indecomposable Cartan datum
of finite type.** -/
theorem exists_basis_cartanDatum :
    ∃ (r : ℕ) (𝔥 : LieSubalgebra K L) (b : LieAlgebra.Basis (Fin r) 𝔥)
      (C : CartanDatum (Fin r)),
      (∀ i j, b.A i j = C.cartan j i) ∧ C.IsFiniteType ∧ C.IsIndecomposable ∧ 0 < r := by
  classical
  obtain ⟨H, hH, b₀, B, hA⟩ := IsKilling.exists_cartanSubalgebra_base_basis K L
  obtain ⟨r, ⟨e⟩⟩ : ∃ r, Nonempty (Fin r ≃ b₀.support) :=
    ⟨_, ⟨(Fintype.equivFin b₀.support).symm⟩⟩
  let b : LieAlgebra.Basis (Fin r) H :=
    { A := B.A.submatrix e e
      h := B.h ∘ e
      e := B.e ∘ e
      f := B.f ∘ e
      cartan_eq_lieSpan := by rw [e.surjective.range_comp]; exact B.cartan_eq_lieSpan
      span_ef := by rw [e.surjective.range_comp, e.surjective.range_comp]; exact B.span_ef
      linInd := B.linInd.comp e e.injective
      nondegen := Matrix.nondegenerate_iff_det_ne_zero.2
        ((Matrix.det_submatrix_equiv_self e B.A).trans_ne B.nondegen.det_ne_zero)
      sl2 := fun i => B.sl2 (e i)
      lie_h_h := fun i j => B.lie_h_h (e i) (e j)
      lie_h_e := fun i j => B.lie_h_e (e i) (e j)
      lie_h_f := fun i j => B.lie_h_f (e i) (e j)
      lie_e_f_ne := fun i j hij => B.lie_e_f_ne _ _ (e.injective.ne hij) }
  obtain ⟨d, hd, hsymm⟩ := b.exists_symmetrizer
  let C : CartanDatum (Fin r) :=
    { cartan := Matrix.of fun i j => b.A j i
      d := d
      cartan_diag := fun i => b.A_diag_eq_two_of_field i
      cartan_nonpos := fun i j hij => by
        show B.A (e j) (e i) ≤ 0
        rw [hA]
        exact b₀.cartanMatrix_le_zero_of_ne _ _ (e.injective.ne hij.symm)
      d_pos := hd
      symm := hsymm }
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h := b.span_ef
      rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty,
        LieSubalgebra.span_empty] at h
      have : Nontrivial L := IsSimple.nontrivial K L
      obtain ⟨x, hx⟩ := exists_ne (0 : L)
      exact absurd ((LieSubalgebra.mem_bot x).1 (h ▸ LieSubalgebra.mem_top x)) hx
    · exact hr
  refine ⟨r, H, b, C, fun i j => rfl, b.isFiniteType C fun i j => rfl,
    ⟨⟨⟨0, hr⟩⟩, fun S hS hclosed => ?_⟩, hr⟩
  obtain ⟨s, hs⟩ := hS
  refine Finset.eq_univ_of_forall fun t => ?_
  have := b₀.induction_on_cartanMatrix (fun k => e.symm k ∈ S) (i := e s) (j := e t)
    (by simpa using hs) fun i j hi hij => ?_
  · simpa using this
  · by_contra hj
    refine hij ?_
    have h0 : B.A (e (e.symm j)) (e (e.symm i)) = 0 := hclosed _ hi _ hj
    rwa [e.apply_symm_apply, e.apply_symm_apply, hA] at h0

end IsSimple

end LieAlgebra
