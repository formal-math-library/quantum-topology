/-
The characteristic polynomial of an endomorphism that preserves a lattice.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Endomorphisms preserving a lattice

Let `A` be an integrally closed domain with fraction field `k`, let `V` be a finite-dimensional
vector space over `k` and let `M` be a finitely generated `A`-submodule of `V` that spans `V`
over `k` (a lattice; it need not be free).  If an endomorphism `f` of `V` maps `M` into itself,
then the characteristic polynomial of `f` has coefficients in `A`.  Hence the trace of `f` lies
in `A`.

## Main results

* `LinearMap.exists_monic_map_eq_charpoly_of_lattice`: the characteristic polynomial comes from
  a monic polynomial over `A`.
* `LinearMap.trace_mem_range_of_lattice`.
-/

open Polynomial

namespace LinearMap

variable {A k V : Type*} [CommRing A] [Field k] [Algebra A k]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower A k V]

/-- Powers of the restriction of `f` to an invariant `A`-submodule are restrictions of the
powers of `f`. -/
theorem pow_restrict_coe_of_lattice (M : Submodule A V) (f : V →ₗ[k] V)
    (hf : ∀ x ∈ M, f x ∈ M) (n : ℕ) (x : M) :
    (((((f.restrictScalars A).restrict hf) ^ n) x : M) : V) = (f ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

/-- A polynomial over `A` evaluated at the restriction of `f` to an invariant `A`-submodule is
the restriction of the polynomial evaluated at `f`. -/
theorem aeval_restrict_coe_of_lattice (M : Submodule A V) (f : V →ₗ[k] V)
    (hf : ∀ x ∈ M, f x ∈ M) (p : A[X]) (x : M) :
    ((aeval ((f.restrictScalars A).restrict hf) p x : M) : V) =
      aeval f (p.map (algebraMap A k)) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Polynomial.map_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Submodule.coe_smul, pow_restrict_coe_of_lattice]
    rw [algebraMap_smul]

/-- An endomorphism preserving a finitely generated spanning `A`-submodule is annihilated by a
monic polynomial with coefficients in `A`. -/
theorem exists_monic_aeval_eq_zero_of_lattice (M : Submodule A V) (hfg : M.FG)
    (hspan : Submodule.span k (M : Set V) = ⊤) (f : V →ₗ[k] V) (hf : ∀ x ∈ M, f x ∈ M) :
    ∃ p : A[X], p.Monic ∧ aeval f (p.map (algebraMap A k)) = 0 := by
  have : Module.Finite A M := Module.Finite.iff_fg.mpr hfg
  obtain ⟨p, hp, hp0⟩ := (Module.End.isIntegral (R := A) (M := M)).isIntegral
    ((f.restrictScalars A).restrict hf)
  refine ⟨p, hp, ?_⟩
  have hp0' : aeval ((f.restrictScalars A).restrict hf) p = 0 := by
    rw [aeval_def]; exact hp0
  apply LinearMap.ext_on_range (v := fun x : M => (x : V))
  · show Submodule.span k (Set.range (Subtype.val : M → V)) = ⊤
    rw [Subtype.range_coe]; exact hspan
  · intro x
    rw [← aeval_restrict_coe_of_lattice M f hf p x, hp0']
    simp

omit [Module A V] [IsScalarTower A k V] in
/-- A root of the characteristic polynomial of `f` in an extension field is a root of every
polynomial that annihilates `f`. -/
theorem isRoot_map_of_isRoot_map_charpoly [FiniteDimensional k V] (L : Type*) [Field L]
    [Algebra k L] (f : V →ₗ[k] V) (P : k[X]) (hP : aeval f P = 0) (r : L)
    (hr : (f.charpoly.map (algebraMap k L)).IsRoot r) : (P.map (algebraMap k L)).IsRoot r := by
  rw [← LinearMap.charpoly_baseChange, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hr
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  have h1 := Module.End.aeval_apply_of_hasEigenvector hx (p := P.map (algebraMap k L))
  have h2 : aeval (LinearMap.baseChange L f) (P.map (algebraMap k L)) = 0 := by
    rw [aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom k L V) f P
    rw [hP, map_zero] at this
    exact this
  rw [h2, LinearMap.zero_apply] at h1
  rcases smul_eq_zero.mp h1.symm with h | h
  · exact h
  · exact absurd h hx.2

omit [Module A V] [IsScalarTower A k V] in
/-- If a monic polynomial over `A` annihilates `f`, every coefficient of the characteristic
polynomial of `f` is integral over `A`. -/
theorem isIntegral_coeff_charpoly_of_aeval_eq_zero [FiniteDimensional k V] (f : V →ₗ[k] V)
    (p : A[X]) (hp : p.Monic) (hp0 : aeval f (p.map (algebraMap A k)) = 0) (j : ℕ) :
    IsIntegral A (f.charpoly.coeff j) := by
  set L := AlgebraicClosure k
  have hinj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  rw [← isIntegral_algebraMap_iff hinj, ← Polynomial.coeff_map]
  set Q := f.charpoly.map (algebraMap k L) with hQ
  have hQm : Q.Monic := (LinearMap.charpoly_monic f).map _
  have hcard : Q.roots.card = Q.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  have hroots : ∀ r ∈ Q.roots, IsIntegral A r := by
    intro r hr
    have hr' : Q.IsRoot r := (Polynomial.mem_roots hQm.ne_zero).mp hr
    have h := isRoot_map_of_isRoot_map_charpoly L f _ hp0 r hr'
    refine ⟨p, hp, ?_⟩
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
    rw [← Polynomial.eval_map]; exact h
  by_cases hj : j ≤ Q.natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_card hcard hj, hQm.leadingCoeff, one_mul]
    refine IsIntegral.mul ?_ ?_
    · exact (isIntegral_one.neg).pow _
    · rw [Multiset.esymm]
      refine IsIntegral.multiset_sum ?_
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
      refine IsIntegral.multiset_prod ?_
      intro y hy
      exact hroots y (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hs).1 hy)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    exact isIntegral_zero

variable [IsIntegrallyClosed A] [IsFractionRing A k] [FiniteDimensional k V]

/-- **Integrality of the characteristic polynomial.** Let `A` be an integrally closed domain
with fraction field `k`, and let `f` be an endomorphism of a finite-dimensional `k`-vector space
`V` that maps a finitely generated `A`-submodule `M` spanning `V` into itself.  Then the
characteristic polynomial of `f` has coefficients in `A`. -/
theorem exists_monic_map_eq_charpoly_of_lattice (M : Submodule A V) (hfg : M.FG)
    (hspan : Submodule.span k (M : Set V) = ⊤) (f : V →ₗ[k] V) (hf : ∀ x ∈ M, f x ∈ M) :
    ∃ p : A[X], p.Monic ∧ p.map (algebraMap A k) = f.charpoly := by
  obtain ⟨p, hp, hp0⟩ := exists_monic_aeval_eq_zero_of_lattice M hfg hspan f hf
  have hlift : f.charpoly ∈ Polynomial.lifts (algebraMap A k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_coeff_charpoly_of_aeval_eq_zero f p hp hp0 j)
    exact ⟨y, hy⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (LinearMap.charpoly_monic f)
  exact ⟨q, hqm, hq⟩

/-- The trace of an endomorphism that preserves a lattice over an integrally closed domain `A`
lies in `A`. -/
theorem trace_mem_range_of_lattice (M : Submodule A V) (hfg : M.FG)
    (hspan : Submodule.span k (M : Set V) = ⊤) (f : V →ₗ[k] V) (hf : ∀ x ∈ M, f x ∈ M) :
    LinearMap.trace k V f ∈ (algebraMap A k).range := by
  obtain ⟨p, -, hpf⟩ := exists_monic_map_eq_charpoly_of_lattice M hfg hspan f hf
  rw [LinearMap.trace_eq_matrix_trace k (Module.Free.chooseBasis k V) f]
  by_cases hV : Nonempty (Module.Free.ChooseBasisIndex k V)
  · rw [Matrix.trace_eq_neg_charpoly_coeff]
    have h : (LinearMap.toMatrix (Module.Free.chooseBasis k V) (Module.Free.chooseBasis k V)
        f).charpoly = f.charpoly := rfl
    rw [h, ← hpf, Polynomial.coeff_map]
    exact ⟨-p.coeff (Fintype.card (Module.Free.ChooseBasisIndex k V) - 1), by simp⟩
  · rw [not_nonempty_iff] at hV
    exact ⟨0, by simp [Matrix.trace]⟩

end LinearMap
