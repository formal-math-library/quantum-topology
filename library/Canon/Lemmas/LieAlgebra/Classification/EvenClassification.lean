import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixClassification
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieAlgebra.Classification.ClassicalB
import Canon.Lemmas.LieAlgebra.Classification.ClassicalC
import Canon.Lemmas.LieAlgebra.Classification.ClassicalD
import Canon.Lemmas.LieAlgebra.Classification.EvenBridge
import Canon.Lemmas.LieAlgebra.Classification.Exceptional
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.LieSuper.Ladder.Okubo
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The simple Lie algebras, and the purely even simple Lie superalgebras

Over an algebraically closed field of characteristic zero, a finite-dimensional simple Lie
algebra is a special linear, an orthogonal or a symplectic Lie algebra, or it is of exceptional
type, and then the trace of the fourth power of its adjoint action is a multiple of the square of
its Killing form. The proof assembles the classification of the Cartan matrices of irreducible
root systems, the existence of a basis in the sense of `LieAlgebra.Basis` with the Cartan matrix
of a base, the isomorphism theorem for such bases applied to the matrix models, and the
computation of the fourth moments of the exceptional root systems.

For a simple Lie superalgebra with zero odd part, metrized by a form `B`, this gives: it is
`sl(m|0)`, or `osp(m|0)`, or `osp(0|2n)`, or it has Vogel parameters `a`, `b`, `2 (a + b)`.

## Main results

* `LieAlgebra.IsSimple.exists_forall_eq_mul_of_invariant`: on a simple Lie algebra over an
  algebraically closed field, an invariant bilinear form is a multiple of a given non-degenerate
  invariant form.
* `LieAlgebra.IsSimple.nonempty_lieEquiv_classical_or_exists_trace_ad_pow_four`: the
  classification, in the form above.
* `LieSuperalgebraB.exists_isSl_or_isOsp_or_hasVogelParameters`: the purely even simple Lie
  superalgebras.
-/

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A reindexing of a non-degenerate square matrix over a domain is non-degenerate. -/
theorem Matrix.Nondegenerate.reindex {m n R : Type*} [Finite m] [Finite n] [CommRing R]
    [IsDomain R] {M : Matrix m m R} (hM : M.Nondegenerate) (e : m ≃ n) :
    (Matrix.reindex e e M).Nondegenerate := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [Matrix.nondegenerate_iff_det_ne_zero] at hM ⊢
  rwa [Matrix.det_reindex_self]

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **Schur's lemma for invariant forms.** On a finite-dimensional simple Lie algebra over an
algebraically closed field, every invariant bilinear form is a scalar multiple of a given
non-degenerate invariant bilinear form. -/
theorem IsSimple.exists_forall_eq_mul_of_invariant [IsAlgClosed K] [FiniteDimensional K L]
    [IsSimple K L] {B C : LinearMap.BilinForm K L} (hB : B.Nondegenerate)
    (hBinv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hCinv : ∀ x y z : L, C ⁅x, y⁆ z = C x ⁅y, z⁆) :
    ∃ t : K, ∀ x y : L, C x y = t * B x y := by
  -- the map `φ` with `B (φ x) y = C x y` commutes with the adjoint action
  let φ : Module.End K L := (B.toDual hB).symm.toLinearMap ∘ₗ C
  have hφ : ∀ x y, B (φ x) y = C x y := fun x y => by
    simp [φ, LinearMap.BilinForm.apply_toDual_symm_apply]
  have hcomm : ∀ z x : L, φ ⁅z, x⁆ = ⁅z, φ x⁆ := by
    intro z x
    refine sub_eq_zero.mp (hB.1 _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hφ, ← lie_skew z x, ← lie_skew z (φ x),
      map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hCinv, hBinv, hφ]
  have : Nontrivial L := IsSimple.nontrivial K L
  -- an eigenspace of `φ` is a non-zero ideal
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue φ
  let I : LieIdeal K L :=
    { Module.End.eigenspace φ t with
      lie_mem := fun {z x} hx => by
        have hx' : φ x = t • x := Module.End.mem_eigenspace_iff.mp hx
        exact Module.End.mem_eigenspace_iff.mpr (by rw [hcomm, hx', lie_smul]) }
  have hI : I = ⊤ := by
    refine (IsSimple.eq_bot_or_eq_top I).resolve_left fun h => ht ?_
    have h' := congrArg (fun J : LieIdeal K L => (J : Submodule K L)) h
    simpa [I] using h'
  refine ⟨t, fun x y => ?_⟩
  have hx : x ∈ I := hI ▸ LieSubmodule.mem_top x
  have hx' : φ x = t • x := Module.End.mem_eigenspace_iff.mp hx
  rw [← hφ, hx', map_smul, LinearMap.smul_apply, smul_eq_mul]

variable (K L) in
/-- **The classification of the simple Lie algebras, in the form used for Vogel's parameters.** A
finite-dimensional simple Lie algebra over an algebraically closed field of characteristic zero
is isomorphic to a special linear, an orthogonal or a symplectic Lie algebra, or the trace of
the fourth power of its adjoint action is a multiple of the square of its Killing form (which
is the case for the five exceptional types). -/
theorem IsSimple.nonempty_lieEquiv_classical_or_exists_trace_ad_pow_four [IsAlgClosed K]
    [CharZero K] [FiniteDimensional K L] [IsSimple K L] :
    (∃ m : ℕ, Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin m) K)) ∨
    (∃ m : ℕ, Nonempty (L ≃ₗ⁅K⁆ Orthogonal.so (Fin m) K)) ∨
    (∃ n : ℕ, Nonempty (L ≃ₗ⁅K⁆ Symplectic.sp (Fin n) K)) ∨
    ∃ c : K, ∀ x : L, LinearMap.trace K L (ad K L x ^ 4) = c * killingForm K L x x ^ 2 := by
  classical
  obtain ⟨H, hH, b, B, hB⟩ := IsKilling.exists_cartanSubalgebra_base_basis K L
  rcases b.exists_cartanMatrix_reindex_eq with
    ⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩ | h
  · obtain ⟨H₂, b₂, hb₂⟩ := SpecialLinear.exists_basis_cartanMatrix_A K n
    exact .inl ⟨_, B.nonempty_lieEquiv_sl e (hB ▸ h) hn b₂ hb₂⟩
  · have hnd : (CartanMatrix.B n).Nondegenerate := h ▸ (hB ▸ B.nondegen).reindex e
    obtain ⟨H₂, b₂, hb₂⟩ := Orthogonal.exists_basis_typeB K n hnd
    exact .inr (.inl ⟨_, B.nonempty_lieEquiv_so_of_typeB e (hB ▸ h) (by omega) b₂ hb₂⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨H₂, b₂, hb₂⟩ := Symplectic.exists_basis_cartanMatrix_C K k
    exact .inr (.inr (.inl ⟨_, B.nonempty_lieEquiv_sp e (hB ▸ h) (by omega) b₂ hb₂⟩))
  · obtain ⟨H₂, b₂, hb₂⟩ := Orthogonal.exists_basis_typeD K n (by omega)
    exact .inr (.inl ⟨_, B.nonempty_lieEquiv_so_of_typeD e (hB ▸ h) (by omega) b₂ hb₂⟩)
  · exact .inr (.inr (.inr (IsKilling.exists_trace_ad_pow_four_eq_of_cartanMatrix_eq b h)))

end LieAlgebra

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The purely even simple Lie superalgebras.** A simple finite-dimensional Lie superalgebra
with zero odd part over an algebraically closed field of characteristic zero, metrized by a
form `B`, is a special linear Lie algebra `sl(m|0)`, or an orthogonal or symplectic Lie algebra
`osp(m|2n)` with `m = 0` or `n = 0`, or has Vogel parameters `a`, `b`, `2 (a + b)` on the
exceptional line. -/
theorem exists_isSl_or_isOsp_or_hasVogelParameters [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K L] (hs : g.IsSimple) (hodd : g.part 1 = ⊥) (h : g.IsMetrized B) :
    (∃ m : ℕ, g.IsSl m 0) ∨ (∃ m n : ℕ, g.IsOsp m (2 * n)) ∨
      ∃ a b : K, g.HasVogelParameters B a b (2 * (a + b)) := by
  have h2 : IsUnit (2 : K) := two_ne_zero.isUnit
  let _ := g.lieRing hodd h2
  let _ := g.lieAlgebra hodd h2
  have : LieAlgebra.IsSimple K L := (g.isSimple_iff_lieAlgebra_isSimple hodd h2).mp hs
  rcases LieAlgebra.IsSimple.nonempty_lieEquiv_classical_or_exists_trace_ad_pow_four K L with
    ⟨m, ⟨e⟩⟩ | ⟨m, ⟨e⟩⟩ | ⟨n, ⟨e⟩⟩ | ⟨c, hc⟩
  · exact .inl ⟨m, g.isSl_of_equiv hodd e.toLinearEquiv e.map_lie⟩
  · exact .inr (.inl ⟨m, 0, g.isOsp_of_equiv_so hodd e.toLinearEquiv e.map_lie⟩)
  · exact .inr (.inl ⟨0, n, g.isOsp_of_equiv_sp hodd e.toLinearEquiv e.map_lie⟩)
  · -- the Killing form is a multiple of `B`
    obtain ⟨t, ht⟩ := LieAlgebra.IsSimple.exists_forall_eq_mul_of_invariant (C := killingForm K L)
      h.nondegenerate h.invariant fun x y z => LieModule.traceForm_apply_lie_apply K L L x y z
    refine .inr (.inr (hasVogelParameters_of_okubo hs hodd h (c := c * t ^ 2) fun x => ?_))
    rw [← g.ad_eq_bracket hodd h2, hc, ht]
    ring

end LieSuperalgebraB
