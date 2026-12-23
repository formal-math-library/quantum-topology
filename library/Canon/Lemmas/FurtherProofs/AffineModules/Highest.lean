/-
Highest weight vectors of finite-dimensional representations.
-/
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent
import Canon.Lemmas.FurtherProofs.AffineModules.Triangular
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Highest weight vectors of finite-dimensional representations

A finite-dimensional representation of a Lie algebra with Chevalley generators `e i`, `f i`, `h i`
contains a common eigenvector of the `h i` that all `e i` kill.

## Main results

* `LieAlgebra.exists_forall_apply_eq_smul`: common eigenvectors of commuting operators.
* `LieAlgebra.Basis.exists_highest`: the highest weight vector.
-/

noncomputable section

open Module Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] {W : Submodule K V}

/-- An operator has an eigenvector in a finite-dimensional invariant subspace. -/
theorem exists_inf_eigenspace_ne_bot (T : End K V) (hfg : W.FG) (hW : W ≠ ⊥)
    (hst : ∀ u ∈ W, T u ∈ W) : ∃ c : K, W ⊓ T.eigenspace c ≠ ⊥ := by
  have : Module.Finite K W := Module.Finite.iff_fg.2 hfg
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hst)
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  refine ⟨c, fun h => hu.2 (Subtype.ext ((Submodule.mem_bot K).1 (h ▸ ⟨u.2, ?_⟩)))⟩
  exact Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hu.apply_eq_smul)

/-- Commuting operators have a common eigenvector in a finite-dimensional invariant subspace. -/
theorem exists_forall_apply_eq_smul {κ : Type*} [Finite κ] {T : κ → End K V}
    (hT : ∀ i j, Commute (T i) (T j)) (hfg : W.FG) (hW : W ≠ ⊥)
    (hst : ∀ i, ∀ u ∈ W, T i u ∈ W) : ∃ u ∈ W, u ≠ 0 ∧ ∀ i, ∃ c : K, T i u = c • u := by
  classical
  have := Fintype.ofFinite κ
  have : Module.Finite K W := Module.Finite.iff_fg.2 hfg
  suffices ∀ s : Finset κ, ∃ W' ≤ W, W' ≠ ⊥ ∧ (∀ i, ∀ u ∈ W', T i u ∈ W') ∧
      ∀ i ∈ s, ∃ c : K, ∀ u ∈ W', T i u = c • u by
    obtain ⟨W', hle, hne, -, h⟩ := this Finset.univ
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨u, hle hu, hu0, fun i => (h i (Finset.mem_univ i)).imp fun c hc => hc u hu⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨W, le_rfl, hW, hst, by simp⟩
  | insert j s _ ih =>
    obtain ⟨W', hle, hne, hst', h⟩ := ih
    obtain ⟨c, hc⟩ := exists_inf_eigenspace_ne_bot (T j)
      (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hle)) hne (hst' j)
    refine ⟨_, inf_le_left.trans hle, hc, fun i u hu => ⟨hst' i u hu.1, ?_⟩, fun i hi => ?_⟩
    · have h1 := Module.End.mem_eigenspace_iff.1 hu.2
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← Module.End.mul_apply, (hT j i).eq,
        Module.End.mul_apply, h1, map_smul]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨c, fun u hu => Module.End.mem_eigenspace_iff.1 hu.2⟩
      · exact (h i hi).imp fun c hc u hu => hc u hu.1

/-- **Highest weight vectors** exist in finite-dimensional invariant subspaces, and the lowering
generators act nilpotently on them. -/
theorem Basis.exists_highest [CharZero K] {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra K g]
    {H : LieSubalgebra K g} (b : LieAlgebra.Basis ι H) (R : g →ₗ⁅K⁆ End K V) (hfg : W.FG)
    (hW : W ≠ ⊥) (hst : ∀ x, ∀ u ∈ W, R x u ∈ W) : ∃ u ∈ W, u ≠ 0 ∧ (∀ i, R (b.e i) u = 0) ∧
      (∀ i, ∃ c : K, R (b.h i) u = c • u) ∧ ∀ i, ∃ n, (R (b.f i) ^ n) u = 0 := by
  obtain ⟨r, hr, hef⟩ := b.exists_height
  have : Module.Finite K W := Module.Finite.iff_fg.2 hfg
  -- the numbers that are eigenvalues of the height
  let A : Set K := {c | ∃ u ∈ W, u ≠ 0 ∧ R r u = c • u}
  have hA : A.Finite := (Module.End.finite_hasEigenvalue ((R r).restrict (hst r))).subset (by
    rintro c ⟨u, hu, hu0, hc⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨u, hu⟩)
      ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext hc), fun h => hu0 (congrArg Subtype.val h)⟩)
  have hseq : ∀ (c a : K), a ≠ 0 → ∃ n : ℕ, c + n * a ∉ A := fun c a ha => by
    by_contra! h
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => c + n * a)
      (fun m n hmn => Nat.cast_injective (mul_right_cancel₀ ha (add_left_cancel hmn))) h hA
  have hne : ∀ c, W ⊓ (R r).eigenspace c ≠ ⊥ ↔ c ∈ A := fun c => by
    rw [Submodule.ne_bot_iff]
    simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
    exact ⟨fun ⟨u, hu, hu0⟩ => ⟨u, hu.1, hu0, hu.2⟩, fun ⟨u, hu, hu0, hc⟩ => ⟨u, ⟨hu, hc⟩, hu0⟩⟩
  obtain ⟨c, hc, hc1⟩ : ∃ c ∈ A, c + 1 ∉ A := by
    classical
    obtain ⟨c, hc⟩ := exists_inf_eigenspace_ne_bot (R r) hfg hW (hst r)
    have hex := hseq c 1 one_ne_zero
    have h0 : Nat.find hex ≠ 0 := fun h => by
      have := Nat.find_spec hex
      rw [h, Nat.cast_zero, zero_mul, add_zero] at this
      exact this ((hne c).1 hc)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨c + n * 1, not_not.1 (Nat.find_min hex (by omega)), ?_⟩
    have := Nat.find_spec hex
    rwa [hn, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← add_assoc] at this
  have hab := b.isLieAbelian_cartan
  have hrh : ∀ i, ⁅r, b.h i⁆ = 0 := fun i =>
    congrArg Subtype.val (trivial_lie_zero H H ⟨r, hr⟩ (b.h' i))
  have hcomm : ∀ {x y : g}, ⁅x, y⁆ = 0 → Commute (R x) (R y) := fun h => by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, h, map_zero]
  obtain ⟨u, hu, hu0, huh⟩ := exists_forall_apply_eq_smul (T := fun i => R (b.h i))
    (fun i j => hcomm (b.lie_h_h i j))
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le inf_le_left)) ((hne c).2 hc)
    fun i u hu => ⟨hst _ u hu.1, by
      have h1 := Module.End.mem_eigenspace_iff.1 hu.2
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← Module.End.mul_apply,
        (hcomm (hrh i)).eq, Module.End.mul_apply, h1, map_smul]⟩
  have hur := Module.End.mem_eigenspace_iff.1 hu.2
  refine ⟨u, hu.1, hu0, fun i => ?_, huh, fun i => ?_⟩
  · by_contra h
    refine hc1 ⟨_, hst (b.e i) u hu.1, h, ?_⟩
    have h1 := rep_lie_apply R r (b.e i) u
    rw [(hef i).1, hur, map_smul, eq_sub_iff_add_eq] at h1
    rw [← h1, add_smul, one_smul, add_comm]
  · obtain ⟨n, hn⟩ := hseq c (-1) (neg_ne_zero.2 one_ne_zero)
    refine ⟨n, by_contra fun h => hn ⟨_, ?_, h, ?_⟩⟩
    · clear hn h
      induction n with
      | zero => exact hu.1
      | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hst _ _ ih
    · clear hn h
      induction n with
      | zero => simpa using hur
      | succ n ih =>
        have h1 := rep_lie_apply R r (b.f i) ((R (b.f i) ^ n) u)
        rw [(hef i).2, ih, map_smul, map_neg, LinearMap.neg_apply, eq_sub_iff_add_eq] at h1
        rw [pow_succ', Module.End.mul_apply, ← h1]
        push_cast
        module

end LieAlgebra
