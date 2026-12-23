import Canon.Lemmas.LanglandsStatement.StandardRecognition
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Quotients supported at the origin

A non-zero module over the Weyl algebra on which every coordinate acts locally nilpotently has a
non-zero vector killed by the coordinates, and a simple one is the delta module at the origin. So
a finitely generated module without non-zero maps to the delta module has none to any module
supported at the origin: the form of the middle extension property the strict bound asks.

## Main results

* `Semipurity.exists_vacuum_of_isTorsion`: the vector killed by the coordinates.
* `Semipurity.eq_zero_of_forall_hom_standardModule`: the maps to supported modules vanish.
-/

universe u

open Monodromic

noncomputable section

namespace Semipurity

variable {k : Type u} [Field k] {p : ℕ}

/-- A non-zero module torsion along all coordinates has a non-zero vector killed by them. -/
theorem exists_vacuum_of_isTorsion {N : Type u} [AddCommGroup N]
    [Module (WeylAlgebra k (Fin p)) N] [Nontrivial N]
    (hN : ∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) :
    ∃ e : N, e ≠ 0 ∧ ∀ l, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) • e = 0 := by
  classical
  suffices h : ∀ s : Finset (Fin p),
      ∃ e : N, e ≠ 0 ∧ ∀ l ∈ s, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) • e = 0 by
    obtain ⟨e, he, h'⟩ := h Finset.univ
    exact ⟨e, he, fun l => h' l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨e, he⟩ := exists_ne (0 : N)
    exact ⟨e, he, by simp⟩
  | insert l s _ ih =>
    obtain ⟨e, he, hs⟩ := ih
    have h0 : (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ Nat.find (hN l e) • e = 0 :=
      Nat.find_spec (hN l e)
    obtain ⟨a, ha⟩ : ∃ a, Nat.find (hN l e) = a + 1 := Nat.exists_eq_succ_of_ne_zero fun h => he <| by
      rwa [h, pow_zero, one_smul] at h0
    refine ⟨(WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • e,
      Nat.find_min (hN l e) (ha ▸ Nat.lt_succ_self a), fun l' hl' => ?_⟩
    rcases Finset.mem_insert.1 hl' with rfl | hl'
    · rwa [smul_smul, ← pow_succ', ← ha]
    · rw [smul_smul, ((Weyl.X_comm l' l).pow_right a).eq, mul_smul, hs l' hl', smul_zero]

/-- A finitely generated module without non-zero maps to the delta module at the origin has no
non-zero maps to modules on which the coordinates are locally nilpotent. -/
theorem eq_zero_of_forall_hom_standardModule [CharZero k] {M₀ : Type u} [AddCommGroup M₀]
    [Module (WeylAlgebra k (Fin p)) M₀] [Module.Finite (WeylAlgebra k (Fin p)) M₀]
    (hM₀ : ∀ f : M₀ →ₗ[WeylAlgebra k (Fin p)] Weyl.standardModule (k := k) fun _ : Fin p => false,
      f = 0)
    (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N]
    (hN : ∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0)
    (g : M₀ →ₗ[WeylAlgebra k (Fin p)] N) : g = 0 := by
  by_contra hg
  have hK : LinearMap.ker g ≠ ⊤ := fun h => hg (LinearMap.ker_eq_top.1 h)
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom (LinearMap.ker g)).resolve_left hK
  have : IsSimpleModule (WeylAlgebra k (Fin p)) (M₀ ⧸ K) :=
    isSimpleModule_iff_isCoatom.2 hK
  have := IsSimpleModule.nontrivial (WeylAlgebra k (Fin p)) (M₀ ⧸ K)
  have hQ : ∀ l (y : M₀ ⧸ K), ∃ a : ℕ,
      (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0 := fun l y => by
    obtain ⟨m, rfl⟩ := K.mkQ_surjective y
    obtain ⟨a, ha⟩ := hN l (g m)
    refine ⟨a, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hle (show _ ∈ LinearMap.ker g by rw [LinearMap.mem_ker, map_smul, ha])
  obtain ⟨e, he, hX⟩ := exists_vacuum_of_isTorsion hQ
  obtain ⟨φ⟩ := Weyl.exists_equiv_of_vacuum (k := k) (M := M₀ ⧸ K) (fun _ : Fin p => false)
    (e := e) (by simp) (fun l _ => hX l) he
    (IsSimpleModule.span_singleton_eq_top (WeylAlgebra k (Fin p)) he)
  obtain ⟨m, hm⟩ := K.mkQ_surjective e
  refine he ?_
  have h := LinearMap.congr_fun (hM₀ (φ.symm.toLinearMap ∘ₗ K.mkQ)) m
  rw [LinearMap.zero_apply, LinearMap.comp_apply, hm] at h
  exact φ.symm.map_eq_zero_iff.1 h

end Semipurity
