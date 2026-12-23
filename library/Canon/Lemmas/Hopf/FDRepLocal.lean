/-
Endomorphisms of an indecomposable finite-dimensional representation.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Projection

/-!
# Endomorphisms of an indecomposable representation

A finite-dimensional representation is indecomposable when it is not zero and its only
idempotent endomorphisms are `0` and the identity.  By Fitting's lemma its endomorphism ring is
local, with the nilpotent endomorphisms as its radical.  This file proves the consequences in
the category `Hopf.FDRep` of finite-dimensional representations of an algebra over a field.

## Main results

* `Hopf.FDRep.isNilpotent_or_isIso_of_indecomposable`: an endomorphism of a representation
  without idempotents other than `0` and the identity is nilpotent or an isomorphism.
* `Hopf.FDRep.exists_isNilpotent_sub_smul_of_indecomposable`: over an algebraically closed
  field, every endomorphism of an indecomposable representation is a scalar plus a nilpotent
  endomorphism.
* `Hopf.FDRep.isNilpotent_comp_of_not_nonempty_iso`: a composite `M ⟶ N ⟶ M` through an
  indecomposable representation `N` that is not isomorphic to the indecomposable representation
  `M` is nilpotent.
* `Hopf.FDRep.isNilpotent_comp_of_isNilpotent`: the composite of a nilpotent endomorphism of an
  indecomposable representation with any endomorphism is nilpotent.
-/

universe u v

namespace Hopf

namespace FDRep

open CategoryTheory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- The powers of the linear map of an endomorphism of a representation commute with the
action. -/
theorem pow_val_comp_ρ {M : FDRep k A} (f : M ⟶ M) (n : ℕ) (a : A) :
    (f.1 ^ n) ∘ₗ M.ρ a = M.ρ a ∘ₗ (f.1 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hf : f.1 ∘ₗ M.ρ a = M.ρ a ∘ₗ f.1 := f.2 a
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc]

/-- **Fitting's lemma** for a representation whose only idempotent endomorphisms are `0` and
the identity: every endomorphism is nilpotent or an isomorphism.  The representation is the
direct sum of the kernel and the range of a high power of the endomorphism, both stable under
the action, and the projection onto the range along the kernel is an idempotent
endomorphism. -/
theorem isNilpotent_or_isIso_of_indecomposable {M : FDRep k A}
    (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) (f : M ⟶ M) :
    IsNilpotent f.1 ∨ IsIso f := by
  obtain ⟨n, hn1, hc⟩ := ((Filter.eventually_ge_atTop 1).and
    (LinearMap.eventually_isCompl_ker_pow_range_pow f.1)).exists
  have hP : IsRepHom M.ρ M.ρ
      ((LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n)) hc.symm) := by
    intro a
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy⟩ := Submodule.projection_apply_mem hc.symm x
    have h2 := Submodule.sub_projection_mem hc.symm x
    have h3 : M.ρ a ((LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n)) hc.symm x)
        ∈ LinearMap.range (f.1 ^ n) :=
      ⟨M.ρ a y, by rw [← hy]; exact LinearMap.congr_fun (pow_val_comp_ρ f n a) y⟩
    have h4 : M.ρ a (x - (LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n))
        hc.symm x) ∈ LinearMap.ker (f.1 ^ n) := by
      rw [LinearMap.mem_ker] at h2 ⊢
      have h5 := LinearMap.congr_fun (pow_val_comp_ρ f n a)
        (x - (LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n)) hc.symm x)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, map_zero] at h5
      exact h5
    have h6 : M.ρ a x = M.ρ a ((LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n))
        hc.symm x) + M.ρ a (x - (LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n))
        hc.symm x) := by
      rw [← map_add, add_sub_cancel]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h6, map_add,
      Submodule.projection_apply_of_mem_left hc.symm h3,
      (Submodule.projection_apply_eq_zero_iff hc.symm).2 h4, add_zero]
  obtain ⟨e, he⟩ : ∃ e : M ⟶ M,
      e.1 = (LinearMap.range (f.1 ^ n)).projection (LinearMap.ker (f.1 ^ n)) hc.symm :=
    ⟨⟨_, mem_intertwiners hP⟩, rfl⟩
  have hee : e ≫ e = e := hom_ext (by
    rw [comp_val, he]
    exact LinearMap.ext fun w => Submodule.projection_apply_of_mem_left hc.symm
      (Submodule.projection_apply_mem hc.symm w))
  rcases hind e hee with h0 | h1
  · refine Or.inl ⟨n, LinearMap.ext fun x => ?_⟩
    have h := Submodule.projection_apply_of_mem_left hc.symm
      (⟨x, rfl⟩ : (f.1 ^ n) x ∈ LinearMap.range (f.1 ^ n))
    rw [← he, h0, zero_val, LinearMap.zero_apply] at h
    exact h.symm
  · refine Or.inr ?_
    have hker : ∀ w, (f.1 ^ n) w = 0 → w = 0 := fun w hw => by
      have h := (Submodule.projection_apply_eq_zero_iff hc.symm).2 (LinearMap.mem_ker.2 hw)
      rwa [← he, h1, id_val, LinearMap.id_apply] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hinj : Function.Injective f.1 := (injective_iff_map_eq_zero f.1).2 fun w hw =>
      hker w (by rw [pow_succ, Module.End.mul_apply, hw, map_zero])
    exact isIso_of_bijective f ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- A nilpotent endomorphism of a representation on a non-zero space is not injective. -/
theorem not_injective_of_isNilpotent {M : FDRep k A} [Nontrivial M.V] {f : M ⟶ M}
    (hf : IsNilpotent f.1) : ¬ Function.Injective f.1 := by
  intro hinj
  obtain ⟨n, hn⟩ := hf
  obtain ⟨x, hx⟩ := exists_ne (0 : M.V)
  have hpow : ∀ m : ℕ, Function.Injective (f.1 ^ m) := fun m => by
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp hinj
  exact hx (hpow n (by rw [hn, LinearMap.zero_apply, map_zero]))

/-- Over an algebraically closed field, every endomorphism of a non-zero representation whose
only idempotent endomorphisms are `0` and the identity is a scalar multiple of the identity
plus a nilpotent endomorphism: the scalar is an eigenvalue. -/
theorem exists_isNilpotent_sub_smul_of_indecomposable [IsAlgClosed k] {M : FDRep k A}
    [Nontrivial M.V] (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) (f : M ⟶ M) :
    ∃ c : k, IsNilpotent (f - c • 𝟙 M).1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.1
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨c, (isNilpotent_or_isIso_of_indecomposable hind (f - c • 𝟙 M)).resolve_right
    fun hiso => hx.2 ((bijective_of_isIso (f - c • 𝟙 M)).1 ?_)⟩
  change f.1 x - c • x = (f - c • 𝟙 M).1 0
  rw [hx.apply_eq_smul, sub_self, map_zero]

/-- Let `M` and `N` be representations whose only idempotent endomorphisms are `0` and the
identity, with `M` not zero.  If `M` and `N` are not isomorphic, every composite `M ⟶ N ⟶ M` is
nilpotent: otherwise it is an isomorphism, and then `N ⟶ M ⟶ N` through its inverse is an
idempotent of `N` that is neither `0` nor the identity. -/
theorem isNilpotent_comp_of_not_nonempty_iso {M N : FDRep k A} [Nontrivial M.V]
    (hM : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M)
    (hN : ∀ e : N ⟶ N, e ≫ e = e → e = 0 ∨ e = 𝟙 N) (h : ¬ Nonempty (M ≅ N))
    (f : M ⟶ N) (g : N ⟶ M) : IsNilpotent (f ≫ g).1 := by
  refine (isNilpotent_or_isIso_of_indecomposable hM (f ≫ g)).resolve_right fun hiso => ?_
  have h1 : f ≫ g ≫ inv (f ≫ g) = 𝟙 M := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hee : ((g ≫ inv (f ≫ g)) ≫ f) ≫ (g ≫ inv (f ≫ g)) ≫ f = (g ≫ inv (f ≫ g)) ≫ f := by
    simp only [Category.assoc]
    rw [reassoc_of% h1]
  rcases hN _ hee with h0 | h2
  · apply id_ne_zero M
    have h3 : f ≫ ((g ≫ inv (f ≫ g)) ≫ f) ≫ g ≫ inv (f ≫ g) = 𝟙 M := by
      simp only [Category.assoc]
      rw [reassoc_of% h1, h1]
    rw [← h3, h0, Limits.zero_comp, Limits.comp_zero]
  · exact h ⟨⟨f, g ≫ inv (f ≫ g), h1, h2⟩⟩

/-- The composite of a nilpotent endomorphism of a non-zero representation, whose only
idempotent endomorphisms are `0` and the identity, with any endomorphism is nilpotent: the
nilpotent endomorphisms form an ideal of the endomorphism ring. -/
theorem isNilpotent_comp_of_isNilpotent {M : FDRep k A} [Nontrivial M.V]
    (hM : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) {f : M ⟶ M} (hf : IsNilpotent f.1)
    (g : M ⟶ M) : IsNilpotent (f ≫ g).1 := by
  refine (isNilpotent_or_isIso_of_indecomposable hM (f ≫ g)).resolve_right fun hiso => ?_
  exact not_injective_of_isNilpotent hf
    (Function.Injective.of_comp (f := g.1) (bijective_of_isIso (f ≫ g)).1)

end FDRep

end Hopf
