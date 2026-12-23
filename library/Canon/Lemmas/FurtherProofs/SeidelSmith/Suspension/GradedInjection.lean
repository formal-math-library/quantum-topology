/-
Injective maps between the cohomologies of two graded complexes.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Injections of graded cohomology

A chain map with a left inverse up to homotopy is injective on cohomology, and two vector spaces
that embed in each other are isomorphic.

## Main results

* `SeidelSmith.exists_injective_gradedCohomology`: the injection on cohomology.
* `SeidelSmith.nonempty_linearEquiv_of_injective`: vector spaces that embed in each other.
-/

open EmbeddedKahler Function

namespace SeidelSmith

section Cohomology

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- Chain maps `P`, `Q` of graded complexes with `P Q` homotopic to minus the identity, over the
field with two elements the identity: `Q` is injective on cohomology. -/
theorem exists_injective_gradedCohomology {D : V →ₗ[R] V} {D' : W →ₗ[R] W}
    {C : ℤ → Submodule R V} {C' : ℤ → Submodule R W} {P : W →ₗ[R] V} {Q : V →ₗ[R] W}
    {K : V →ₗ[R] V} (hP : D ∘ₗ P = P ∘ₗ D') (hQ : D' ∘ₗ Q = Q ∘ₗ D)
    (hK : P ∘ₗ Q + LinearMap.id = D ∘ₗ K + K ∘ₗ D) (hPC : ∀ k, (C' k).map P ≤ C k)
    (hQC : ∀ k, (C k).map Q ≤ C' k) (hKC : ∀ k, (C (k + 1)).map K ≤ C k) (k : ℤ) :
    ∃ f : gradedCohomology D C k →ₗ[R] gradedCohomology D' C' k, Injective f := by
  have hres : ∀ z ∈ C k ⊓ LinearMap.ker D, Q z ∈ C' k ⊓ LinearMap.ker D' := fun z hz =>
    ⟨hQC k ⟨z, hz.1, rfl⟩, by
      have h := LinearMap.congr_fun hQ z
      simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hz.2, map_zero] at h
      exact h⟩
  have hle : ((C (k - 1)).map D).comap (C k ⊓ LinearMap.ker D).subtype ≤
      (((C' (k - 1)).map D').comap (C' k ⊓ LinearMap.ker D').subtype).comap
        (Q.restrict hres) := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hz
    exact ⟨Q w, hQC _ ⟨w, hw, rfl⟩, (LinearMap.congr_fun hQ w).trans (congrArg Q hwz)⟩
  have hinj : Injective (Submodule.mapQ _ _ (Q.restrict hres) hle) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← le_bot_iff, Submodule.map_le_iff_le_comap]
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hwz' : D' w = Q z := hwz
    have hK' := LinearMap.congr_fun hK z.1
    have hP' := LinearMap.congr_fun hP w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.1 z.2.2, map_zero, add_zero, hwz'] at hK' hP'
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨K z - P w, (C (k - 1)).sub_mem
      (hKC (k - 1) ⟨z, by simpa using z.2.1, rfl⟩) (hPC _ ⟨w, hw, rfl⟩), ?_⟩
    rw [map_sub, hP', ← hK', add_sub_cancel_left, Submodule.subtype_apply]
  exact ⟨_, hinj⟩

end Cohomology

/-- Two vector spaces that embed in each other are isomorphic. -/
theorem nonempty_linearEquiv_of_injective {k V W : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} (hf : Injective f)
    {g : W →ₗ[k] V} (hg : Injective g) : Nonempty (V ≃ₗ[k] W) :=
  nonempty_linearEquiv_of_lift_rank_eq
    ((f.lift_rank_le_of_injective hf).antisymm (g.lift_rank_le_of_injective hg))

end SeidelSmith
