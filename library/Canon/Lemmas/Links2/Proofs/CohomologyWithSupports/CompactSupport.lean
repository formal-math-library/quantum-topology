import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.LinearAlgebra.Subquotient
import Canon.Published3.AlgebraicTopology.CompactSupportMaps

/-!
# Classes with compact support

The official cohomology with compact supports is a limit over the compact subsets. The proofs on
intersection forms use cocycles with compact support instead, and take their classes in singular
cohomology. The cocycles modulo the coboundaries of the cochains with compact support are the
official cohomology, and the class of a cocycle is its image under the official map to singular
cohomology.

## Main results

* `Published2.Links.CompactSupport.cohomologyEquiv`: the two cohomology groups.
* `Published2.Links.CompactSupport.coe_supportedClass_eq`: the class of a cocycle.
* `Published2.Links.CompactSupport.range_toCohomology`: the classes with compact support.
-/

noncomputable section

namespace Published2.Links.CompactSupport

open AlgebraicTopology Published3 Set Submodule TopologicalSpace

variable {M : Type} [TopologicalSpace M] {k : ℕ}

/-- The cocycles modulo the coboundaries of the cochains with compact support. -/
abbrev Cohomology (M : Type) [TopologicalSpace M] (k : ℕ) : Type :=
  Subquotient (compactSupportCocycles (univ : Set M) k) (compactSupportCoboundaries univ k)

/-- A cocycle vanishing outside a compact set has compact support. -/
theorem mem_compactSupportCocycles_of_mem {K : Compacts M} {φ : singularCochain M ℚ k}
    (h : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) : φ ∈ compactSupportCocycles univ k :=
  ⟨⟨K, K.isCompact, subset_univ _, mem_relativeCochains_iff_isVanishingOn.1 h.1⟩, h.2⟩

/-- The class of a cocycle vanishing outside the compact set `K`. -/
def ofCompact (k : ℕ) (K : Compacts M) :
    relativeCohomology ℚ M ℚ (K : Set M)ᶜ k →ₗ[ℚ] Cohomology M k :=
  Subquotient.map LinearMap.id (fun _ h => mem_compactSupportCocycles_of_mem h) fun φ _ h => by
    cases k with
    | zero => exact h
    | succ m =>
      obtain ⟨ψ, hψ, h⟩ := h
      exact ⟨ψ, ⟨K, K.isCompact, subset_univ _, mem_relativeCochains_iff_isVanishingOn.1 hψ⟩, h⟩

open Classical in
/-- The classes of cocycles vanishing outside compact sets, for all compact sets at once. -/
def compare (M : Type) [TopologicalSpace M] (k : ℕ) :
    compactSupportCohomology ℚ M ℚ k →ₗ[ℚ] Cohomology M k :=
  Module.DirectLimit.lift ℚ (Compacts M) (fun K : Compacts M => relativeCohomology ℚ M ℚ (↑K)ᶜ k)
    (fun _ _ h => relativeCohomology.complRestrict ℚ ℚ k (SetLike.coe_subset_coe.2 h))
    (ofCompact k) fun K L h c => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [relativeCohomology.complRestrict_mk]
      rfl

/-- The class given by a class of `(M, M - K)`. -/
theorem compare_ι (K : Compacts M) (c : relativeCohomology ℚ M ℚ (K : Set M)ᶜ k) :
    compare M k (compactSupportCohomology.ι ℚ ℚ k K c) = ofCompact k K c := by
  classical
  exact Module.DirectLimit.lift_of _ _ _

/-- Every class with compact support is the class of a cocycle vanishing outside a compact set. -/
theorem exists_ι_eq (x : compactSupportCohomology ℚ M ℚ k) :
    ∃ (K : Compacts M) (φ : singularCochain M ℚ k) (h : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k),
      compactSupportCohomology.ι ℚ ℚ k K (Submodule.Quotient.mk ⟨φ, h⟩) = x := by
  classical
  obtain ⟨K, c, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨⟨φ, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨K, φ, h, rfl⟩

/-- The class of a cocycle does not depend on the compact set outside which it vanishes. -/
theorem ι_mk_eq_of_le {K L : Compacts M} (hKL : K ≤ L) {φ : singularCochain M ℚ k}
    (h : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) :
    compactSupportCohomology.ι ℚ ℚ k K (Submodule.Quotient.mk ⟨φ, h⟩) =
      compactSupportCohomology.ι ℚ ℚ k L
        (Submodule.Quotient.mk ⟨φ, relativeCocycles_compl_le ℚ ℚ hKL k h⟩) := by
  classical
  refine (Module.DirectLimit.of_f (hij := hKL)).symm.trans ?_
  rw [relativeCohomology.complRestrict_mk]
  rfl

/-- The cohomology with compact supports is that of the cochains with compact support. -/
theorem bijective_compare : Function.Bijective (compare M k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨K, φ, h, rfl⟩ := exists_ι_eq x
    rw [compare_ι] at hx
    have hφ : φ ∈ compactSupportCoboundaries univ k :=
      (Subquotient.mk_eq_zero_iff (mem_compactSupportCocycles_of_mem h)).1 hx
    obtain ⟨L, hKL, hL⟩ :
        ∃ L : Compacts M, K ≤ L ∧ φ ∈ relativeCoboundaries ℚ M ℚ (L : Set M)ᶜ k := by
      cases k with
      | zero => exact ⟨K, le_rfl, hφ⟩
      | succ m =>
        obtain ⟨ψ, ⟨L, hL, -, hψ⟩, hφ⟩ := hφ
        exact ⟨K ⊔ ⟨L, hL⟩, le_sup_left, ψ, mem_relativeCochains_iff_isVanishingOn.2
          (hψ.mono (compl_subset_compl.2 subset_union_right)), hφ⟩
    rw [ι_mk_eq_of_le hKL h, show (Submodule.Quotient.mk ⟨φ, _⟩ : relativeCohomology _ _ _ _ _) = 0
      from (Submodule.Quotient.mk_eq_zero _).2 hL, map_zero]
  · obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk x
    obtain ⟨K, hK, -, h⟩ := hφ.1
    exact ⟨compactSupportCohomology.ι ℚ ℚ k ⟨K, hK⟩ (Submodule.Quotient.mk
      ⟨φ, mem_relativeCochains_iff_isVanishingOn.2 h, hφ.2⟩), compare_ι _ _⟩

/-- **The official cohomology with compact supports is the cohomology of the cochains with compact
support.** -/
def cohomologyEquiv (M : Type) [TopologicalSpace M] (k : ℕ) :
    compactSupportCohomology ℚ M ℚ k ≃ₗ[ℚ] Cohomology M k :=
  .ofBijective (compare M k) bijective_compare

/-- The class of a cocycle vanishing outside a compact set is its class. -/
theorem cohomologyEquiv_ι {K : Compacts M} {φ : singularCochain M ℚ k}
    (h : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) :
    cohomologyEquiv M k (compactSupportCohomology.ι ℚ ℚ k K (Submodule.Quotient.mk ⟨φ, h⟩)) =
      Subquotient.mk (mem_compactSupportCocycles_of_mem h) :=
  compare_ι _ _

/-- **The class of a cocycle with compact support is the image of its class with compact support
under the official map to singular cohomology.** -/
theorem coe_supportedClass_eq (φ : compactSupportCocycles (univ : Set M) k) :
    (supportedClass k φ : singularCohomologyB ℚ M ℚ k) =
      CompactSupport.toCohomology (X := M) ℚ ℚ k
        ((cohomologyEquiv M k).symm (Subquotient.mk φ.2)) := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨K, hK, -, h⟩ := hφ.1
  have h' : φ ∈ relativeCocycles ℚ M ℚ ((⟨K, hK⟩ : Compacts M) : Set M)ᶜ k :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 h, hφ.2⟩
  rw [← cohomologyEquiv_ι h', LinearEquiv.symm_apply_apply]
  exact (compactSupportCohomology.lift_ι k
    (fun K : Compacts M => relativeCohomology.forget ℚ M ℚ (K : Set M)ᶜ k) _ _
    (Submodule.Quotient.mk ⟨φ, h'⟩)).symm

/-- The classes of cocycles with compact support are the range of the official map. -/
theorem range_toCohomology :
    LinearMap.range (CompactSupport.toCohomology (X := M) ℚ ℚ k) = classesIn univ k := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨φ, hφ, h⟩ := Subquotient.exists_mk (cohomologyEquiv M k x)
    rw [← (cohomologyEquiv M k).symm_apply_apply x, ← h, ← coe_supportedClass_eq ⟨φ, hφ⟩]
    exact (supportedClass k ⟨φ, hφ⟩).2
  · obtain ⟨φ, h⟩ := supportedClass_surjective k ⟨x, hx⟩
    exact ⟨_, (coe_supportedClass_eq φ).symm.trans (congrArg Subtype.val h)⟩

end Published2.Links.CompactSupport
