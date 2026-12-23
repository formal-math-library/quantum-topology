/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SingularCohomology.SmallCocycle

/-!
# Pulling a cocycle back from an open part

Let `S` be embedded openly in `X`, let `q` be a map from `S` to `Y`, and let the preimage of the
support of a cocycle `φ` of `Y` be closed in `X`.  Then there is a cocycle of `X` with this support
which on the simplices of `S` is the pull back of `φ`.  A primitive on `S` with closed support
extends in the same way.

## Main results

* `FurtherTheory.RhoInvariant.exists_extended_pullback`: the cocycle.
* `FurtherTheory.RhoInvariant.exists_extended_primitive`: the primitive.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {m : ℕ}
  {U K : Set X}

/-- A simplex inside an open set or off a closed subset of it. -/
theorem iUnion_interior_openPair (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    ⋃ V ∈ ({U, Kᶜ} : Set (Set X)), interior V = univ := by
  rw [biUnion_insert, biUnion_singleton, hU.interior_eq, hK.isOpen_compl.interior_eq,
    eq_univ_iff_forall]
  exact fun x => (em (x ∈ K)).imp (fun h => hKU h) id

/-- The restriction of an extension by zero. -/
theorem singularCochainMap_extendByZero' (χ : singularCochain U R m) :
    singularCochainMap R R m (subsetInclusion U) (extendByZero U χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

/-- On the simplices of a set the coboundary of an extension by zero is the coboundary. -/
theorem singularCoboundary_extendByZero_apply (χ : singularCochain U R m)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌} (hσ : ∀ t, toMap σ t ∈ U) :
    singularCoboundary R X R m (extendByZero U χ) σ =
      singularCoboundary R U R m χ (restrictSimplex σ hσ) := by
  conv_lhs => rw [← singularSimplexMap_restrictSimplex σ hσ]
  show singularCochainMap R R (m + 1) (subsetInclusion U)
    (singularCoboundary R X R m (extendByZero U χ)) (restrictSimplex σ hσ) = _
  rw [singularCochainMap_singularCoboundary, singularCochainMap_extendByZero']

/-- An extension by zero vanishes off a set if the cochain does. -/
theorem isVanishingOn_extendByZero' {χ : singularCochain U R m} {S : Set X}
    (h : IsVanishingOn χ (Subtype.val ⁻¹' S)) : IsVanishingOn (extendByZero U χ) S := fun σ hσ => by
  by_cases hU : ∀ t, toMap σ t ∈ U
  · rw [extendByZero_apply_of_mem χ σ hU]
    exact h _ fun t => by
      rw [mem_preimage, toMap_restrictSimplex]
      exact hσ t
  · exact dif_neg hU

/-- The pull back of a cocycle from an open set. -/
theorem exists_extended_pullback_of_isOpen (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (q : C(U, Y)) {φ : singularCochain Y R (m + 1)}
    (hφ : singularCoboundary R Y R (m + 1) φ = 0) {C : Set Y} (hφC : IsVanishingOn φ Cᶜ)
    (hqK : ∀ x : U, q x ∈ C → (x : X) ∈ K) :
    ∃ τ : singularCochain X R (m + 1), singularCoboundary R X R (m + 1) τ = 0 ∧
      IsVanishingOn τ Kᶜ ∧
      singularCochainMap R R (m + 1) (subsetInclusion U) τ =
        singularCochainMap R R (m + 1) q φ := by
  set χ := singularCochainMap R R (m + 1) q φ with hχ
  have hχK : IsVanishingOn χ (Subtype.val ⁻¹' Kᶜ) :=
    (hφC.singularCochainMap R q).mono fun x hx h => hx (hqK x h)
  have h0 := isVanishingOn_extendByZero' hχK
  obtain ⟨τ, hτ, hτψ, hτ0⟩ := AlgebraicTopology.exists_cocycle_eq_on_small (R := R)
    (iUnion_interior_openPair hU hK hKU) (ψ := extendByZero U χ) fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ <;> rw [range_subset_iff] at hσV <;> subst hV
      · rw [singularCoboundary_extendByZero_apply χ hσV, hχ,
          ← singularCochainMap_singularCoboundary, hφ, map_zero]
        rfl
      · exact (h0.singularCoboundary R) σ hσV
  refine ⟨τ, hτ, hτ0 Kᶜ fun σ hσ _ => h0 σ hσ, funext fun σ => ?_⟩
  have h := hτψ (singularSimplexMap (m + 1) (subsetInclusion U) σ)
    ⟨U, mem_insert _ _, fun t => (toMap σ t).2⟩
  rw [extendByZero_singularSimplexMap] at h
  exact h

/-- A primitive from an open set. -/
theorem exists_extended_primitive_of_isOpen (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {τ : singularCochain X R (m + 1)} (hτ : singularCoboundary R X R (m + 1) τ = 0)
    (hτK : IsVanishingOn τ Kᶜ) {ζ : singularCochain U R m}
    (hζ : singularCoboundary R U R m ζ = singularCochainMap R R (m + 1) (subsetInclusion U) τ)
    (hζK : IsVanishingOn ζ (Subtype.val ⁻¹' Kᶜ)) :
    ∃ ζ' : singularCochain X R m, singularCoboundary R X R m ζ' = τ ∧ IsVanishingOn ζ' Kᶜ := by
  have h0 := isVanishingOn_extendByZero' hζK
  obtain ⟨-, -, h3⟩ := exists_small_cochain_operators (R := R) (A := R)
    (iUnion_interior_openPair hU hK hKU)
  obtain ⟨η, hη, hdη⟩ := h3 m (τ - singularCoboundary R X R m (extendByZero U ζ))
    (fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ <;> rw [range_subset_iff] at hσV
      · have hσU : ∀ t, toMap σ t ∈ U := fun t => hV ▸ hσV t
        rw [Pi.sub_apply, singularCoboundary_extendByZero_apply ζ hσU, hζ, sub_eq_zero]
        show τ σ = τ (singularSimplexMap (m + 1) (subsetInclusion U) (restrictSimplex σ hσU))
        rw [singularSimplexMap_restrictSimplex]
      · exact (hτK.sub (h0.singularCoboundary R)) σ fun t => (show V = Kᶜ from hV) ▸ hσV t)
    (by rw [map_sub, hτ, singularCoboundary_singularCoboundary, sub_zero])
  refine ⟨extendByZero U ζ + η, by rw [map_add, hdη, add_sub_cancel], h0.add fun σ hσ => ?_⟩
  exact hη σ ⟨Kᶜ, mem_insert_of_mem _ rfl, range_subset_iff.2 hσ⟩

variable {S : Type} [TopologicalSpace S] {b : C(S, X)}

/-- An embedding is a homeomorphism onto its range followed by the inclusion. -/
theorem exists_homeomorph_range (hb : Topology.IsEmbedding b) :
    ∃ f : S ≃ₜ range b, (subsetInclusion (range b)).comp (f : C(S, range b)) = b :=
  ⟨hb.toHomeomorph, rfl⟩

/-- **The pull back of a cocycle from an open part.** -/
theorem exists_extended_pullback (hb : Topology.IsOpenEmbedding b) (hK : IsClosed K)
    (hKb : K ⊆ range b) (q : C(S, Y)) {φ : singularCochain Y R (m + 1)}
    (hφ : singularCoboundary R Y R (m + 1) φ = 0) {C : Set Y} (hφC : IsVanishingOn φ Cᶜ)
    (hqK : ∀ x, q x ∈ C → b x ∈ K) :
    ∃ τ : singularCochain X R (m + 1), singularCoboundary R X R (m + 1) τ = 0 ∧
      IsVanishingOn τ Kᶜ ∧
      singularCochainMap R R (m + 1) b τ = singularCochainMap R R (m + 1) q φ := by
  obtain ⟨f, hf⟩ := exists_homeomorph_range hb.isEmbedding
  have hfx : ∀ x, (f x : X) = b x := fun x => congrArg (fun F => F x) hf
  obtain ⟨τ, hτ, hτK, h⟩ := exists_extended_pullback_of_isOpen hb.isOpen_range hK hKb
    (q.comp (f.symm : C(range b, S))) hφ hφC fun x hx => by
      have := hqK _ hx
      rwa [← hfx, ContinuousMap.coe_coe, f.apply_symm_apply] at this
  refine ⟨τ, hτ, hτK, ?_⟩
  conv_lhs => rw [← hf, singularCochainMap_comp, LinearMap.comp_apply, h]
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
  congr 2
  ext x
  simp

/-- **A primitive from an open part.** -/
theorem exists_extended_primitive (hb : Topology.IsOpenEmbedding b) (hK : IsClosed K)
    (hKb : K ⊆ range b) {τ : singularCochain X R (m + 1)}
    (hτ : singularCoboundary R X R (m + 1) τ = 0) (hτK : IsVanishingOn τ Kᶜ)
    {ζ : singularCochain S R m}
    (hζ : singularCoboundary R S R m ζ = singularCochainMap R R (m + 1) b τ)
    (hζK : IsVanishingOn ζ (b ⁻¹' Kᶜ)) :
    ∃ ζ' : singularCochain X R m, singularCoboundary R X R m ζ' = τ ∧ IsVanishingOn ζ' Kᶜ := by
  obtain ⟨f, hf⟩ := exists_homeomorph_range hb.isEmbedding
  have hfx : ∀ x, (f x : X) = b x := fun x => congrArg (fun F => F x) hf
  refine exists_extended_primitive_of_isOpen hb.isOpen_range hK hKb hτ hτK
    (ζ := singularCochainMap R R m (f.symm : C(range b, S)) ζ) ?_ ?_
  · rw [← singularCochainMap_singularCoboundary, hζ, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    congr 2
    ext x
    show b (f.symm x) = x
    rw [← hfx, f.apply_symm_apply]
  · refine (hζK.singularCochainMap R _).mono fun x hx => ?_
    show b (f.symm x) ∈ Kᶜ
    rw [← hfx, f.apply_symm_apply]
    exact hx

end FurtherTheory.RhoInvariant
