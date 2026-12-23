import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Adic functions and idempotents

The functions in `adicFunctions ℓ (Spec R)` depend only on the idempotents of `R`.

## Main results

* `bijective_adicFunctionsComp`: a ring homomorphism that is bijective on idempotents is bijective
  on adic functions.
-/

universe u

open TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  [TotallySeparatedSpace T] {i : C(Y, X)} (hi : ∀ s : Set X, IsClopen s → i ⁻¹' s = ∅ → s = ∅)

include hi

/-- If every non-empty open and closed set meets the image of `i`, then continuous functions to a
totally separated space are determined by their composition with `i`. -/
theorem injective_comp_of_isClopen : Function.Injective fun f : C(X, T) ↦ f.comp i := fun f g h ↦ by
  ext x
  by_contra hx
  obtain ⟨U, hU, hf, hg⟩ := exists_isClopen_of_totally_separated hx
  refine (hi (f ⁻¹' U ∩ g ⁻¹' Uᶜ) ((hU.preimage f.continuous).inter
    (hU.compl.preimage g.continuous)) (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_)).le ⟨hf, hg⟩
  exact hy.2 (by simpa using (DFunLike.congr_fun h y).symm ▸ hy.1)

/-- If moreover the open and closed sets of `Y` are the inverse images of those of `X`, then every
continuous function from `Y` to a zero-dimensional space comes from `X`. -/
theorem surjective_comp_of_isClopen [CompactSpace Y]
    (hT : IsTopologicalBasis {s : Set T | IsClopen s})
    (hi' : ∀ s : Set Y, IsClopen s → ∃ t, IsClopen t ∧ i ⁻¹' t = s) :
    Function.Surjective fun f : C(X, T) ↦ f.comp i := fun f ↦ by
  choose! C hC hCi using fun U (hU : IsClopen U) ↦ hi' _ (hU.preimage f.continuous)
  have h (x : X) : ∃ t, ∀ U, IsClopen U → t ∈ U → x ∈ C U := by
    by_contra! h
    choose U hU hU' hx using h
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ f ⁻¹' U t)
      (fun t ↦ (hU t).isOpen.preimage f.continuous) fun y _ ↦ Set.mem_iUnion.2 ⟨f y, hU' _⟩
    refine (hi (⋃ t ∈ s, C (U t))ᶜ (s.finite_toSet.isClopen_biUnion fun t _ ↦ hC _ (hU t)).compl
      (Set.eq_empty_of_forall_notMem fun y hy ↦ hy ?_)).subset (by simpa using fun t _ ↦ hx t :
        x ∈ _)
    obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y))
    exact Set.mem_iUnion₂.2 ⟨t, ht, (hCi _ (hU t)).ge hy⟩
  choose F hF using h
  have hFC (U) (hU : IsClopen U) : F ⁻¹' U = C U := by
    refine Set.Subset.antisymm (fun x hx ↦ hF x U hU hx) fun x hx ↦ by_contra fun h ↦ ?_
    refine (hi (C U ∩ C Uᶜ) ((hC _ hU).inter (hC _ hU.compl)) ?_).le ⟨hx, hF x _ hU.compl h⟩
    rw [Set.preimage_inter, hCi _ hU, hCi _ hU.compl, Set.preimage_compl, Set.inter_compl_self]
  refine ⟨⟨F, hT.continuous_iff.2 fun U hU ↦ (hFC U hU).symm ▸ (hC _ hU).isOpen⟩, ?_⟩
  ext y
  by_contra hy
  obtain ⟨U, hU, h₁, h₂⟩ := exists_isClopen_of_totally_separated hy
  exact h₂ ((hCi _ hU).le (hF _ U hU h₁))

end

section

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- On a compact space a function in `adicFunctions` has its values in a finite extension of
`ℚ_ℓ`. -/
theorem exists_finiteDimensional_forall_mem {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : C(Y, PadicAlgCl ℓ)} (hf : f ∈ adicFunctions ℓ Y) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧ ∀ y, f y ∈ E := by
  choose E hE h using hf
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ {y | f y ∈ E x}) fun x _ ↦ h x
  refine ⟨⨆ x ∈ t, E x, IntermediateField.finiteDimensional_iSup_of_finset, fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact le_iSup₂ (f := fun x (_ : x ∈ t) ↦ E x) x hx hy

open AlgebraicGeometry CategoryTheory in
/-- The composition with an isomorphism of schemes is bijective on functions. -/
theorem bijective_adicFunctionsComp_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (adicFunctionsComp.{u + 1} ℓ f.base.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨adicFunctionsComp ℓ (inv f).base.hom, fun s ↦ ?_,
    fun s ↦ ?_⟩
  · exact congrArg (fun g : Y ⟶ Y ↦ adicFunctionsComp ℓ g.base.hom s) (IsIso.inv_hom_id f)
  · exact congrArg (fun g : X ⟶ X ↦ adicFunctionsComp ℓ g.base.hom s) (IsIso.hom_inv_id f)

/-- A continuous map from a compact space that is bijective on open and closed sets is bijective on
adic functions. -/
theorem bijective_adicFunctionsComp_of_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {i : C(Y, X)}
    (hi : ∀ s : Set X, IsClopen s → i ⁻¹' s = ∅ → s = ∅)
    (hi' : ∀ s : Set Y, IsClopen s → ∃ t, IsClopen t ∧ i ⁻¹' t = s) :
    Function.Bijective (adicFunctionsComp.{u} ℓ i) := by
  have hT : IsTopologicalBasis {s : Set (PadicAlgCl ℓ) | IsClopen s} :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ hs.isOpen) fun x s hx hs ↦ by
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hs x hx
      exact ⟨_, IsUltrametricDist.isClopen_ball x r, Metric.mem_ball_self hr, h⟩
  refine ⟨fun f g h ↦ ULift.down_injective (Subtype.ext (injective_comp_of_isClopen hi
    congr(($h).down.1))), fun f ↦ ?_⟩
  obtain ⟨E, hE, hf⟩ := exists_finiteDimensional_forall_mem ℓ f.down.2
  obtain ⟨g, hg⟩ := surjective_comp_of_isClopen hi hT hi' f.down.1
  refine ⟨⟨g, fun x ↦ ⟨E, hE, .of_forall fun x ↦ ?_⟩⟩, ULift.down_injective (Subtype.ext hg)⟩
  by_contra hx
  have hE' : IsClosed (E : Set (PadicAlgCl ℓ)) :=
    E.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨U, hU, hxU, hUE⟩ := hT.mem_nhds_iff.1 (hE'.isOpen_compl.mem_nhds hx)
  refine (hi (g ⁻¹' U) (IsClopen.preimage hU g.continuous)
    (Set.eq_empty_of_forall_notMem fun y hy ↦ hUE hy ?_)).subset hxU
  exact (DFunLike.congr_fun hg y).symm ▸ hf y

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  (h : ∀ e, IsIdempotentElem e → φ e = 0 → e = 0)
  (h' : ∀ e, IsIdempotentElem e → ∃ e', IsIdempotentElem e' ∧ φ e' = e)

include h h'

omit [Fact ℓ.Prime] in
/-- A ring homomorphism that is bijective on idempotents is bijective on open and closed sets. -/
theorem comap_preimage_isClopen :
    (∀ s, IsClopen s → PrimeSpectrum.comap φ ⁻¹' s = ∅ → s = ∅) ∧
      ∀ s, IsClopen s → ∃ t, IsClopen t ∧ PrimeSpectrum.comap φ ⁻¹' t = s := by
  refine ⟨fun s hs hs' ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rw [h e he (eq_of_isNilpotent_sub_of_isIdempotentElem (he.map φ) .zero (by
      rw [sub_zero, ← PrimeSpectrum.basicOpen_eq_bot_iff]
      exact TopologicalSpace.Opens.ext hs')), PrimeSpectrum.basicOpen_zero]
    rfl
  · obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    obtain ⟨e', he', rfl⟩ := h' e he
    exact ⟨_, PrimeSpectrum.isClopen_iff.2 ⟨e', he', rfl⟩, rfl⟩

open AlgebraicGeometry in
/-- A ring homomorphism that is bijective on idempotents is bijective on adic functions. -/
theorem bijective_adicFunctionsComp :
    Function.Bijective (adicFunctionsComp.{u + 1} ℓ (Spec.map (CommRingCat.ofHom φ)).base.hom) :=
  bijective_adicFunctionsComp_of_isClopen ℓ (comap_preimage_isClopen φ h h').1
    (comap_preimage_isClopen φ h h').2

end

end ComparisonTheorems.GeometricCanonicalBasis
