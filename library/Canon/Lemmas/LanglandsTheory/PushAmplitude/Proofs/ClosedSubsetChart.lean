import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.QuasiFiniteChart
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# A quasi-finite chart on every closed subset

On a locally Noetherian scheme whose fibres over a base have dimension at most `r`, every
non-empty closed subset has a non-empty open piece that is an affine integral subscheme with a
quasi-finite map to `r`-dimensional affine space over the base.

See more: Stacks Project, Tag 02NX.

## Main results

* `LanglandsTheory.exists_isOpen_isIntegral`
* `LanglandsTheory.exists_chart_of_isClosed`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

noncomputable section

namespace LanglandsTheory

/-- A non-empty reduced locally Noetherian scheme has a non-empty integral open subscheme. -/
theorem exists_isOpen_isIntegral (X : Scheme.{u}) [IsReduced X] [IsLocallyNoetherian X]
    [Nonempty X] : ∃ O : X.Opens, IsIntegral O.toScheme := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  have : IsAffine W.toScheme := hW
  have : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  have : AlgebraicGeometry.IsNoetherian W.toScheme := {}
  have hfin : (irreducibleComponents W.toScheme).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  let x' : W.toScheme := ⟨x, hxW⟩
  let K := irreducibleComponent x'
  have hK : K ∈ irreducibleComponents W.toScheme :=
    irreducibleComponent_mem_irreducibleComponents x'
  let O' : W.toScheme.Opens := ⟨(⋃₀ (irreducibleComponents W.toScheme \ {K}))ᶜ, by
    refine IsClosed.isOpen_compl (self := ?_)
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion (hfin.subset Set.sdiff_subset) fun C hC =>
      isClosed_of_mem_irreducibleComponents C hC.1⟩
  have hOK : (O' : Set W.toScheme) ⊆ K := fun y hy => by
    by_contra hyK
    exact hy ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
      fun h : irreducibleComponent y = K => hyK (h ▸ mem_irreducibleComponent)⟩,
      mem_irreducibleComponent⟩
  have hne : (O' : Set W.toScheme).Nonempty := by
    obtain ⟨y, hyK, hy⟩ := Set.not_subset.1 (show ¬ K ⊆ ⋃₀ (irreducibleComponents W.toScheme \ {K})
      from fun h => by
        obtain ⟨C, hC, hKC⟩ := isIrreducible_iff_sUnion_isClosed.1
          isIrreducible_irreducibleComponent (hfin.subset Set.sdiff_subset).toFinset
          (fun C hC => isClosed_of_mem_irreducibleComponents C
            ((Set.Finite.mem_toFinset _).1 hC).1) (by rwa [Set.Finite.coe_toFinset])
        rw [Set.Finite.mem_toFinset] at hC
        exact hC.2 (hC.1.1 |> fun hCi => (hK.2 hCi hKC).antisymm hKC))
    exact ⟨y, hy⟩
  let O : X.Opens := W.ι ''ᵁ O'
  have : IrreducibleSpace O'.toScheme := by
    have hirr : IsIrreducible (O' : Set W.toScheme) :=
      ⟨hne, isIrreducible_irreducibleComponent.isPreirreducible.open_subset O'.2 hOK⟩
    exact Subtype.irreducibleSpace hirr
  have : IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
  have : IsReduced O'.toScheme := isReduced_of_isOpenImmersion O'.ι
  have : IsIntegral O'.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : Nonempty O.toScheme := ⟨(W.ι.isoImage O').hom hne.to_subtype.some⟩
  exact ⟨O, isIntegral_of_isOpenImmersion (W.ι.isoImage O').inv⟩

/-- **A quasi-finite chart on a closed subset**: if the fibres of a map from a locally Noetherian
scheme have dimension at most `r`, every non-empty closed subset has a non-empty relatively open
piece, the range of an immersion of an affine integral scheme, with a quasi-finite map to
`r`-dimensional affine space over the target. -/
theorem exists_chart_of_isClosed {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Y)
    [LocallyOfFiniteType f] {r : ℕ} (h : ∀ y, topologicalKrullDim (f ⁻¹' {y}) ≤ r)
    {Z : Set X} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ (U : Scheme.{u}) (i : U ⟶ X) (ψ : U ⟶ 𝔸(ULift.{u} (Fin r); Y)),
      IsAffine U ∧ IsIntegral U ∧ IsImmersion i ∧ Set.range i ⊆ Z ∧
        IsOpen ((Subtype.val : Z → X) ⁻¹' Set.range i) ∧ LocallyQuasiFinite ψ ∧
        ψ ≫ 𝔸(ULift.{u} (Fin r); Y) ↘ Y = i ≫ f := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩
  have hrange : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : Nonempty I.subscheme := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨w, -⟩ := hrange.ge hz
    exact ⟨w⟩
  obtain ⟨O, hO⟩ := exists_isOpen_isIntegral I.subscheme
  let j : O.toScheme ⟶ X := O.ι ≫ I.subschemeι
  have hdim : topologicalKrullDim ((j ≫ f) ⁻¹' {(j ≫ f) (genericPoint O.toScheme)}) ≤ r := by
    refine le_trans ?_ (h ((j ≫ f) (genericPoint O.toScheme)))
    refine IsInducing.topologicalKrullDim_le (f := fun p => ⟨j p.1, p.2⟩) ?_
    exact .of_comp (g := Subtype.val) ((j.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (j.isEmbedding.isInducing.comp .subtypeVal)
  obtain ⟨U, hU, hUne, ψ, hψ, hw⟩ := exists_locallyQuasiFinite_affineSpace (j ≫ f) hdim
  have : Nonempty U.toScheme := hUne.to_subtype
  refine ⟨U.toScheme, U.ι ≫ j, ψ, hU, isIntegral_of_isOpenImmersion U.ι, inferInstance, ?_, ?_,
    hψ, by simp [hw, j]⟩
  · rw [← hrange]
    rintro _ ⟨u, rfl⟩
    exact ⟨O.ι (U.ι u), rfl⟩
  · let e : I.subscheme → Z := fun w => ⟨I.subschemeι w, hrange.le ⟨w, rfl⟩⟩
    have he : IsHomeomorph e := isHomeomorph_iff_isEmbedding_surjective.2
      ⟨I.subschemeι.isEmbedding.codRestrict Z fun w => hrange.le ⟨w, rfl⟩, fun z => by
        obtain ⟨w, hw⟩ := hrange.ge z.2
        exact ⟨w, Subtype.ext hw⟩⟩
    have hset : (Subtype.val : Z → X) ⁻¹' Set.range (U.ι ≫ j) =
        e '' Set.range (U.ι ≫ O.ι) := by
      ext z
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨_, ⟨u, rfl⟩, Subtype.ext hu⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
    rw [hset]
    exact he.isOpenMap _ (U.ι ≫ O.ι).isOpenEmbedding.isOpen_range

end LanglandsTheory

end
