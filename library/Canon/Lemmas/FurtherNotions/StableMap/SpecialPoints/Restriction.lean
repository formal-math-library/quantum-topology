/-
Automorphisms of maps from nodal curves, restricted to the components.
-/
import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ComponentPoints
import Canon.Lemmas.StatementNotions.GromovWitten.ContractedComponents

/-!
# Restriction of automorphisms to the components

The automorphisms of a map from a nodal curve to the projective line permute the finitely many
components and are determined by their restrictions to them. There are finitely many on a component
where the map is not constant.

## Main results

* `FurtherNotions.StableMap.finite_automorphisms_of_not_subsingleton`: finitely many automorphisms of a
  component that is not contracted.
* `FurtherNotions.StableMap.finite_automorphisms_of_components`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Scheme IdealSheafData
open GromovWitten StatementNotions.GromovWitten ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace FurtherNotions.StableMap

variable {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left)

/-- A curve has finitely many automorphisms over the projective line if its map to the line is not
constant. -/
theorem finite_automorphisms_of_not_subsingleton [IsProper (φ ≫ (projectiveLine ℂ).hom)]
    [IsIntegral C] (hdim : topologicalKrullDim C ≤ 1) (hφ : ¬(Set.range φ).Subsingleton) :
    {e : C ≅ C | e.hom ≫ φ = φ}.Finite := by
  let f := φ ≫ (projectiveLine ℂ).hom
  have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have hξ : φ (genericPoint C) = η := by
    by_contra h
    have hcl := isClosed_singleton_of_ne hη h
    have h1 (x : C) : φ x = φ (genericPoint C) :=
      (genericPoint_specializes x).mem_closed (hcl.preimage φ.continuous) rfl
    refine hφ ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [h1 x, h1 y]
  obtain ⟨h, -, hηV, haff, ⟨-, hfin⟩, -⟩ := exists_free_chart φ hdim hη
  have := IsLocallyNoetherian.component_noetherian ⟨_, haff⟩
  exact Set.finite_coe_iff.1 (finite_automorphisms φ haff hfin
    ((φ ⁻¹ᵁ _).isOpen.dense ⟨genericPoint C, show φ _ ∈ _ from hξ.symm ▸ hηV⟩))

/-- **A map from a nodal curve has finitely many automorphisms** if each component on which it is
constant has finitely many ones that preserve the set of points on other components. -/
theorem finite_automorphisms_of_components [IsProper (φ ≫ (projectiveLine ℂ).hom)]
    (hp : ∀ x, HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x)
    (h : ∀ (E : Scheme.{0}) [IsIntegral E] (i : E ⟶ C) [IsClosedImmersion i],
      Set.range i ∈ irreducibleComponents C → (φ '' Set.range i).Subsingleton →
      {e : E ≅ E | e.hom ≫ i ≫ φ ≫ (projectiveLine ℂ).hom = i ≫ φ ≫ (projectiveLine ℂ).hom ∧
        ∀ y ∈ specialPoints i, e.hom y ∈ specialPoints i}.Finite) :
    Finite {e : C ≅ C // e.hom ≫ φ = φ} := by
  have := isReduced_of_hasAxesChart hp
  have := noetherianSpace_of_isProper (φ ≫ (projectiveLine ℂ).hom)
  have : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents
  let I (Z : irreducibleComponents C) : Closeds C :=
    ⟨Z, isClosed_of_mem_irreducibleComponents _ Z.2⟩
  let i (Z : irreducibleComponents C) := (vanishingIdeal (I Z)).subschemeι
  have hi (Z) : Set.range (i Z) = Z := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have hint (Z) : IsIntegral (vanishingIdeal (I Z)).subscheme := by
    have : IrreducibleSpace (Set.range (i Z)) := hi Z ▸ Subtype.irreducibleSpace Z.2.1
    have : Nonempty (vanishingIdeal (I Z)).subscheme :=
      (i Z).isEmbedding.toHomeomorph.surjective.nonempty
    have : IrreducibleSpace (vanishingIdeal (I Z)).subscheme :=
      (i Z).isEmbedding.toHomeomorph.isOpenEmbedding.irreducibleSpace
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  let A (Z) := {w : (vanishingIdeal (I Z)).subscheme ≅ (vanishingIdeal (I Z)).subscheme |
    w.hom ≫ i Z ≫ φ = i Z ≫ φ ∧ ∀ y ∈ specialPoints (i Z), w.hom y ∈ specialPoints (i Z)}
  have hA (Z) : Finite (A Z) := by
    by_cases hφ : (φ '' Set.range (i Z)).Subsingleton
    · refine Set.finite_coe_iff.2 ((h _ (i Z) ((hi Z).symm ▸ Z.2) hφ).subset fun w hw => ⟨?_, hw.2⟩)
      simpa only [Category.assoc] using congrArg (· ≫ (projectiveLine ℂ).hom) hw.1
    · have : IsProper ((i Z ≫ φ) ≫ (projectiveLine ℂ).hom) := by
        rw [Category.assoc]
        infer_instance
      have hdim := topologicalKrullDim_le_of_isClosedImmersion (i Z) hp
      refine Set.finite_coe_iff.2 ((finite_automorphisms_of_not_subsingleton (i Z ≫ φ) hdim
        fun h => hφ ?_).subset fun w hw => hw.1)
      rwa [← Set.range_comp]
  -- automorphisms that preserve each component
  let K := {u : C ≅ C | u.hom ≫ φ = φ ∧ ∀ Z : irreducibleComponents C, u.hom ⁻¹' Z = Z}
  have hres (u : K) (Z) : ∃ w : A Z, w.1.hom ≫ i Z = i Z ≫ u.1.hom := by
    have hu (Z : irreducibleComponents C) (x : C) : u.1.hom x ∈ Z.1 ↔ x ∈ Z.1 :=
      Set.ext_iff.1 (u.2.2 Z) x
    have hmem (y) : i Z y ∈ Z.1 := hi Z ▸ ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := exists_lift_vanishingIdeal (i Z ≫ u.1.hom) (I Z) fun y =>
      (hu Z _).2 (hmem y)
    obtain ⟨g', hg'⟩ := exists_lift_vanishingIdeal (i Z ≫ u.1.inv) (I Z) fun y =>
      (hu Z _).1 (by simpa using hmem y)
    refine ⟨⟨⟨g, g', (cancel_mono (i Z)).1 ?_, (cancel_mono (i Z)).1 ?_⟩, ?_, ?_⟩, hg⟩
    · rw [Category.assoc, hg', reassoc_of% hg, u.1.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hg, reassoc_of% hg', u.1.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [reassoc_of% hg, u.2.1]
    · rintro y ⟨Z', hZ', hne, hy⟩
      refine ⟨Z', hZ', hne, ?_⟩
      rw [← Scheme.Hom.comp_apply, hg]
      exact (hu ⟨Z', hZ'⟩ _).2 hy
  have hK : Finite K := by
    choose w hw using hres
    refine Finite.of_injective w fun u u' huu => Subtype.ext (Iso.ext ?_)
    refine ext_of_apply_eq (φ ≫ (projectiveLine ℂ).hom) Set.univ isClosed_univ.isLocallyClosed
      dense_univ (fun x _ _ => ?_) (by rw [reassoc_of% u.2.1, reassoc_of% u'.2.1])
    obtain ⟨y, hy⟩ : x ∈ Set.range (i ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩) :=
      hi _ ▸ mem_irreducibleComponent
    rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hw, ← hw, huu]
  let σ (e : {e : C ≅ C // e.hom ≫ φ = φ}) (Z : irreducibleComponents C) :
      irreducibleComponents C :=
    ⟨e.1.hom ⁻¹' Z, preimage_mem_irreducibleComponents Z.2 e.1.hom.isOpenEmbedding (by
      simpa [e.1.hom.surjective.range_eq] using Z.2.1.nonempty)⟩
  refine Set.finite_univ_iff.1 (.of_finite_fibers σ (Set.toFinite _) fun s hs => ?_)
  obtain ⟨e₀, -, rfl⟩ := hs
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun e => (⟨e₀.1.symm ≪≫ e.1.1, ?_, fun Z => ?_⟩ : K)) fun e e' h => ?_)
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.1.2, Iso.inv_comp_eq, e₀.2]
  · have he : e.1.1.hom ⁻¹' Z = e₀.1.hom ⁻¹' Z := congrArg Subtype.val (congrFun e.2.2 Z)
    ext x
    have h := Set.ext_iff.1 he (e₀.1.inv x)
    simpa using h
  · exact Subtype.ext (Subtype.ext (Iso.ext
      ((cancel_epi e₀.1.inv).1 (congrArg (fun u : K => u.1.hom) h))))

end FurtherNotions.StableMap
