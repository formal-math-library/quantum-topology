import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Morphisms along which points lift

If all points of `Y` with values in fields lift along `τ : X ⟶ Y`, then every closed subset of `Y`
has a nonempty open part that is isomorphic to an open part of a closed subscheme of `X`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Scheme IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y : Scheme.{u}}

/-- A nonempty noetherian scheme has a nonempty irreducible open subscheme. -/
theorem exists_isIrreducible_opens [NoetherianSpace X] [Nonempty X] :
    ∃ U : X.Opens, IrreducibleSpace U := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨o, ho, hne, hle⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
    (irreducibleComponent_mem_irreducibleComponents x)
  exact ⟨⟨o, ho⟩, Subtype.irreducibleSpace (s := o)
    ⟨hne, isIrreducible_irreducibleComponent.2.open_subset ho hle⟩⟩

/-- Let all points of `Y` with values in fields lift along `τ : X ⟶ Y`. For every nonempty closed
subset `T` of `Y` there are a smaller closed subset `T'` and a closed subscheme `W` of `X` such that
`τ` embeds `W` over the complement of `T'` as a closed subscheme that contains the points of `T`. -/
theorem exists_isClosedImmersion_restrict [NoetherianSpace Y] (τ : X ⟶ Y) [IsSeparated τ]
    [LocallyOfFiniteType τ] (h : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ Y), ∃ x, x ≫ τ = y)
    {T : Closeds Y} (hT : T ≠ ⊥) : ∃ T' < T, ∃ (W : Scheme.{u}) (w : W ⟶ X), IsClosedImmersion w ∧
      IsClosedImmersion ((w ≫ τ) ∣_ T'.compl) ∧
        ∀ y : T'.compl, y.1 ∈ T → y ∈ Set.range ((w ≫ τ) ∣_ T'.compl) := by
  let Y₁ := (vanishingIdeal T).subscheme
  let y₁ : Y₁ ⟶ Y := (vanishingIdeal T).subschemeι
  have hy₁ : Set.range y₁ = T := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
  have : Nonempty Y₁ := by
    rw [← Set.range_nonempty_iff_nonempty (f := y₁), hy₁]
    exact Set.nonempty_iff_ne_empty.2 fun h => hT (SetLike.coe_injective h)
  have : NoetherianSpace Y₁ := y₁.isClosedEmbedding.isInducing.noetherianSpace
  obtain ⟨U, hU⟩ := exists_isIrreducible_opens (X := Y₁)
  have hU' : IrreducibleSpace U.toScheme := hU
  have : IsIntegral U := isIntegral_of_irreducibleSpace_of_isReduced U
  obtain ⟨x, hx⟩ := h U.toScheme.functionField
    (U.toScheme.fromSpecStalk (genericPoint U.toScheme) ≫ U.ι ≫ y₁)
  obtain ⟨V, hV, s, -, hs⟩ := spread_out_of_isGermInjective' (U.ι ≫ y₁) τ x hx
  let v : V.toScheme ⟶ Y₁ := V.ι ≫ U.ι
  let T' : Closeds Y := ⟨y₁ '' (Set.range v)ᶜ,
    y₁.isClosedEmbedding.isClosedMap _ v.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  have hT' (z : Y₁) : y₁ z ∈ T' ↔ z ∉ Set.range v := y₁.isClosedEmbedding.injective.mem_set_image
  let O : Y.Opens := T'.compl
  have hO : y₁ ⁻¹ᵁ O.ι.opensRange = v.opensRange := Opens.ext (Set.ext fun z => by
    rw [Opens.opensRange_ι]
    exact (not_congr (hT' z)).trans not_not)
  obtain ⟨c, hc⟩ : ∃ c : V.toScheme ⟶ O, v ≫ y₁ = c ≫ O.ι :=
    ⟨IsOpenImmersion.lift O.ι (v ≫ y₁) (by
      rintro _ ⟨z, rfl⟩
      rw [Opens.range_ι]
      exact fun h => (hT' _).1 h ⟨z, rfl⟩), (IsOpenImmersion.lift_fac _ _ _).symm⟩
  have : IsClosedImmersion c := MorphismProperty.of_isPullback
    (IsOpenImmersion.isPullback c v O.ι y₁ hc hO).flip inferInstance
  let Z : Closeds X := .closure (Set.range s)
  let w := (vanishingIdeal Z).subschemeι
  obtain ⟨g₀, hg₀⟩ := exists_lift_vanishingIdeal s Z fun z => subset_closure ⟨z, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V.toScheme ⟶ (w ≫ τ) ⁻¹ᵁ O, g ≫ ((w ≫ τ) ⁻¹ᵁ O).ι = g₀ :=
    ⟨IsOpenImmersion.lift _ g₀ (by
      rintro _ ⟨z, rfl⟩
      rw [Opens.range_ι]
      change (w ≫ τ) (g₀ z) ∈ O
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, hg₀, hs, ← Category.assoc, hc]
      exact (c z).2), IsOpenImmersion.lift_fac _ _ _⟩
  have hgc : g ≫ (w ≫ τ) ∣_ O = c := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hg,
      ← Category.assoc, hg₀, hs, ← hc, Category.assoc]
  have : IsClosedImmersion g := by
    have : IsClosedImmersion (g ≫ (w ≫ τ) ∣_ O) := hgc ▸ inferInstance
    exact .of_comp g ((w ≫ τ) ∣_ O)
  have : Surjective g := by
    have hd : Dense (Set.range g₀) := fun z => by
      rw [w.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
      have : (w ∘ g₀ : _ → X) = s := funext fun z => by
        rw [Function.comp_apply, ← Scheme.Hom.comp_apply, hg₀]
      rw [this]
      have : w z ∈ Set.range w := ⟨z, rfl⟩
      rwa [range_subschemeι, coe_support_vanishingIdeal] at this
    have hr : Set.range g = ((w ≫ τ) ⁻¹ᵁ O).ι ⁻¹' Set.range g₀ := by
      rw [← hg]
      ext z
      exact ⟨fun ⟨p, hp⟩ => ⟨p, by rw [Scheme.Hom.comp_apply, hp]⟩, fun ⟨p, hp⟩ => ⟨p,
        ((w ≫ τ) ⁻¹ᵁ O).ι.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ _ _).symm.trans hp)⟩⟩
    refine ⟨Set.range_eq_univ.1 ?_⟩
    rw [← g.isClosedEmbedding.isClosed_range.closure_eq, hr]
    exact (hd.preimage ((w ≫ τ) ⁻¹ᵁ O).ι.isOpenEmbedding.isOpenMap).closure_eq
  have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  have hc' : (w ≫ τ) ∣_ O = inv g ≫ c := by rw [← hgc, IsIso.inv_hom_id_assoc]
  refine ⟨T', lt_of_le_not_ge ?_ fun h => ?_, _, w, inferInstance, ?_, fun y hy => ?_⟩
  · exact (Set.image_subset_range _ _).trans hy₁.le
  · exact (hT' (v ⟨_, hV⟩)).1 (h (hy₁.le ⟨_, rfl⟩)) ⟨_, rfl⟩
  · change IsClosedImmersion ((w ≫ τ) ∣_ O)
    rw [hc']
    infer_instance
  · obtain ⟨z, hz⟩ := hy₁.ge hy
    obtain ⟨p, rfl⟩ : z ∈ Set.range v := by
      by_contra h
      exact y.2 (hz ▸ (hT' z).2 h)
    refine ⟨g p, O.ι.isOpenEmbedding.injective ?_⟩
    change ((w ≫ τ) ∣_ O ≫ O.ι) (g p) = y.1
    rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, hgc, hc]

end ComparisonTheorems.GeometricCanonicalBasis
