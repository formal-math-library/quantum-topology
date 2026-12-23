import Canon.Lemmas.ClassicalLanglands.Hypercohomology.TwoChart
import Canon.Lemmas.LanglandsSpectral.LS.ConeTwoTermHomology

/-!
# All cohomology of a two-term complex of sheaves

A complex `E ⟶ E'` in degrees `0`, `1` whose terms have one-step resolutions adapted to global
sections has as hypercohomology that of the three-term complex of sections
`Γ A → Γ B × Γ A' → Γ B'`; on two affine charts with quasi-coherent terms these are the sections
on the charts and on their intersection.

## Main results

* `LanglandsSpectral.nonempty_hypercohomology_equiv_cone`: the comparison in every degree.
* `LanglandsSpectral.nonempty_hypercohomology_zero_equiv`
* `LanglandsSpectral.nonempty_hypercohomology_one_equiv`
* `LanglandsSpectral.subsingleton_hypercohomology`: nothing outside degrees `0`, `1`, `2`.
* `LanglandsSpectral.splitsOnCover_resolution`: two charts give such resolutions.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry ClassicalLanglands

universe u

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : TopCat.{u}}
  {S T : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)}
  {P : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} k) X)}
  (hP : (globalSections k X).IsAcyclicClass P) (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
  (hS₂ : P S.X₂) (hS₃ : P S.X₃) (hT₂ : P T.X₂) (hT₃ : P T.X₃)

include hP hS hT hS₂ hS₃ hT₂ hT₃

/-- **Hypercohomology of a two-term complex is the cohomology of the cone of sections.** -/
theorem nonempty_hypercohomology_equiv_cone (n : ℤ) :
    Nonempty (((hypercohomology k X n).obj (doublePlus φ) : Type u) ≃ₗ[k]
      (twoTermCone (globalSections k X) φ).homology (n - 1)) := by
  obtain ⟨a, ha⟩ := ShortComplex.exists_quasiIso_double_shiftCone φ hS hT
  let Tot : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
    ⟨(CochainComplex.mappingCone (ShortComplex.twoTermMap φ))⟦(-1 : ℤ)⟧, -1, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i (hi : i < -1)
      exact (CochainComplex.mappingCone.isZero_X_iff (ShortComplex.twoTermMap φ) (i + -1)).2
        ⟨isZero_double_X _ _ _ (show i + -1 + 1 ≠ 0 by omega) (show i + -1 + 1 ≠ 1 by omega),
          isZero_double_X _ _ _ (show i + -1 ≠ 0 by omega) (show i + -1 ≠ 1 by omega)⟩⟩
  have := isIso_hypercohomology_map_of_quasiIso (k := k) n
    (ObjectProperty.homMk a : doublePlus φ ⟶ Tot) ha
  have hterm : ∀ (U : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)), P U.X₂ → P U.X₃ →
      ∀ i, P (U.twoTermComplex.X i) := fun U h₂ h₃ i => by
    by_cases h0 : i = 0
    · subst h0
      exact hP.of_iso U.twoTermXIso₀.symm h₂
    by_cases h1 : i = 1
    · subst h1
      exact hP.of_iso U.twoTermXIso₁.symm h₃
    exact hP.of_isZero (isZero_double_X _ _ i h0 h1)
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_isAcyclicClass hP Tot (fun i => hP.of_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (ShortComplex.twoTermMap φ) (i + -1)
      (i + -1 + 1) rfl).symm (hP.biprod (hterm S hS₂ hS₃ _) (hterm T hT₂ hT₃ _))) n
  let G := globalSections k X
  let j : (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Tot.obj).homology n) ≅
      (twoTermCone G φ).homology (n - 1) :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((G.mapCochainComplexShiftIso (-1)).app _) ≪≫
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-1 : ℤ) n (n - 1)
      (by omega)).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ (n - 1)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ G)
  exact ⟨(asIso ((hypercohomology k X n).map
    (ObjectProperty.homMk a : doublePlus φ ⟶ Tot)) ≪≫ e ≪≫ j).toLinearEquiv⟩

/-- **The zeroth cohomology**: the common kernel on sections. -/
theorem nonempty_hypercohomology_zero_equiv :
    Nonempty (((hypercohomology k X 0).obj (doublePlus φ) : Type u) ≃ₗ[k]
      LinearMap.ker (coneFirst (globalSections k X) φ)) := by
  obtain ⟨e⟩ := nonempty_hypercohomology_equiv_cone hP φ hS hT hS₂ hS₃ hT₂ hT₃ 0
  obtain ⟨e'⟩ := nonempty_cone_homology_negOne_equiv (globalSections k X) φ
  exact ⟨e.trans e'⟩

/-- **The first cohomology**: compatible pairs of sections modulo the image of sections. -/
theorem nonempty_hypercohomology_one_equiv :
    Nonempty (((hypercohomology k X 1).obj (doublePlus φ) : Type u) ≃ₗ[k]
      LinearMap.ker (coneSecond (globalSections k X) φ) ⧸
        (LinearMap.range (coneFirst (globalSections k X) φ)).comap
          (LinearMap.ker (coneSecond (globalSections k X) φ)).subtype) := by
  obtain ⟨e⟩ := nonempty_hypercohomology_equiv_cone hP φ hS hT hS₂ hS₃ hT₂ hT₃ 1
  obtain ⟨e'⟩ := nonempty_cone_homology_zero_equiv (globalSections k X) φ
  exact ⟨e.trans e'⟩

/-- **No cohomology outside degrees zero to two.** -/
theorem subsingleton_hypercohomology {n : ℤ} (hn : n < 0 ∨ 2 < n) :
    Subsingleton ((hypercohomology k X n).obj (doublePlus φ) : Type u) := by
  obtain ⟨e⟩ := nonempty_hypercohomology_equiv_cone hP φ hS hT hS₂ hS₃ hT₂ hT₃ n
  have := ModuleCat.subsingleton_of_isZero
    (isZero_cone_homology (globalSections k X) φ (n := n - 1) (by omega))
  exact e.toEquiv.subsingleton

end LanglandsSpectral

namespace LanglandsSpectral

open TopologicalSpace

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {U₀ U₁ : X.Opens}

/-- **Two affine charts give resolutions adapted to global sections**: the terms of the extensions
of a sheaf that splits on affine opens split on the cover. -/
theorem splitsOnCover_resolution (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    (hU : IsAffineOpen (U₀ ⊓ U₁)) (h : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)
    (hsep : ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    {F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat}
    (hF : SplitsOnAffines (𝟙 X) (TwoChart.underlying F)) :
    TwoChart.SplitsOnCover U₀ U₁ ((TwoChart.resolution U₀ U₁).obj F).X₂ ∧
      TwoChart.SplitsOnCover U₀ U₁ ((TwoChart.resolution U₀ U₁).obj F).X₃ :=
  ⟨(TwoChart.isAcyclicClass_splitsOnCover hU₀ hU₁ hU h).biprod
      (TwoChart.splitsOnCover_extend (.inl le_rfl) (fun U => hsep _ U hU₀) hF)
      (TwoChart.splitsOnCover_extend (.inr le_rfl) (fun U => hsep _ U hU₁) hF),
    TwoChart.splitsOnCover_extend (.inl inf_le_left) (fun U => hsep _ U hU) hF⟩

end LanglandsSpectral
