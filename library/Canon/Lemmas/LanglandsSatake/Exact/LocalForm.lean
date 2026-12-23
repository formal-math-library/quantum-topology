import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageImmersion
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Exact.HomologyOfExact
import Canon.Lemmas.LanglandsSatake.Exact.SupportedClosed
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle

/-!
# The local form of the cohomology of a direct image

Let `π : S ⟶ T`, an open `W` of `T`, closed immersions `γ : S₀ ⟶ π⁻¹W` and `ι : T₀ ⟶ W` and
`h : S₀ ⟶ T₀` with `π γ = ι h`, and let `M` be supported on the image of `γ` over `W`. Then
`π_* M` is `ι_* h_* γ^! M` over `W`. For any `γ`, if `M` is `γ_* N` over `W` then `π_* M` is
`ι_* h_* N` there and, restriction and `ι_*` being exact, each cohomology module of `π_* M` is the
image under `ι_*` of that of `h_* N`. With `γ = κ × 1` for a local
section of the torsor of loops and `h` the action of the jets this computes the twisted exterior
product locally.

## Main results

* `LanglandsSatake.nonempty_restrict_homology_iso_of_localForm`
* `LanglandsSatake.nonempty_restrict_push_iso`
* `LanglandsSatake.nonempty_restrict_push_iso_of_iso`
* `LanglandsSatake.nonempty_restrict_homology_push_iso`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] in
/-- Zero modules on a variety are holonomic. -/
theorem isHolonomicDModule_of_isZero (X : SmoothVariety k)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hY : IsZero Y) :
    IsHolonomicDModule Y := by
  have := X.property.1
  have h := (holonomicComplexes X.obj).prop_of_isZero
    (isZero_zero (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))))
  exact IsHolonomicDModule.prop_of_iso
    (((homologyFunctor _ 0).map_isZero (isZero_zero _)).iso hY) (h.2 0)

omit [IsAlgClosed k] in
/-- The direct image of a holonomic module along a closed immersion is in degree zero. -/
theorem isGE_isLE_directImage_closedImmersion {X Y : SmoothVariety k} (g : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom g)] {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) :
    ((directImage g.hom).obj ((singleFunctor _ 0).obj M)).IsGE 0 ∧
      ((directImage g.hom).obj ((singleFunctor _ 0).obj M)).IsLE 0 := by
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  obtain ⟨e⟩ := nonempty_iso_directImage_singleFunctor (hasTransferCharts g.hom) hM.1.1
  exact ⟨TStructure.t.isGE_of_iso e.symm 0, TStructure.t.isLE_of_iso e.symm 0⟩

omit [IsAlgClosed k] in
/-- The restriction of a module to an open is in degree zero. -/
theorem isGE_isLE_shriekPullback_openInclusion (X : SmoothVariety k) (W : X.obj.left.Opens)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :
    ((shriekPullback (openInclusion X W).hom).obj ((singleFunctor _ 0).obj M)).IsGE 0 ∧
      ((shriekPullback (openInclusion X W).hom).obj ((singleFunctor _ 0).obj M)).IsLE 0 := by
  have := X.property.1
  have := (restrictOpen X W).property.1
  have := (restrictOpen X W).property.2.2
  have : SmoothOfRelativeDimension 0 (openInclusion X W).hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 W.ι)
  let e := (shriekPullbackSmoothIso (openInclusion X W).hom 0 ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _).app
      ((singleFunctor _ 0).obj M) ≪≫
    (derivedInverseImageSingleIso (openInclusion X W).hom 0).app M
  have : ((singleFunctor _ 0).obj ((transferBimodule (openInclusion X W).hom).sheafTensorOnSheaves.obj M)).IsGE 0 :=
    inferInstance
  exact ⟨@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm 0 this,
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm 0
      (inferInstanceAs (((singleFunctor _ 0).obj
        ((transferBimodule (openInclusion X W).hom).sheafTensorOnSheaves.obj M)).IsLE 0))⟩

omit [IsAlgClosed k] in
/-- **The cohomology of a local form.** If over `W` a holonomic complex is `ι_* N`, then so is each
of its cohomology modules with that of `N`. -/
theorem nonempty_restrict_homology_iso_of_localForm {P : HolonomicPreservation.{w} k}
    {T T₀ : SmoothVariety k} (W : T.obj.left.Opens) (ι : T₀ ⟶ restrictOpen T W)
    [IsClosedImmersion (toSchemeHom ι)] (A : Hol.{w} T) (B : Hol.{w} T₀)
    (e : (P.holPull (openInclusion T W)).obj A ≅ (P.holPush ι).obj B) (n : ℤ) :
    Nonempty ((shriekPullback (openInclusion T W).hom).obj ((singleFunctor _ 0).obj
        ((homologyFunctor _ n).obj A.obj)) ≅
      (directImage ι.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj B.obj))) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hA⟩ := A.property
  obtain ⟨⟨⟨a', ha'⟩, b', hb'⟩, hB⟩ := B.property
  obtain ⟨eA⟩ := nonempty_homology_obj_iso (shriekPullback (openInclusion T W).hom)
    (S := IsHolonomicDModule)
    (fun Y _ => (isGE_isLE_shriekPullback_openInclusion T W Y).1)
    (fun Y _ => (isGE_isLE_shriekPullback_openInclusion T W Y).2)
    (fun Y hY => isHolonomicDModule_of_isZero T hY) ha hb hA n
  obtain ⟨eB⟩ := nonempty_homology_obj_iso (directImage ι.hom) (S := IsHolonomicDModule)
    (fun Y hY => (isGE_isLE_directImage_closedImmersion ι hY).1)
    (fun Y hY => (isGE_isLE_directImage_closedImmersion ι hY).2)
    (fun Y hY => isHolonomicDModule_of_isZero T₀ hY) ha' hb' hB n
  have h₁ := isGE_isLE_shriekPullback_openInclusion T W ((homologyFunctor _ n).obj A.obj)
  have h₂ := isGE_isLE_directImage_closedImmersion ι (hB n)
  have := h₁.1
  have := h₁.2
  have := h₂.1
  have := h₂.2
  obtain ⟨s₁⟩ := nonempty_iso_single_homology
    ((shriekPullback (openInclusion T W).hom).obj
      ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj A.obj))) 0
  obtain ⟨s₂⟩ := nonempty_iso_single_homology
    ((directImage ι.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj B.obj))) 0
  exact ⟨s₁ ≪≫ (singleFunctor _ 0).mapIso (eA.symm ≪≫
    (homologyFunctor _ n).mapIso ((holonomicComplexes _).ι.mapIso e) ≪≫ eB) ≪≫ s₂.symm⟩

variable {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (W : T.obj.left.Opens)
  (γ : S₀ ⟶ restrictOpen S (toSchemeHom π ⁻¹ᵁ W)) (ι : T₀ ⟶ restrictOpen T W) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ restrictHom π W _ le_rfl = h ≫ ι) {M : Hol.{w} S}

section Iso

variable {N : Hol.{w} S₀}
  (f : (P.holPull (openInclusion S (toSchemeHom π ⁻¹ᵁ W))).obj M ≅ (P.holPush γ).obj N)

include I hcomm f in
/-- **The local form of a direct image, for any map.** Over `W` it is `ι_* h_*`. -/
theorem nonempty_restrict_push_iso_of_iso :
    Nonempty ((P.holPull (openInclusion T W)).obj ((P.holPush π).obj M) ≅
      (P.holPush ι).obj ((P.holPush h).obj N)) := by
  obtain ⟨e₁⟩ := I.operations.nonempty_push_pull π W
  obtain ⟨e₃⟩ := I.nonempty_pushComp γ (restrictHom π W _ le_rfl)
  obtain ⟨e₄⟩ := I.nonempty_pushComp h ι
  exact ⟨e₁.app M ≪≫ (P.holPush (restrictHom π W _ le_rfl)).mapIso f ≪≫
    (e₃ ≪≫ eqToIso (congrArg P.holPush hcomm) ≪≫ e₄.symm).app _⟩

include I hcomm f in
/-- **The local form of the cohomology of a direct image.** -/
theorem nonempty_restrict_homology_push_iso [IsClosedImmersion (toSchemeHom ι)] (n : ℤ) :
    Nonempty ((shriekPullback (openInclusion T W).hom).obj ((singleFunctor _ 0).obj
        ((homologyFunctor _ n).obj ((directImage π.hom).obj M.obj))) ≅
      (directImage ι.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj
        ((P.holPush h).obj N).obj))) := by
  obtain ⟨e⟩ := nonempty_restrict_push_iso_of_iso I π W γ ι h hcomm f
  exact nonempty_restrict_homology_iso_of_localForm W ι _ _ e n

end Iso

variable [IsClosedImmersion (toSchemeHom γ)]
  (U : (restrictOpen S (toSchemeHom π ⁻¹ᵁ W)).obj.left.Opens)
  (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom γ))
  (hM : I.operations.vanishesOn _ U ((P.holPull (openInclusion S (toSchemeHom π ⁻¹ᵁ W))).obj M))

include I hcomm hU hM in
/-- **The local form of a direct image.** Over `W` it is `ι_* h_* γ^!`. -/
theorem nonempty_restrict_push_iso :
    Nonempty ((P.holPull (openInclusion T W)).obj ((P.holPush π).obj M) ≅
      (P.holPush ι).obj ((P.holPush h).obj
        ((P.holPull γ).obj ((P.holPull (openInclusion S (toSchemeHom π ⁻¹ᵁ W))).obj M)))) := by
  obtain ⟨e₂⟩ := nonempty_push_pull_iso_of_vanishesOn P I γ U hU hM
  exact nonempty_restrict_push_iso_of_iso I π W γ ι h hcomm e₂.symm

end LanglandsSatake

end
