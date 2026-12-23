/-
Satellites cannot tell a component from its band sum with a push-off in the Kirby colour.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Targets
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkIndependence
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.IndEvaluation
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ShortBandSlides

/-!
# Sliding over a component in the Kirby colour

A framed band sum is framed isotopic to a short one, whose slides exchange the Kirby colour with
itself.  So the satellites of a framed tangle and of its band sum with the Kirby colour on the
component slid over agree, naturally in all other colours.  This holds for values in ind-objects
of the homotopy category of complexes, and hence also after an additive functor from there to
another category: the functor extends to ind-objects, and extensions to colours are unique.

## Main results

* `FurtherTheory.exists_isColourExtension_comp`: satellites in colours after an additive functor.
* `FurtherTheory.nonempty_iso_kirbyColour`: the slide.
* `FurtherTheory.nonempty_iso_kirbyColour_comp`: the slide after an additive functor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FurtherTheory

variable {k : Type} [Field k] {r : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D]

/-- An extension to colours, followed by the extension of an additive functor to ind-objects,
extends the composite. -/
theorem isColourExtension_indExtend {C : Type 1} [Category.{0} C] [Preadditive C]
    [HasFiniteBiproducts C] {Φ : (Fin r → ShiftedDottedTL k) ⥤ C}
    {Ψ : (Fin r → AnnularColour k) ⥤ Ind C} (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ)
    (G : C ⥤ D) [G.Additive] :
    IsColourExtension (Φ ⋙ G ⋙ Ind.yoneda) (Ψ ⋙ Indization.indExtend (G ⋙ Ind.yoneda)) := by
  have := Indization.yoneda_additive (A := D)
  have : HasFiniteCoproducts (Ind C) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (Ind C) := HasFiniteBiproducts.of_hasFiniteCoproducts
  let E := Indization.indExtend (G ⋙ Ind.yoneda)
  have : PreservesFiniteCoproducts E := Functor.preservesFiniteCoproductsOfAdditive _
  obtain ⟨e⟩ := hΨ.restriction
  refine ⟨fun i X => ?_, fun i X => ?_, ⟨?_⟩⟩
  · have := hΨ.preservesFiniteCoproducts i X
    exact inferInstanceAs (PreservesFiniteCoproducts
      ((Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ) ⋙ E))
  · have := hΨ.preservesFilteredColimits i X
    exact inferInstanceAs (PreservesFilteredColimitsOfSize.{0, 0}
      ((Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ) ⋙ E))
  · exact Functor.isoWhiskerRight e E ≪≫
      Functor.isoWhiskerLeft Φ (Indization.indExtendYonedaIso (G ⋙ Ind.yoneda))

variable [HasFiniteBiproducts D] {u v : List Bool} {T T' : FramedTangle r u v}
  {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}

/-- After an additive functor `G` from the homotopy category of complexes, a satellite functor
extends to colours. -/
theorem exists_isColourExtension_comp (hΦ : IsSatelliteFunctor T Φ)
    (G : TangleHomotopyCategory k (u.length + v.length) ⥤ D) [G.Additive] :
    ∃ Ψ, IsColourExtension (Φ ⋙ G ⋙ Ind.yoneda) Ψ :=
  exists_isColourExtension (Φ ⋙ G) fun i X =>
    have := (hΦ.1 i X).1
    inferInstanceAs ((Prod.sectR X (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ) ⋙ G).Additive

variable [CharZero k] {i : Fin r} {J : Option (Fin r)}

/-- **A component may be slid over one in the Kirby colour**, naturally in all other colours. -/
theorem nonempty_iso_kirbyColour (h : IsFramedBandSum T T' i J) (hΦ : IsSatelliteFunctor T Φ)
    (hΦ' : IsSatelliteFunctor T' Φ')
    {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind (TangleHomotopyCategory k (u.length + v.length))}
    (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ') :
    Nonempty
      (Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙ colourInsert i ⋙ Ψ ≅
        Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙
          colourInsert i ⋙ Ψ') := by
  obtain ⟨-, T₀, T₁, h₀, hs, h₁⟩ := h
  match r, i with
  | n + 1, i =>
    have := hasFiniteBiproducts_homotopyCategory
      (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
    obtain ⟨Φ₀, Φ₁, w, hΦ₀, hΦ₁, hw, ⟨S⟩⟩ := exists_shortBandSlides (k := k) hs
    obtain ⟨Ψ₀, hΨ₀⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ₀
    obtain ⟨Ψ₁, hΨ₁⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ₁
    obtain ⟨f₀⟩ := nonempty_iso_of_isFramedIsotopic (fun _ M M' => M.agree k M')
      (fun _ M => M.hasEssentialAnnuli k) h₀ hΦ hΦ₀
    obtain ⟨f₁⟩ := nonempty_iso_of_isFramedIsotopic (fun _ M M' => M.agree k M')
      (fun _ M => M.hasEssentialAnnuli k) h₁ hΦ₁ hΦ'
    obtain ⟨g₀⟩ := hΨ.nonempty_iso hΨ₀ f₀
    obtain ⟨g₁⟩ := hΨ₁.nonempty_iso hΨ' f₁
    obtain ⟨e⟩ := S.nonempty_iso_kirbyColour hΦ₁.1 hΦ₀.1 hΨ₁ hΨ₀ hw
    obtain ⟨g⟩ := nonempty_iso_otherColours i (kirbyColour k) hΨ₀ hΨ₁
      (NatIso.ofComponents (fun X => e.symm.app X) fun f => e.inv.naturality f)
    exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ g₀) ≪≫ g ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ g₁)⟩

/-- **The slide after an additive functor** `G` from the homotopy category of complexes. -/
theorem nonempty_iso_kirbyColour_comp (h : IsFramedBandSum T T' i J) (hΦ : IsSatelliteFunctor T Φ)
    (hΦ' : IsSatelliteFunctor T' Φ') (G : TangleHomotopyCategory k (u.length + v.length) ⥤ D)
    [G.Additive] {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind D}
    (hΨ : IsColourExtension (Φ ⋙ G ⋙ Ind.yoneda) Ψ)
    (hΨ' : IsColourExtension (Φ' ⋙ G ⋙ Ind.yoneda) Ψ') :
    Nonempty
      (Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙ colourInsert i ⋙ Ψ ≅
        Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙
          colourInsert i ⋙ Ψ') := by
  have := hasFiniteBiproducts_homotopyCategory
    (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ
  obtain ⟨Ψ₀', hΨ₀'⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ'
  obtain ⟨e⟩ := nonempty_iso_kirbyColour h hΦ hΦ' hΨ₀ hΨ₀'
  obtain ⟨f⟩ := hΨ.nonempty_iso (Φ := Φ ⋙ G) (isColourExtension_indExtend hΨ₀ G) (Iso.refl _)
  obtain ⟨f'⟩ := hΨ'.nonempty_iso (Φ := Φ' ⋙ G) (isColourExtension_indExtend hΨ₀' G) (Iso.refl _)
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ f) ≪≫
    Functor.isoWhiskerRight e (Indization.indExtend (G ⋙ Ind.yoneda)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ f'.symm)⟩

end FurtherTheory

end
