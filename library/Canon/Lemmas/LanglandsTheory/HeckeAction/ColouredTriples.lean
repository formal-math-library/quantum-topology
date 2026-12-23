import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection

/-!
# Triples of colours, scalars and a value, when the colours are replaced

If the colours, a further map and the value along an edge identify the fibre over its source with a
product, they do so in the family with its colours replaced along a map that is an isomorphism on
the colours over the target.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `LanglandsTheory.isEquivalence_lift_colourMap_lift_colourPullback`
-/

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

namespace LanglandsTheory

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A B R : SSet.{u}}
  {qA : A ⟶ nerve O} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'} {K : A ⟶ B} {S : R ⟶ B}
  (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR)
  (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
  (hqR : IsCoCartesianFibration qR)
  (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
  (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
  [InnerFibration (pullback.lift K qA hK)]
  (hiso : ∀ s, InfinityCat.IsIsofibration
    (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))

include hqA hqB hqR hK' hS' hiso in
/-- **Colours replaced**: if colours, a further map and the value along an edge identify a fibre of
`A` with a product and `S` is an isomorphism on the colours over the end of the edge, they do so in
the family with replaced colours. -/
theorem isEquivalence_lift_colourMap_lift_colourPullback {s t : (nerve O) _⦋0⦌} {f : Edge s t}
    {F : (fibre qA s : SSet.{u}) ⟶ fibre qA t} (hF : IsAssociatedFunctor qA f F)
    {V : SSet.{u}} [Quasicategory V] {a : (fibre qA s : SSet.{u}) ⟶ V}
    (h : InfinityCat.IsEquivalence (lift (colourMap hK s) (lift a F)))
    [IsIso (fibreMap (p := qR) (q := qB) S hS ((nerveMap Φ).app _ t))]
    {G : (fibre (pullback.fst K S ≫ qA) s : SSet.{u}) ⟶ fibre (pullback.fst K S ≫ qA) t}
    (hG : IsAssociatedFunctor (pullback.fst K S ≫ qA) f G) :
    InfinityCat.IsEquivalence (lift (colourMap (colourPullback_snd_proj hK hS) s)
      (lift (fibreMap (p := pullback.fst K S ≫ qA) (q := qA) (pullback.fst K S) rfl s ≫ a) G)) := by
  have := hqA.1
  have := hqR.1
  have : Quasicategory (fibre qA t : SSet.{u}) := InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre _ _
  let i : (fibre (pullback.fst K S ≫ qA) t : SSet.{u}) ⟶ fibre qA t :=
    fibreMap (p := pullback.fst K S ≫ qA) (q := qA) (pullback.fst K S) rfl t
  have hi : IsIso i := (isPullback_colourMap hK hS t).isIso_fst_of_isIso
  have := quasicategory_tensorObj V (fibre qA t)
  have := quasicategory_tensorObj (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) (V ⊗ fibre qA t)
  have h₁ := IsEquivalence.of_isPullback_lift (isIsofibration_colourMap hK hqB hiso s) h
    (isPullback_colourMap hK hS s)
  rw [comp_lift] at h₁
  have hnat := IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hqA (pullback.fst K S)
    (p := pullback.fst K S ≫ qA) rfl
    (isCoCartesianEdge_fst_colourPullback hK hS hqA hqB hqR hK' hS' hiso) hG hF
  have h₂ := h₁.of_areNaturallyEquivalent ((hnat.symm.lift _).lift
    (colourMap (colourPullback_snd_proj hK hS) s))
  have h₃ := h₂.iso_comp_iso (Iso.refl _) (whiskerLeftIso
    (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) (whiskerLeftIso V (asIso i).symm))
  convert h₃ using 1
  ext1
  · simp [i]
  · ext1 <;> simp [i]

end LanglandsTheory
