import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsSpectral.TORI.HasSections

/-!
# A map of families with sections from a fibrewise equivalence

A map of coCartesian families out of the spectral side that is an equivalence on each fibre, is
strict on scalars and keeps colours up to equivalence has an inverse that is a map of families in
the direction of a Langlands functor.  Over the module alone it is the inverse of the given
equivalence, and it has the sections of its target.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.

## Main results

* `LanglandsTheory.exists_familyMap_with_sections`: the map, with all the clauses of being a
  Langlands functor and colours read up to equivalence.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {A B P L R C Γ Q T : SSet.{u + 1}} {qA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {qR : R ⟶ nerve FactorisationOperad.{u + 1}}
  {qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}} {toB : Γ ⟶ B}
  {coloursA : A ⟶ R} {coloursB : B ⟶ R} {scalarsA : A ⟶ C} {scalarsB : B ⟶ C}
  {e : P ⟶ fibre qA moduleVertex} {includeB : L ⟶ fibre qB moduleVertex}
  {includeP : Q ⟶ fibre qP moduleVertex} {projC : C ⟶ T}
  {m : nerve HeckeActionOperad.{u + 1} ⟶ T} {d : L ⟶ P} {coeff : P ⟶ Q} {Ψ : B ⟶ A}

/-- **A map of families with sections** from a map of coCartesian families in the other direction
that is an equivalence on each fibre, keeps scalars and, up to equivalence, colours, and over the
module alone is the equivalence `d`: the coefficient is compared through `d`. -/
theorem exists_familyMap_with_sections (hA : IsCoCartesianFibration qA)
    (hB : IsCoCartesianFibration qB) {hsB : scalarsB ≫ projC = qB ≫ m}
    (hsA : scalarsA ≫ projC = qA ≫ m)
    (hr : InfinityCat.IsIsofibration (Limits.pullback.lift scalarsB qB hsB))
    (hq : Ψ ≫ qA = qB) (hΨc : PreservesLocallyCoCartesianEdges qB qA Ψ)
    (hΨ : ∀ s, IsEquivalence (fibreMap Ψ hq s)) (hsc : Ψ ≫ scalarsA = scalarsB)
    [Quasicategory R] (hcolA : coloursA ≫ qR = qA ≫ nerveMap HeckeActionOperad.algebraPart)
    (hcol : AreNaturallyEquivalentOver qR (Ψ ≫ coloursA) coloursB) (hd : IsEquivalence d)
    (hde : AreNaturallyEquivalent (includeB ≫ fibreMap Ψ hq moduleVertex) (d ≫ e))
    [Quasicategory (fibre qP moduleVertex : SSet.{u + 1})]
    (S : (withoutPoints qB : SSet.{u + 1}) ⟶ Γ) (hS : S ≫ qP = (withoutPoints qB).ι ≫ qB)
    (hSe : PreservesLocallyCoCartesianEdges ((withoutPoints qB).ι ≫ qB) qP S)
    (hSs : S ≫ toB ≫ scalarsB = (withoutPoints qB).ι ≫ scalarsB)
    (hadj : IsRightAdjointOn toB (withoutPoints qB).ι S)
    (hcoeff : AreNaturallyEquivalent (includeB ≫ moduleLift qB ≫ fibreMap S hS moduleVertex)
      (d ≫ coeff ≫ includeP)) :
    ∃ (c : P ⟶ L) (Φ : A ⟶ B) (h : IsHeckeMap qA qB Φ), IsEquivalence c ∧
      AreNaturallyEquivalentOver qR (Φ ≫ coloursB) coloursA ∧
      Φ ≫ scalarsB = scalarsA ∧
      AreNaturallyEquivalent (e ≫ fibreMap Φ h.proj moduleVertex) (c ≫ includeB) ∧
      HasSections qP toB scalarsB qA scalarsA Φ e includeP coeff := by
  have := hA.1
  obtain ⟨hL, hP, g, h₁, h₂⟩ := id hd
  have := quasicategory_fibre qA moduleVertex
  have hΨ' : IsEquivalence Ψ := by
    subst hq
    exact isEquivalence_of_fibrewise hA hB (fun a ha =>
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2
        (hΨc a ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB a).1 ha))) hΨ
  have hc : AreNaturallyEquivalent e (g ≫ includeB ≫ fibreMap Ψ hq moduleVertex) := by
    have h := (h₂.comp_right e).symm.trans
      ((Category.assoc g d e).symm ▸ (hde.symm.comp_left g))
    simpa using h
  obtain ⟨Φ, h, -, hcol', hsc', hΦ⟩ := exists_heckeMap_keeping_colours
    (isIsofibration_of_isCoCartesianFibration hB) hsA hr hΨ' hq hsc hcolA hcol hc
  refine ⟨g, Φ, h, ⟨hP, hL, d, h₂.symm, h₁.symm⟩, hcol', hsc', hΦ, ?_⟩
  refine hasSections_of_intertwinesHecke Φ h.proj h.choose_spec.1 hsc' hΦ S hS hSe hSs hadj ?_
  have hg : AreNaturallyEquivalent ((g ≫ d) ≫ coeff ≫ includeP) (𝟙 P ≫ coeff ≫ includeP) :=
    h₂.comp_right (coeff ≫ includeP)
  simp only [Category.assoc, Category.id_comp] at hg
  exact (hcoeff.comp_left g).trans hg

end LanglandsTheory

end
