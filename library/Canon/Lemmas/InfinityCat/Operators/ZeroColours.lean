import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Zero vertices and zero colours

## Main results

* `InfinityCat.Operators.isZero_objColour`, `InfinityCat.Operators.isZeroVertex_of_isZero_objColour`
* `InfinityCat.Operators.isZero_obj_colourMap_of_zero_baseChange`
* `InfinityCat.Operators.isZero_of_isZero_rightAdjoint_of_isConservative`
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The colour of a zero vertex is a zero object. -/
theorem isZero_objColour [Quasicategory (underlyingSSet C)] {x : (underlyingSSet C) _⦋0⦌}
    (hx : IsZeroVertex (underlyingSSet C) x) : Limits.IsZero (objColour (C := C) x) :=
  Limits.IsZero.of_full_of_faithful_of_isZero (underlyingToColours C).inv _
    ((isZero_hoObj hx).of_iso ((underlyingToColours C).asEquivalence.unitIso.app _).symm)

/-- A vertex whose colour is a zero object is a zero vertex. -/
theorem isZeroVertex_of_isZero_objColour [Quasicategory (underlyingSSet C)]
    (h₀ : ∃ z, IsZeroVertex (underlyingSSet C) z) {x : (underlyingSSet C) _⦋0⦌}
    (hx : Limits.IsZero (objColour (C := C) x)) : IsZeroVertex (underlyingSSet C) x :=
  let ⟨_, hz⟩ := h₀
  isZeroVertex_of_iso ((isZero_hoObj hz).iso
    (Limits.IsZero.of_full_of_faithful_of_isZero (underlyingToColours C) _ hx)) hz

variable {D C' D' : SymmetricMonoidalInfinityCategory.{u}}

/-- Let a functor `G'` kill the restriction of every vertex killed by `G`.  Then the functor on
colours induced by `G'` kills the restriction of every colour killed by that induced by `G`. -/
theorem isZero_obj_colourMap_of_zero_baseChange {J : D.total ⟶ D'.total}
    (hJ : IsSymmetricMonoidalFunctor D D' J) [Quasicategory (underlyingSSet C)]
    [Quasicategory (underlyingSSet C')] (h₀ : ∃ z, IsZeroVertex (underlyingSSet C) z)
    {G : underlyingSSet D ⟶ underlyingSSet C} {G' : underlyingSSet D' ⟶ underlyingSSet C'}
    (hbc : ∀ s, IsZeroVertex (underlyingSSet C) (G.app _ s) →
      IsZeroVertex (underlyingSSet C') (G'.app _ ((InfinityCat.underlyingMap J hJ.1).app _ s)))
    {r : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
    (e : underlyingToColours D ⋙ r ≅ (hoFunctor.map G).toFunctor ⋙ underlyingToColours C)
    {r' : Colours (isOperatorCategory_homotopyIndex D') ⥤
      Colours (isOperatorCategory_homotopyIndex C')}
    (e' : underlyingToColours D' ⋙ r' ≅ (hoFunctor.map G').toFunctor ⋙ underlyingToColours C')
    (c : Colours (isOperatorCategory_homotopyIndex D)) (hc : Limits.IsZero (r.obj c)) :
    Limits.IsZero (r'.obj ((colourMap hJ).obj c)) := by
  obtain ⟨s, hs⟩ := exists_fibreObj_eq D c.1 c.2
  obtain rfl : c = objColour s := Subtype.ext hs.symm
  have hG := isZeroVertex_of_isZero_objColour h₀
    (hc.of_iso (e.app (Truncated.HomotopyCategory.mk s)).symm)
  have : (colourMap hJ).obj (objColour s) =
      objColour (C := D') ((InfinityCat.underlyingMap J hJ.1).app _ s) := Subtype.ext rfl
  rw [this]
  exact (isZero_objColour (hbc s hG)).of_iso
    (e'.app (Truncated.HomotopyCategory.mk ((InfinityCat.underlyingMap J hJ.1).app _ s)))

/-- A functor on colours right adjoint to that of a functor with conservative right adjoint
detects zero objects. -/
theorem isZero_of_isZero_rightAdjoint_of_isConservative {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) (hG : IsConservative G.hom)
    [Quasicategory (underlyingSSet D)] (h₀ : ∃ z, IsZeroVertex (underlyingSSet D) z)
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
    (a : colourMap hf ⊣ Γ) (c : Colours (isOperatorCategory_homotopyIndex D))
    (hc : Limits.IsZero (Γ.obj c)) : Limits.IsZero c := by
  have := reflectsIsomorphisms_rightAdjoint_colourFunctor hf adj hG a
  obtain ⟨o, ho⟩ := h₀
  have hO := isZero_objColour ho
  have : IsIso (Γ.map (hO.from_ c)) :=
    Limits.isIso_of_isTerminal hc.isTerminal
      (Limits.IsTerminal.ofUniqueHom (fun A => a.homEquiv A _ (hO.from_ _))
        fun A m => (a.homEquiv A _).symm.injective (hO.eq_of_tgt _ _)) _
  have hiso := isIso_of_reflects_iso (hO.from_ c) Γ
  exact hO.of_iso (@asIso _ _ _ _ (hO.from_ c) hiso)

end InfinityCat.Operators
