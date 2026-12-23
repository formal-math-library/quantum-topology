/-
Slides compose.
-/
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes

/-!
# Slides through composites

A 1-morphism `e` slides through a complex into `e'` if the two composites are homotopy
equivalent.  Slides along two 1-morphisms compose (`FoamCat.nonempty_slide_comp`), and pass to
isomorphic 1-morphisms (`FoamCat.nonempty_slide_of_iso`).

## Main results

* `FoamCat.nonempty_slide_comp`, `FoamCat.nonempty_slide_of_iso`.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

universe w v u

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

variable {a a' a'' b b' b'' : B}

/-- Slides along two 1-morphisms compose. -/
theorem nonempty_slide_comp {e : a ⟶ a'} {g : a' ⟶ a''} {e' : b ⟶ b'} {g' : b' ⟶ b''}
    {X : BoundedHomComplex a b} {Y : BoundedHomComplex a' b'} {Z : BoundedHomComplex a'' b''}
    (h₁ : Nonempty (HomotopyEquiv (hcompComplex (singleComplex e) Y).1
      (hcompComplex X (singleComplex e')).1))
    (h₂ : Nonempty (HomotopyEquiv (hcompComplex (singleComplex g) Z).1
      (hcompComplex Y (singleComplex g')).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex (e ≫ g)) Z).1
      (hcompComplex X (singleComplex (e' ≫ g'))).1) := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  obtain ⟨i⟩ := nonempty_hcompComplex_singleComplex e g
  obtain ⟨i'⟩ := nonempty_hcompComplex_singleComplex e' g'
  refine ⟨(hcompComplexHomotopyEquiv i.symm (.refl _)).trans ?_⟩
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
  refine (hcompComplexHomotopyEquiv (.refl _) h₂).trans ?_
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans ?_
  refine (hcompComplexHomotopyEquiv h₁ (.refl _)).trans ?_
  exact (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans
    (hcompComplexHomotopyEquiv (.refl _) i')

/-- Slides are kept by isomorphisms of the 1-morphisms. -/
theorem nonempty_slide_of_iso {e g : a ⟶ a'} {e' g' : b ⟶ b'} (i : e ≅ g) (i' : e' ≅ g')
    {X : BoundedHomComplex a b} {Y : BoundedHomComplex a' b'}
    (h : Nonempty (HomotopyEquiv (hcompComplex (singleComplex e) Y).1
      (hcompComplex X (singleComplex e')).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex g) Y).1
      (hcompComplex X (singleComplex g')).1) :=
  h.map fun h => (hcompComplexHomotopyEquiv (singleComplexEquiv i.symm) (.refl _)).trans
    (h.trans (hcompComplexHomotopyEquiv (.refl _) (singleComplexEquiv i')))

end FoamCat

end
