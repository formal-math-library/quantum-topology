import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Universal arrows of symmetric monoidal functors, in categories of colours

Universality of arrows passes from the homotopy categories of the underlying infinity-categories
to the monoidal homotopy categories, also across a commutative square of symmetric monoidal
functors.  So left adjoints of pullback and their base change are available where tensor products
live.

See more: Lurie, *Higher algebra*, Section 2.1.3.

## Main results

* `LanglandsSpectral.isRightAdjoint_colourMap`: left adjoints pass to colours.
* `LanglandsSpectral.isUniversalArrowTo_colourMap_square`: base change passes to colours.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

variable {C D C' D' : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- Every colour is that of a vertex of the underlying infinity-category. -/
theorem exists_underlyingToColours_obj_eq (E : SymmetricMonoidalInfinityCategory.{u})
    (x : Colours (isOperatorCategory_homotopyIndex E)) :
    ∃ n : ((truncation 2).obj (underlyingQCat E).obj).HomotopyCategory,
      (underlyingToColours E).obj n = x :=
  let ⟨_, hn⟩ := exists_fibreObj_eq E x.1 x.2
  ⟨_, (Subtype.ext hn : colourAt E _ = x)⟩

/-- A left adjoint of the underlying functor gives one of the functor of colours. -/
theorem isRightAdjoint_colourMap {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction L (underlyingFunctor hf)) :
    (colourMap hf).IsRightAdjoint :=
  Functor.IsUniversalArrowTo.isRightAdjoint fun x => by
    obtain ⟨M, rfl⟩ := exists_underlyingToColours_obj_eq D x
    obtain ⟨M, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
    exact ⟨_, _, isUniversalArrowTo_colourUnit hf adj M⟩

variable {p : C.total ⟶ C'.total} (hp : IsSymmetricMonoidalFunctor C C' p)
  {p' : D.total ⟶ D'.total} (hp' : IsSymmetricMonoidalFunctor D D' p')
  {f' : C'.total ⟶ D'.total} (hf' : IsSymmetricMonoidalFunctor C' D' f')

/-- **Kept universality passes to colours.**  If the underlying functors of a commutative square
carry universal arrows to universal ones, so do the functors of colours. -/
theorem isUniversalArrowTo_colourMap_square (hsq : p ≫ f' = f ≫ p')
    (α : colourMap hf ⋙ colourMap hp' ≅ colourMap hp ⋙ colourMap hf')
    (hα : ∀ x, ∃ h, α.hom.app x = eqToHom h)
    (hpush : ∀ (M : ((truncation 2).obj (underlyingQCat D).obj).HomotopyCategory)
      (N : ((truncation 2).obj (underlyingQCat C).obj).HomotopyCategory)
      (η : M ⟶ (HoCat.functor (underlyingFunctor hf)).obj N),
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo η →
      ∀ h : (HoCat.functor (underlyingFunctor hp')).obj
          ((HoCat.functor (underlyingFunctor hf)).obj N) =
        (HoCat.functor (underlyingFunctor hf')).obj
          ((HoCat.functor (underlyingFunctor hp)).obj N),
      (HoCat.functor (underlyingFunctor hf')).IsUniversalArrowTo
        ((HoCat.functor (underlyingFunctor hp')).map η ≫ eqToHom h))
    {x : Colours (isOperatorCategory_homotopyIndex D)}
    {y : Colours (isOperatorCategory_homotopyIndex C)} {u : x ⟶ (colourMap hf).obj y}
    (hu : (colourMap hf).IsUniversalArrowTo u) :
    (colourMap hf').IsUniversalArrowTo ((colourMap hp').map u ≫ α.hom.app y) := by
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  have := isEquivalence_underlyingToColours C'
  have := isEquivalence_underlyingToColours D'
  obtain ⟨m, rfl⟩ := exists_underlyingToColours_obj_eq D x
  obtain ⟨n, rfl⟩ := exists_underlyingToColours_obj_eq C y
  obtain ⟨η, hη⟩ := (underlyingToColours D).map_surjective
    (u ≫ (underlyingToColoursIso hf).hom.app n)
  obtain rfl : u = (underlyingToColours D).map η ≫ (underlyingToColoursIso hf).inv.app n := by
    rw [hη, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id u).symm
  have hη' := (Functor.IsUniversalArrowTo.map_equivalence_iff
    (underlyingToColoursIso hf).symm η).1 hu
  have hs : (HoCat.functor (underlyingFunctor hp')).obj
        ((HoCat.functor (underlyingFunctor hf)).obj n) =
      (HoCat.functor (underlyingFunctor hf')).obj
        ((HoCat.functor (underlyingFunctor hp)).obj n) :=
    congrArg (fun w : underlyingQCat C ⟶ underlyingQCat D' => (HoCat.functor w).obj n)
      (underlyingFunctor_square hf hp hp' hf' hsq).symm
  have hk := (Functor.IsUniversalArrowTo.map_equivalence_iff
    (underlyingToColoursIso hf').symm _).2 (hpush _ _ η hη' hs)
  refine (congrArg _ ?_).mp hk
  obtain ⟨q, hq⟩ := hα ((underlyingToColours C).obj n)
  have hnat := (underlyingToColoursIso hp').hom.naturality η
  simp only [Iso.symm_hom, hq, Functor.map_comp, eqToHom_map, Category.assoc]
  have hnat' : (colourMap hp').map ((underlyingToColours D).map η) =
      (underlyingToColours D').map ((HoCat.functor (underlyingFunctor hp')).map η) :=
    (Category.comp_id _).symm.trans (hnat.trans (Category.id_comp _))
  have key : ∀ {T T' T'' : Colours (isOperatorCategory_homotopyIndex D')} (g : T ⟶ T')
      (h₁ : T' = T'') (h₂ : T' = T'') (f₁ : T'' ⟶ T'') (f₂ : T' ⟶ T'),
      f₁ = 𝟙 _ → f₂ = 𝟙 _ → g ≫ eqToHom h₁ ≫ f₁ = g ≫ f₂ ≫ eqToHom h₂ := by
    rintro T T' T'' g h₁ h₂ f₁ f₂ rfl rfl
    simp
  rw [hnat']
  exact key _ _ _ _ _ rfl ((colourMap hp').map_id _)

end LanglandsSpectral
