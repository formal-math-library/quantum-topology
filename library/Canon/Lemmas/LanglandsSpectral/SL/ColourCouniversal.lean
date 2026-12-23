import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Units and values of right adjoints in categories of colours

The end of a coCartesian edge from the empty tuple is the unit of the monoidal homotopy category.
An object with a couniversal arrow to `N` for the underlying functor of a symmetric monoidal
functor is the value at `N` of a right adjoint of the functor of colours.

## Main results

* `LanglandsSpectral.nonempty_iso_tensorUnit_of_coCartesian`: the unit.
* `LanglandsSpectral.nonempty_iso_rightAdjoint_obj`: the value of the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- **The end of a coCartesian edge from the empty tuple is the unit.** -/
theorem nonempty_iso_tensorUnit_of_coCartesian {a : C.total _⦋0⦌}
    {t : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge a t.1)
    (he : C.proj.app _ e.edge = (NFin.fold 0).edge) (hc : IsCoCartesianEdge C.proj e.edge) :
    Nonempty (colourAt C t ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  have hl : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u} 0) (edgeClass C e) :=
    isHomLift_homMk (projNerve C) e _ he
  have ha := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C e)
  let hP := isOperatorCategory_homotopyIndex C
  let X : Colour (homotopyIndex C.proj) := colourAt C t
  exact ⟨(descIso (x := unitColour hP) (y := X) (isUniversalArrow_unitOp hP _)
    (g := edgeClass C e) (isUniversalArrow_edgeClass C hc) (funext fun q =>
      (Fin.cast (congrArg FinPtd.card ha) q).elim0)).symm⟩

variable {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)

/-- **A couniversal arrow gives the value of the right adjoint.** -/
theorem nonempty_iso_rightAdjoint_obj
    {R : Colours (isOperatorCategory_homotopyIndex D) ⥤
      Colours (isOperatorCategory_homotopyIndex C)} (adj : colourMap hf ⊣ R)
    {b : ((truncation 2).obj (underlyingQCat C).obj).HomotopyCategory}
    {N : ((truncation 2).obj (underlyingQCat D).obj).HomotopyCategory}
    (ε : (HoCat.functor (underlyingFunctor hf)).obj b ⟶ N)
    (h : ∀ a, Function.Bijective fun g : a ⟶ b =>
      (HoCat.functor (underlyingFunctor hf)).map g ≫ ε) :
    Nonempty ((underlyingToColours C).obj b ≅ R.obj ((underlyingToColours D).obj N)) := by
  let UC := underlyingToColours C
  let UD := underlyingToColours D
  let ι := underlyingToColoursIso hf
  let ε' : (colourMap hf).obj (UC.obj b) ⟶ UD.obj N := ι.hom.app b ≫ UD.map ε
  let τ := adj.homEquiv (UC.obj b) (UD.obj N) ε'
  have key : ∀ A, Function.Bijective fun g : A ⟶ UC.obj b =>
      (colourMap hf).map g ≫ ε' := fun A => by
    have := isEquivalence_underlyingToColours C
    have := isEquivalence_underlyingToColours D
    let a := UC.objPreimage A
    let i : UC.obj a ≅ A := UC.objObjPreimageIso A
    have hnat : ∀ g : a ⟶ b, (colourMap hf).map (UC.map g) ≫ ε' =
        ι.hom.app a ≫ UD.map ((HoCat.functor (underlyingFunctor hf)).map g ≫ ε) := fun g => by
      rw [UD.map_comp]
      exact ι.hom.naturality_assoc g _
    refine ⟨fun g₁ g₂ e => ?_, fun m => ?_⟩
    · obtain ⟨x₁, h₁⟩ := UC.map_surjective (i.hom ≫ g₁)
      obtain ⟨x₂, h₂⟩ := UC.map_surjective (i.hom ≫ g₂)
      have e' : (colourMap hf).map (UC.map x₁) ≫ ε' = (colourMap hf).map (UC.map x₂) ≫ ε' := by
        rw [h₁, h₂, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) e
      rw [hnat, hnat, cancel_epi] at e'
      rw [← cancel_epi i.hom, ← h₁, ← h₂, (h a).1 (UD.map_injective e')]
    · obtain ⟨z, hz⟩ := UD.map_surjective (ι.inv.app a ≫ (colourMap hf).map i.hom ≫ m)
      obtain ⟨x, rfl⟩ := (h a).2 z
      refine ⟨i.inv ≫ UC.map x, ?_⟩
      change (colourMap hf).map (i.inv ≫ UC.map x) ≫ ε' = m
      rw [Functor.map_comp, Category.assoc, hnat, hz, Iso.hom_inv_id_app_assoc,
        ← Functor.map_comp_assoc, i.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have : IsIso τ := isIso_of_yoneda_map_bijective τ fun A => by
    refine (Function.Bijective.of_comp_iff' (adj.homEquiv A (UD.obj N)).symm.bijective _).1 ?_
    convert key A using 1
    funext g
    change (adj.homEquiv A (UD.obj N)).symm (g ≫ τ) = (colourMap hf).map g ≫ ε'
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  exact ⟨asIso τ⟩

end LanglandsSpectral

end
