import Canon.InfinityCat.Conservative
import Canon.Lemmas.CategoryTheory.Triangulated.AdjointGeneration
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Transformations invertible on the values of a left adjoint

Let `F ⊣ G` be an adjunction of stable infinity-categories with small colimits such that `G`
preserves small colimits and is conservative.  A transformation between functors preserving small
colimits out of the target of `F` is invertible as soon as it is invertible at every value of `F`.
For sheaves this extends base change from pullbacks along an affine map to all sheaves on its
source, which need not be presentable.

## Main results

* `InfinityCat.isInvertibleTransformation_of_adjunction`: the criterion.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory InfinityFoundations CategoryTheory.Triangulated

namespace InfinityCat

/-- **A transformation invertible on the values of a left adjoint** whose right adjoint preserves
small colimits and is conservative is invertible. -/
theorem isInvertibleTransformation_of_adjunction [UnivLE.{w, u}]
    (htri : ∀ C : SSet.{u}, IsStableCategory C →
      ∃ (_ : Limits.HasZeroObject (hoFunctor.obj C)) (_ : Preadditive (hoFunctor.obj C))
        (_ : HasShift (hoFunctor.obj C) ℤ)
        (_ : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive)
        (_ : Pretriangulated (hoFunctor.obj C))
        (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))),
          CategoryTheory.IsTriangulated (hoFunctor.obj C) ∧
            ∀ T : Triangle (hoFunctor.obj C),
              T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T)
    {C D E : SSet.QCat.{u}} (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hE : IsStableCategory E.obj) (hcC : SSet.IsCocomplete.{w} C.obj)
    (hcD : SSet.IsCocomplete.{w} D.obj) {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (hG : SSet.PreservesSmallColimits.{w} G.hom)
    (hGc : IsConservative G.hom) {F₀ F₁ : D ⟶ E} (hF₀ : SSet.PreservesSmallColimits.{w} F₀.hom)
    (hF₁ : SSet.PreservesSmallColimits.{w} F₁.hom) (H : D.obj ⊗ Δ[1] ⟶ E.obj)
    (h₀ : ι₀ ≫ H = F₀.hom) (h₁ : ι₁ ≫ H = F₁.hom)
    (hF : ∀ c : C.obj _⦋0⦌, IsIso (HoCat.component H h₀ h₁ (F.hom.app _ c))) :
    IsInvertibleTransformation H := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory E.obj := E.property
  obtain ⟨_, _, _, _, _, φC, _, hdC⟩ := htri C.obj hC
  obtain ⟨_, _, _, _, _, φD, _, hdD⟩ := htri D.obj hD
  obtain ⟨_, _, _, _, _, φE, _, hdE⟩ := htri E.obj hE
  have hpC : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C.obj :=
    hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance
  have hpD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D.obj :=
    hasColimitsOfShape_of_isCocomplete hcD fun _ => inferInstance
  have hFc : SSet.PreservesSmallColimits.{w} F.hom :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ hh => adj.isColimitCocone_comp hh
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hFc hD.exists_zero φC φD
    hC.exists_zero hpC hdC hdD
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hG hC.exists_zero φD φC
    hD.exists_zero hpD hdD hdC
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF₀ hE.exists_zero φD φE
    hD.exists_zero hpD hdD hdE
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF₁ hE.exists_zero φD φE
    hD.exists_zero hpD hdD hdE
  let L := (hoFunctor.map F.hom).toFunctor
  let R := (hoFunctor.map G.hom).toFunctor
  let adjH : L ⊣ R := adj.homotopyCategoryAdjunction
  let τ : (hoFunctor.map F₀.hom).toFunctor ⟶ (hoFunctor.map F₁.hom).toFunctor :=
    TwoCells.homotopyNatTrans H h₀ h₁
  have : HasCoproducts.{w} (hoFunctor.obj D.obj) := DiscreteDiagram.hasCoproducts hcD
  have hpres : ∀ {B : SSet.QCat.{u}} (P : D ⟶ B), SSet.PreservesSmallColimits.{w} P.hom →
      ∀ J : Type w,
        Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map P.hom).toFunctor :=
    fun {B} P hP =>
      have : Quasicategory B.obj := B.property
      DiscreteDiagram.preservesCoproducts P.hom hcD fun S _ =>
        (preservesSmallColimits_iff _).1 hP _ fun _ => small_map (β := S) (Equiv.refl _)
  have := hpres G hG
  have := hpres F₀ hF₀
  have := hpres F₁ hF₁
  have : R.ReflectsIsomorphisms := by
    refine ⟨fun {a b} m hm => ?_⟩
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj D.obj) a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj D.obj) b
    obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq m
    exact (isInvertibleEdge_iff_isIso_class c).1
      (hGc c ((isInvertibleEdge_iff_isIso_class (c.map G.hom)).2 hm))
  have := fun J : Type w => τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have hvalues : ∀ b, τ.shiftInvertible (L.obj b) := fun b n => by
    obtain ⟨c, hc⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C.obj)
      ((shiftFunctor (hoFunctor.obj C.obj) n).obj b)
    refine (NatTrans.isIso_app_iff_of_iso τ ((L.commShiftIso n).app b)).1 ?_
    change IsIso (τ.app (L.obj ((shiftFunctor (hoFunctor.obj C.obj) n).obj b)))
    rw [← hc]
    exact hF c
  refine (TwoCells.isInvertibleTransformation_iff_isIso H h₀ h₁).2 fun d => ?_
  have hd := prop_of_adjunction adjH τ.shiftInvertible hvalues (hoObj d) 0
  exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero _ ℤ).app (hoObj d))).1 hd

end InfinityCat
