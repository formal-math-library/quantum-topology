import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Functors that factor through a coreflection after a conservative functor

Let `w` have a fully faithful left adjoint `l`.  A functor that factors through `w` after a
conservative functor factors through `w` itself, the factor being its restriction along `l`: the
counit goes to equivalences under the composite, so also under the functor.

## Main results

* `LanglandsSpectral.RK1.areNaturallyEquivalent_factor_of_conservative`
* `LanglandsSpectral.RK1.areNaturallyEquivalent_factor_of_section`: the factor along a section.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {C D E E' : SSet.QCat.{u}} {l : D ⟶ C} {w : C ⟶ D}

/-- **A functor factors through a coreflection** if it does so after a conservative functor. -/
theorem areNaturallyEquivalent_factor_of_conservative (a : Bicategory.Adjunction l w)
    (hu : Nonempty (HoCat.functor l ⋙ HoCat.functor w ≅ 𝟭 _)) (F : C ⟶ E) {f' : E ⟶ E'}
    (hf : IsConservative f'.hom) (Φ : D ⟶ E')
    (h : AreNaturallyEquivalent (F.hom ≫ f'.hom) (w.hom ≫ Φ.hom)) :
    AreNaturallyEquivalent F.hom (w.hom ≫ l.hom ≫ F.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory E.obj := E.property
  let m := Bicategory.whiskerRight a.counit F
  suffices IsIso m by
    exact (areNaturallyEquivalent_of_isIso m (hm := this)).symm
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent (f := F ≫ f') (g := w ≫ Φ) h
  let A := TwoCells.homotopyAdjunction a
  have := A.isIso_unit_of_iso hu.some
  refine (TwoCells.isIso_iff_forall_app m).2 fun k => ?_
  erw [TwoCells.toHo_whiskerRight_app]
  let ε := A.counit.app (mk k)
  change IsIso ((HoCat.functor F).map ε)
  have h₁ : IsIso ((HoCat.functor w).map ε) :=
    IsIso.of_isIso_fac_left (f := A.unit.app ((HoCat.functor w).obj (mk k)))
      (g := (HoCat.functor w).map ε) (h := 𝟙 _) (A.right_triangle_components _)
  have h₂ : IsIso ((HoCat.functor f').map ((HoCat.functor F).map ε)) := by
    rw [← TwoCells.functor_comp_map]
    refine (NatIso.isIso_map_iff (TwoCells.toHo.mapIso θ) ε).2 ?_
    change IsIso ((HoCat.functor (w ≫ Φ)).map ε)
    rw [TwoCells.functor_comp_map]
    exact @Functor.map_isIso _ _ _ _ _ _ (HoCat.functor Φ) _ h₁
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq ((HoCat.functor F).map ε)
  rw [← he] at h₂ ⊢
  erw [Truncated.mapHomotopyCategory_homMk] at h₂
  have : Quasicategory E'.obj := E'.property
  exact (isInvertibleEdge_iff_isIso_class e).1
    (hf e ((isInvertibleEdge_iff_isIso_class _).2 h₂))

/-- **The factor is the restriction along a section**. -/
theorem areNaturallyEquivalent_factor_of_section (a : Bicategory.Adjunction l w)
    (hu : Nonempty (HoCat.functor l ⋙ HoCat.functor w ≅ 𝟭 _)) {F : C ⟶ E} {f' : E ⟶ E'}
    (hf : IsConservative f'.hom) (Φ : D ⟶ E')
    (h : AreNaturallyEquivalent (F.hom ≫ f'.hom) (w.hom ≫ Φ.hom)) {e : D ⟶ C}
    (he : AreNaturallyEquivalent (e.hom ≫ w.hom) (𝟙 D.obj)) {G : D ⟶ E}
    (hG : AreNaturallyEquivalent (e.hom ≫ F.hom) G.hom) :
    AreNaturallyEquivalent F.hom (w.hom ≫ G.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory E.obj := E.property
  have h₀ := areNaturallyEquivalent_factor_of_conservative a hu F hf Φ h
  refine h₀.trans ((AreNaturallyEquivalent.trans ?_ hG).comp_left w.hom)
  refine AreNaturallyEquivalent.trans ?_ (h₀.symm.comp_left e.hom)
  simpa only [Category.assoc, Category.id_comp] using (he.symm).comp_right (l.hom ≫ F.hom)

end LanglandsSpectral.RK1

end
