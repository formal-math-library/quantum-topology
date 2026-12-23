import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Equivalences descended along adjunctions

Let `Φ' : W' ⟶ L'` be an equivalence of infinity-categories and let `Φ : W ⟶ L` correspond to it
both under left adjoints `W ⟶ W'` and `L ⟶ L'` and under their right adjoints.  If the first left
adjoint has a retraction that is a left adjoint and the second one is conservative, then `Φ` is an
equivalence.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_of_retraction`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D W W' L L' : SSet.QCat.{u}}

/-- A functor of infinity-categories is an equivalence if it has a conservative left adjoint that
is a retraction of it. -/
theorem isEquivalence_of_conservative_leftAdjoint {F : D ⟶ C} {G : C ⟶ D}
    (adj : InfinityCat.Adjunction F G) (hF : IsConservative F.hom)
    (h : AreNaturallyEquivalent (G.hom ≫ F.hom) (𝟙 C.obj)) : IsEquivalence G.hom := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  let a := adj.homotopyCategoryAdjunction
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at i
  have : IsIso a.counit := a.isIso_counit_of_iso i
  have hr : (HoCat.functor F).ReflectsIsomorphisms := hF.reflectsIsomorphisms_hoFunctor
  have : IsIso a.unit := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun X => ?_
    have : IsIso ((HoCat.functor F).map (a.unit.app X) ≫ a.counit.app ((HoCat.functor F).obj X)) :=
      (a.left_triangle_components X).symm ▸ IsIso.id _
    have := IsIso.of_isIso_comp_right ((HoCat.functor F).map (a.unit.app X)) (a.counit.app _)
    exact isIso_of_reflects_iso _ (HoCat.functor F)
  have hu : AreNaturallyEquivalent (𝟙 D.obj) (F.hom ≫ G.hom) :=
    ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, adj.isInvertibleTransformation_unit_iff.2 ‹_›⟩
  exact ⟨C.property, D.property, F.hom, h.symm, hu.symm⟩

/-- **Descent of equivalences along adjunctions.** A functor that corresponds to an equivalence
under left adjoints, and under their right adjoints, is an equivalence if the first left adjoint has
a retraction with a right adjoint and the second is conservative. -/
theorem isEquivalence_of_retraction {Φ : W ⟶ L} {Φ' : W' ⟶ L'} {k : W ⟶ W'} {G : W' ⟶ W}
    {d : W' ⟶ W} {E : W ⟶ W'} {r : L ⟶ L'} {l : L' ⟶ L} (hΦ' : IsEquivalence Φ'.hom)
    (ak : InfinityCat.Adjunction k G) (ad : InfinityCat.Adjunction d E)
    (ar : InfinityCat.Adjunction r l) (hkd : AreNaturallyEquivalent (k.hom ≫ d.hom) (𝟙 W.obj))
    (hG : AreNaturallyEquivalent (G.hom ≫ Φ.hom) (Φ'.hom ≫ l.hom))
    (hr : AreNaturallyEquivalent (Φ.hom ≫ r.hom) (k.hom ≫ Φ'.hom)) (hc : IsConservative r.hom) :
    IsEquivalence Φ.hom := by
  have : Quasicategory W.obj := W.property
  have : Quasicategory W'.obj := W'.property
  have : Quasicategory L.obj := L.property
  have : Quasicategory L'.obj := L'.property
  obtain ⟨Ψ, -, ⟨aΨ⟩, ⟨iΨ⟩, ⟨jΨ⟩⟩ := exists_adjoints_of_isEquivalence hΦ'
  obtain ⟨bk⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨ak⟩
  obtain ⟨bd⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨ad⟩
  obtain ⟨br⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨ar⟩
  obtain ⟨ikd⟩ := nonempty_iso_of_areNaturallyEquivalent (f := k ≫ d) (g := 𝟙 W) hkd
  obtain ⟨iG⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G ≫ Φ) (g := Φ' ≫ l) hG
  have hΨ : AreNaturallyEquivalent (Φ'.hom ≫ Ψ.hom) (𝟙 W'.obj) :=
    @areNaturallyEquivalent_of_isIso _ _ _ _ iΨ.inv ⟨iΨ.hom, iΨ.inv_hom_id, iΨ.hom_inv_id⟩
  have hΨ' : AreNaturallyEquivalent (Ψ.hom ≫ Φ'.hom) (𝟙 L'.obj) :=
    @areNaturallyEquivalent_of_isIso _ _ _ _ jΨ.hom ⟨jΨ.inv, jΨ.hom_inv_id, jΨ.inv_hom_id⟩
  -- the left adjoint of `Φ`
  let b₀ := br.comp aΨ
  let iE : E ≫ G ≅ 𝟙 W := Bicategory.conjugateIsoEquiv (bk.comp bd) (.id W) ikd.symm
  obtain ⟨b₂⟩ := (b₀.comp bd).nonempty_of_isoRight (Bicategory.whiskerLeftIso E iG.symm ≪≫
    (Bicategory.associator E G Φ).symm ≪≫ Bicategory.whiskerRightIso iE Φ ≪≫
      Bicategory.leftUnitor Φ)
  obtain ⟨b₃⟩ := (b₂.comp bk).nonempty_of_isoRight iG
  let j := (Bicategory.conjugateIsoEquiv b₀ b₃).symm (Iso.refl (Φ' ≫ l))
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ Φ).2 ⟨b₂⟩
  have hj : AreNaturallyEquivalent (((r.hom ≫ Ψ.hom) ≫ d.hom) ≫ k.hom) (r.hom ≫ Ψ.hom) :=
    @areNaturallyEquivalent_of_isIso _ _ _ _ j.hom ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
  refine isEquivalence_of_conservative_leftAdjoint adj (fun x y e he => hc e ?_) ?_
  · have h₁ := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hj e).1 (he.map k.hom)
    have h₂ := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hΨ' (e.map r.hom)).1
      (h₁.map Φ'.hom)
    exact h₂
  · have h₁ := (hr.comp_right (Ψ.hom ≫ d.hom)).trans
      (by simpa only [Category.assoc, Category.id_comp] using (hΨ.comp_left k.hom).comp_right d.hom)
    exact (congrArg (AreNaturallyEquivalent · _) (by
      simp only [Category.assoc]; rfl)).mp (h₁.trans hkd)

end FurtherTheorems.PerfectTransforms
