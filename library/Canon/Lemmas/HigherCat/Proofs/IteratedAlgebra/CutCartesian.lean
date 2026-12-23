import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.ActiveEdges
import Canon.Lemmas.ComplementaryLemmas.UnderlyingCategory
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianFamily
import Canon.Lemmas.InfinityCat.CutBaseChange

/-!
# The Cartesian structure on the base change along the cut functor

A Cartesian structure `π` on a symmetric monoidal infinity-category `C` restricts along the cut
functor `N(Δⁿ)ᵒᵖ ⟶ N(Fin⋆)`.

## Main results

* `InfinityCat.sendsCellsToProducts_cut`
* `InfinityCat.isInvertibleEdge_cut`
* `InfinityCat.isEquivalence_deltaUnderlying_cut`
* `InfinityCat.isCartesianFamily_cut`: it is a Cartesian structure on the base change.
-/

universe u

open CategoryTheory SSet Simplicial Limits

noncomputable section

namespace InfinityCat

variable (C : SymmetricMonoidalInfinityCategory.{u}) {D : SSet.{u}} {π : C.total ⟶ D}

/-- A Cartesian structure sends the objects over `([i₁], …, [iₙ])` of the base change along the cut
functor to the products of their values at the cells. -/
theorem sendsCellsToProducts_cut (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π) (n : ℕ) :
    SendsCellsToProducts (pullback.snd C.proj (NDelta.cut n))
      (pullback.fst C.proj (NDelta.cut n) ≫ π) := by
  intro I y z e hy he hc
  let t := pullback.fst C.proj (NDelta.cut n)
  have hw {Δ : SimplexCategoryᵒᵖ} (a : (pullback C.proj (NDelta.cut n)).obj Δ) :
      C.proj.app Δ (t.app Δ a) =
        (NDelta.cut n).app Δ ((pullback.snd C.proj (NDelta.cut n)).app Δ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := C.proj) (g := NDelta.cut n)) Δ) a
  let σ := DeltaN.cellEquiv I
  have hcell (c : DeltaN.Cell I) : C.proj.app _ (t.app _ (e c).edge) =
      (NFin.rho (DeltaN.numCells I) (σ c)).edge := by
    rw [hw, he, NDelta.cut_cellEdge_edge]
  have hp := h.1.1.2.2 (DeltaN.numCells I) (t.app _ y) (fun i => t.app _ (z (σ.symm i)))
    (fun i => (e (σ.symm i)).map t) ?_ fun i => ⟨?_, ?_⟩
  · refine ComplementaryLemmas.CartesianStructure.isProductCone_of_iso σ (Iso.refl _)
      (fun c => eqToIso (congrArg (fun j => hoObj (π.app _ (t.app _ (z j))))
        (σ.symm_apply_apply c))) (fun c => ?_) hp
    have key (j : DeltaN.Cell I) (hj : j = c) :
        Truncated.HomotopyCategory.homMk ((e c).map (t ≫ π)).toTruncated =
          Truncated.HomotopyCategory.homMk (((e j).map t).map π).toTruncated ≫
            eqToHom (congrArg (fun j => hoObj (π.app _ (t.app _ (z j)))) hj) := by
      subst hj
      exact (Category.comp_id _).symm
    exact (key _ (σ.symm_apply_apply c)).trans (Category.id_comp _).symm
  · change nfinIso.hom.app _ (C.proj.app _ (t.app _ y)) = _
    rw [hw, hy, NDelta.cut_pt, nfinIso_hom_pt]
  · change nfinIso.hom.app _ (C.proj.app _ (t.app _ (e (σ.symm i)).edge)) = _
    rw [hcell, σ.apply_symm_apply, nfinIso_hom_rho]
  · exact isCocartesianEdge_of_iso (Iso.refl C.total) nfinIso (Category.id_comp _)
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
        C.isSymmetricMonoidal.isCoCartesianFibration (IsPullback.of_hasPullback _ _) _).2
          (hc (σ.symm i)))

/-- A Cartesian structure inverts the coCartesian edges over active morphisms of the base change
along the cut functor. -/
theorem isInvertibleEdge_cut (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π) {n : ℕ}
    {e : (pullback C.proj (NDelta.cut n) : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd C.proj (NDelta.cut n)) e)
    (he' : NDelta.IsActiveEdge ((pullback.snd C.proj (NDelta.cut n)).app _ e)) :
    D.IsInvertibleEdge ((pullback.fst C.proj (NDelta.cut n) ≫ π).app _ e) := by
  have sq := IsPullback.of_hasPullback C.proj (NDelta.cut.{u} n)
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective
    ((pullback.snd C.proj (NDelta.cut.{u} n)).app _ e)
  have w : C.proj.app _ ((pullback.fst C.proj (NDelta.cut n)).app _ e) =
      (NDelta.cut n).app _ ((pullback.snd C.proj (NDelta.cut n)).app _ e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e
  rw [hf] at he' w
  exact ComplementaryLemmas.CartesianStructure.isInvertibleEdge_of_isCoCartesianEdge hq h
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he)
    (w.trans (nerveMap_app_mk₁ _ f)) (DeltaN.cut_map_ne_none_of_isActive he')

/-- The underlying infinity-category of the base change along the cut functor is that of the
symmetric monoidal infinity-category, so a Cartesian structure is an equivalence from it. -/
theorem isEquivalence_deltaUnderlying_cut (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π)
    (n : ℕ) : IsEquivalence ((deltaUnderlying n (pullback.snd C.proj (NDelta.cut n))).ι ≫
      pullback.fst C.proj (NDelta.cut n) ≫ π) := by
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut
    (IsPullback.of_hasPullback C.proj (NDelta.cut n))
  have := h.1.1.2.1
  have := FoundationalLemmas.quasicategory_underlying_of_innerFibrations h.1.1.1.1
  have hE := (ComplementaryLemmas.isCategoricalEquivalence_iff_isEquivalence.1 h.2).iso_comp_iso
    (e ≪≫ ComplementaryLemmas.underlyingCategoryIso C.proj) (Iso.refl D)
  have key : (e ≪≫ ComplementaryLemmas.underlyingCategoryIso C.proj).hom ≫
      (underlyingι (C.proj ≫ nfinIso.hom) ≫ π) ≫ (Iso.refl D).hom =
        (deltaUnderlying n (pullback.snd C.proj (NDelta.cut n))).ι ≫
          pullback.fst C.proj (NDelta.cut n) ≫ π := by
    have hu : (ComplementaryLemmas.underlyingCategoryIso C.proj).hom ≫ underlyingι _ =
        (underlying C.proj).ι := pullback.lift_fst _ _ _
    rw [Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc, reassoc_of% hu,
      reassoc_of% he]
  exact key ▸ hE

/-- **A Cartesian structure on a symmetric monoidal infinity-category gives one on its base change
along the cut functor.** -/
theorem isCartesianFamily_cut (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π) (n : ℕ) :
    IsCartesianFamily (pullback.snd C.proj (NDelta.cut n))
      (pullback.fst C.proj (NDelta.cut n) ≫ π) where
  isDeltaMonoidal :=
    isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _) C.isSymmetricMonoidal
  sendsCellsToProducts := sendsCellsToProducts_cut C h n
  isInvertibleEdge := isInvertibleEdge_cut C h
  isEquivalence := isEquivalence_deltaUnderlying_cut C h n

end InfinityCat

end
