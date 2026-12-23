import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftRefinement
import Canon.Lemmas.LanglandsSatake.DerivedCategory.SupportedExchange
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle

/-!
# Extraordinary inverse images of boxes along smooth maps

For a smooth map `f` with parts of several relative dimensions `f^!` of a module is its inverse
image, shifted part by part.  Boxing with a module on a second factor respects the parts, so
`(f × 1)^! (L ⊠ B) = (f^! L) ⊠ B` in the derived category.

## Main results

* `LanglandsSatake.isZero_restrict_mapDerived_box`
* `LanglandsSatake.nonempty_shriekPullback_box_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y T : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth T.hom] [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (B : SheafOfModules.{u} (differentialOperatorSheaf T))

omit [Smooth Y.hom] [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom] in
/-- The box of a complex vanishing on an open vanishes over it. -/
theorem isZero_restrict_mapDerived_box {W : X.left.Opens} {D : (X ⨯ T).left.Opens}
    (hD : D ≤ (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X)))]
    [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf (X ⨯ T))))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : IsZero ((restrictModules W (differentialOperatorSheaf X)).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules D (differentialOperatorSheaf (X ⨯ T))).mapDerivedCategory.obj
      (((externalProduct X T).flip.obj B).mapDerivedCategory.obj A)) :=
  isZero_of_isZero_homology fun i =>
    (((restrictModules D _).mapDerivedHomologyIso i).app _).isZero_iff.2
      (((restrictModules D _).mapIso
        ((((externalProduct X T).flip.obj B).mapDerivedHomologyIso i).app A)).isZero_iff.2
        (isZero_restrictModules_externalProduct B hD
          ((((restrictModules W _).mapDerivedHomologyIso i).app A).isZero_iff.1
            ((homologyFunctor _ i).map_isZero hA))))

variable [QuasiCompact X.hom] [QuasiCompact (X ⨯ T).hom] (f : X ⟶ Y) [Smooth f.left]
  [Smooth (prod.map f (𝟙 T)).left]

/-- **`(f × 1)^! (L ⊠ B) = (f^! L) ⊠ B`** along a smooth map. -/
theorem nonempty_shriekPullback_box_iso
    (L : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty ((shriekPullback (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj L).obj B)) ≅
      ((externalProduct X T).flip.obj B).mapDerivedCategory.obj
        ((shriekPullback f).obj ((singleFunctor _ 0).obj L))) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have : CompactSpace (X ⨯ T).left := compactSpace_of_quasiCompact (X ⨯ T)
  let R := differentialOperatorSheaf X
  let R' := differentialOperatorSheaf (X ⨯ T)
  let W := dimensionPairLocus f
  let U (p : ℕ × ℕ) : (X ⨯ T).left.Opens := (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W p
  let V (j : (ℕ × ℕ) × ℕ) : (X ⨯ T).left.Opens :=
    U j.1 ⊓ (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T j.2
  let : ∀ p, HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing (W p) R)) :=
    fun _ => HasDerivedCategory.standard _
  let : ∀ p, HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing (U p) R')) :=
    fun _ => HasDerivedCategory.standard _
  let : ∀ j, HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing (V j) R')) :=
    fun _ => HasDerivedCategory.standard _
  have hU : Pairwise fun i j => U i ⊓ U j = ⊥ := fun i j h =>
    eq_bot_iff.2 fun z hz => ((pairwise_disjoint_dimensionPairLocus f h).le hz).elim
  have hUc : ⨆ p, U p = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1
      ((iSup_dimensionPairLocus f).ge (trivial : (prod.fst : X ⨯ T ⟶ X).left z ∈ ⊤))
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  have hV : Pairwise fun i j => V i ⊓ V j = ⊥ := pairwise_disjoint_inf
    (V := fun t => (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T t) hU fun i j h =>
      eq_bot_iff.2 fun z hz => ((pairwise_disjoint_dimensionLocus T h).le hz).elim
  have hVc : ⨆ j, V j = ⊤ := iSup_inf_eq_top
    (V := fun t => (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T t) hUc (eq_top_iff.2 fun z _ => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1
      ((iSup_dimensionLocus T).ge (trivial : (prod.snd : X ⨯ T ⟶ T).left z ∈ ⊤))
    exact Opens.mem_iSup.2 ⟨i, hi⟩)
  let d (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  let N : DerivedCategory (SheafOfModules.{u} R) :=
    (singleFunctor _ 0).obj ((modulePullback f).obj L)
  let G := ((externalProduct X T).flip.obj B).mapDerivedCategory
  let e₁ : componentShift R' hU hUc d ≅ componentShift R' hV hVc fun j => d j.1 :=
    componentShiftRefineIso hU hUc hV hVc Prod.fst (fun _ => inf_le_left) d
  let e₂ : componentShift R' (pairwise_disjoint_dimensionPairLocus (prod.map f (𝟙 T)))
        (iSup_dimensionPairLocus (prod.map f (𝟙 T))) d ≅
      componentShift R' hV hVc fun j => d j.1 :=
    componentShiftRefineIso _ _ hV hVc (fun j => (j.1.1 + j.2, j.1.2 + j.2))
      (fun j => inf_le_dimensionPairLocus_prod_map f j.1 j.2) d ≪≫
        componentShiftCongr hV hVc fun j _ => by
          simp only [d]
          push_cast
          ring
  let e₃ : componentShift R (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f) d ⋙
      G ≅ G ⋙ componentShift R' hU hUc d :=
    componentShiftCompIso (W := W) _ _ hU hUc id G (fun _ _ => rfl)
      fun i m h A hA => isZero_restrict_mapDerived_box B le_rfl (hA m h)
  let a : (derivedInverseImage (prod.map f (𝟙 T))).obj
      ((singleFunctor _ 0).obj (((externalProduct Y T).obj L).obj B)) ≅ G.obj N :=
    (derivedInverseImageSingleIso (prod.map f (𝟙 T)) 0).app _ ≪≫
      (singleFunctor _ 0).mapIso (((externalProductBaseExchange f).app L).app B).symm ≪≫
      ((((externalProduct X T).flip.obj B).mapDerivedCategorySingleFunctor 0).app _).symm
  exact ⟨e₂.app _ ≪≫ (componentShift R' hV hVc _).mapIso a ≪≫ (e₁.app _).symm ≪≫
    (e₃.app N).symm ≪≫ (componentShift R (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) d ⋙ G).mapIso ((derivedInverseImageSingleIso f 0).app L).symm⟩

end LanglandsSatake

end
