import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Exchange maps across equivalences of squares

Equivalences of the two ends of a left adjoint carry final objects over a target to final objects
over its image.  So a square of left adjoints has invertible exchange map when an equivalent
square has one.

## Main results

* `InfinityCat.Adjunction.isStronglyFinal_mapSquare_of_equivalences`: final objects are kept.
* `InfinityCat.Adjunction.isExchangeEquivalence_of_equivalences`: invariance of base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- Equivalences of the two ends of a left adjoint keep the arrows with invertible transpose. -/
theorem isIso_homEquiv_of_equivalences {A A' B B' : Type*} [Category A] [Category A'] [Category B]
    [Category B'] {L' : A' ⥤ B'} {R' : B' ⥤ A'} {L : A ⥤ B} {R : B ⥤ A} (adj' : L' ⊣ R')
    (adj : L ⊣ R) (EA : A' ⥤ A) (EB : B' ⥤ B) [EA.IsEquivalence] [EB.Full] [EB.Faithful]
    (i : EA ⋙ L ≅ L' ⋙ EB) {a : A'} {d : B'} (f : L'.obj a ⟶ d)
    (hf : IsIso (adj'.homEquiv a d f)) :
    IsIso (adj.homEquiv (EA.obj a) (EB.obj d) (i.hom.app a ≫ EB.map f)) := by
  refine isIso_of_yoneda_map_bijective _ fun T => ?_
  let t := EA.objPreimage T
  let e : EA.obj t ≅ T := EA.objObjPreimageIso T
  -- maps into the source of `f` are maps out of their images
  have h₁ : Function.Bijective fun φ : t ⟶ a => L'.map φ ≫ f := by
    have hf' : Function.Bijective fun φ : t ⟶ a => φ ≫ adj'.homEquiv a d f :=
      (asIso (adj'.homEquiv a d f)).homToEquiv.bijective
    have := (adj'.homEquiv t d).symm.bijective.comp hf'
    simpa [Function.comp_def, Adjunction.homEquiv_naturality_left_symm] using this
  have h₂ : Function.Bijective fun φ : EA.obj t ⟶ EA.obj a =>
      L.map φ ≫ i.hom.app a ≫ EB.map f := by
    have hi : Function.Bijective fun χ : EB.obj (L'.obj t) ⟶ EB.obj d =>
        (i.hom.app t ≫ χ : L.obj (EA.obj t) ⟶ EB.obj d) :=
      (i.app t).homFromEquiv.symm.bijective
    have h := hi.comp (((Functor.FullyFaithful.ofFullyFaithful EB).map_bijective _ _).comp h₁)
    refine (Function.Bijective.of_comp_iff _
      ((Functor.FullyFaithful.ofFullyFaithful EA).map_bijective t a)).1 ?_
    convert h using 1
    funext ψ
    simpa using i.hom.naturality_assoc ψ (EB.map f)
  -- and these are all the maps
  have h₃ : Function.Bijective fun φ : T ⟶ EA.obj a => L.map φ ≫ i.hom.app a ≫ EB.map f := by
    have hl : Function.Bijective fun χ : L.obj (EA.obj t) ⟶ EB.obj d => L.map e.inv ≫ χ :=
      (L.mapIso e).homFromEquiv.bijective
    have he : Function.Bijective fun φ : T ⟶ EA.obj a => e.hom ≫ φ :=
      e.homFromEquiv.symm.bijective
    have h := hl.comp (h₂.comp he)
    convert h using 1
    funext φ
    simp only [Function.comp_apply, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]
  have := (adj.homEquiv T (EB.obj d)).bijective.comp h₃
  simpa [Function.comp_def, Adjunction.homEquiv_naturality_left] using this

namespace Adjunction

open TwoCells

attribute [local instance] Adjunction.quasicategory_obj

variable {A B A' B' : SSet.QCat.{u}} {F : A ⟶ B} {G : B ⟶ A} {F' : A' ⟶ B'} {G' : B' ⟶ A'}
  (adj' : InfinityCat.Adjunction F' G') (adj : InfinityCat.Adjunction F G) {eA : A' ⟶ A}
  {eB : B' ⟶ B} (hA : IsEquivalence eA.hom) (hB : IsEquivalence eB.hom)
  (w : F'.hom ≫ eB.hom = eA.hom ≫ F.hom)

include adj hA hB in
/-- The image of a counit under equivalences of the two ends is final. -/
theorem isStronglyFinal_mapSquare_counitObject_of_equivalences (d : B'.obj _⦋0⦌) :
    IsStronglyFinal
      ((overObjects.mapSquare eA.hom eB.hom w rfl).app _ (adj'.counitObject d)) := by
  let ε : Edge (F.hom.app _ (eA.hom.app _ (G'.hom.app _ d))) (eB.hom.app _ d) :=
    ((adj'.counitArrow d).map eB.hom).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) (G'.hom.app _ d)) rfl
  rw [counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
    overObjects.pointOfEdge_mapSquare (adj'.counitArrow d) ε rfl,
    adj.isStronglyFinal_pointOfEdge_iff ε]
  have hi : HoCat.functor eA ⋙ HoCat.functor F = HoCat.functor F' ⋙ HoCat.functor eB :=
    (Operators.mapHomotopyCategory_congr_comp (f := eA.hom) (g := F.hom) rfl).trans
      (Operators.mapHomotopyCategory_congr_comp (f := F'.hom) (g := eB.hom) w).symm
  have : (HoCat.functor eA).IsEquivalence := isEquivalence_hoFunctor_map hA
  have : (HoCat.functor eB).IsEquivalence := isEquivalence_hoFunctor_map hB
  have hf := (adj'.isStronglyFinal_pointOfEdge_iff (adj'.counitArrow d)).1
    (adj'.counitObject_eq_pointOfEdge d ▸ adj'.isStronglyFinal_counitObject d)
  have h := isIso_homEquiv_of_equivalences adj'.homotopyCategoryAdjunction
    adj.homotopyCategoryAdjunction (HoCat.functor eA) (HoCat.functor eB) (eqToIso hi) _ hf
  refine Eq.mp (congrArg (fun m => IsIso (adj.homotopyCategoryAdjunction.homEquiv
    (HomotopyCategory.mk _) (HomotopyCategory.mk _) m)) ?_) h
  refine Eq.trans ?_ (eqToHom_comp_homMk ((adj'.counitArrow d).map eB.hom) _ ?_)
  · refine congr (congrArg _ (eqToHom_app hi _)) ?_
    exact Truncated.mapHomotopyCategory_homMk _ _
  · exact congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app w (Opposite.op ⦋0⦌)) (G'.hom.app _ d)).symm

include adj' adj hA hB in
/-- **Equivalences of the two ends of a left adjoint keep final objects over targets final.** -/
theorem isStronglyFinal_mapSquare_of_equivalences {d : B'.obj _⦋0⦌}
    {x : (overObjects F'.hom d) _⦋0⦌} (hx : IsStronglyFinal x) :
    IsStronglyFinal ((overObjects.mapSquare eA.hom eB.hom w rfl).app _ x) := by
  have hc := adj'.isStronglyFinal_counitObject d
  obtain ⟨e⟩ := hx.nonempty_edge (adj'.counitObject d)
  exact (adj'.isStronglyFinal_mapSquare_counitObject_of_equivalences adj hA hB w d).of_edge_from
    ((hc.isInvertibleEdge hx e).map (overObjects.mapSquare eA.hom eB.hom w rfl))

variable {C D C' D' : SSet.QCat.{u}} {H : C ⟶ D} {K : D ⟶ C} {H' : C' ⟶ D'} {K' : D' ⟶ C'}
  (adjH' : InfinityCat.Adjunction H' K') (adjH : InfinityCat.Adjunction H K) {eC : C' ⟶ C}
  {eD : D' ⟶ D} (hC : IsEquivalence eC.hom) (hD : IsEquivalence eD.hom)
  (wH : H'.hom ≫ eD.hom = eC.hom ≫ H.hom)

include adj' adjH' hA hB hC hD wH in
/-- **Base change passes across equivalences of the four corners.** -/
theorem isExchangeEquivalence_of_equivalences {t : A ⟶ C} {t' : A' ⟶ C'}
    (ht : t'.hom ≫ eC.hom = eA.hom ≫ t.hom) {j : B ⟶ D} {j' : B' ⟶ D'}
    (hj : j'.hom ≫ eD.hom = eB.hom ≫ j.hom) (w : F'.hom ≫ eB.hom = eA.hom ≫ F.hom)
    (wq : F.hom ≫ j.hom = t.hom ≫ H.hom) (w' : F'.hom ≫ j'.hom = t'.hom ≫ H'.hom)
    (h : IsExchangeEquivalence adj' adjH' t' j' (fst _ Δ[1] ≫ (t' ≫ H').hom)) :
    IsExchangeEquivalence adj adjH t j (fst _ Δ[1] ≫ (t ≫ H).hom) := by
  have hu : t ≫ H = F ≫ j := ObjectProperty.hom_ext _ wq.symm
  obtain ⟨c, c₀, c₁, hc, -⟩ := exists_isExchangeMap_component adj adjH t j
    (fst _ Δ[1] ≫ (t ≫ H).hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  refine ⟨c, hc, (isInvertibleTransformation_iff_isIso (f := G ≫ t) (g := j ≫ K) c c₀ c₁).2
    fun y => ?_⟩
  have : (HoCat.functor eB).IsEquivalence := isEquivalence_hoFunctor_map hB
  obtain ⟨y', hy⟩ := HomotopyCategory.mk_surjective
    ((HoCat.functor eB).objPreimage (HomotopyCategory.mk y))
  refine (CategoryTheory.NatTrans.isIso_app_iff_of_iso
    (homotopyNatTrans (f := G ≫ t) (g := j ≫ K) c c₀ c₁)
    ((HoCat.functor eB).mapIso (eqToIso hy) ≪≫
      (HoCat.functor eB).objObjPreimageIso (HomotopyCategory.mk y))).1 ?_
  refine (isIso_component_iff_mapSquare adj adjH wq c₀ c₁ hc (eB.hom.app _ y')).2 ?_
  -- the image of a counit is a counit
  let x := adj'.counitObject y'
  have hx := adj'.isStronglyFinal_mapSquare_counitObject_of_equivalences adj hA hB w y'
  have hy₂ := adjH'.isStronglyFinal_mapSquare_of_equivalences adjH hC hD wH
    (adj'.isStronglyFinal_mapSquare_counitObject adjH' t' j' w' h y')
  have hjy : j.hom.app _ (eB.hom.app _ y') = eD.hom.app _ (j'.hom.app _ y') :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hj (Opposite.op ⦋0⦌)) y').symm
  have e : overObjects.mapSquare eA.hom eB.hom w rfl ≫
        overObjects.mapSquare t.hom j.hom wq hjy =
      overObjects.mapSquare t'.hom j'.hom w' rfl ≫
        overObjects.mapSquare eC.hom eD.hom wH rfl :=
    overObjects.mapSquare_comp_eq ht.symm hj.symm
  have key : IsStronglyFinal ((overObjects.mapSquare t.hom j.hom wq hjy).app _
      (adj.counitObject (eB.hom.app _ y'))) := by
    have h₂ := adj.isStronglyFinal_counitObject (eB.hom.app _ y')
    obtain ⟨e'⟩ := h₂.nonempty_edge ((overObjects.mapSquare eA.hom eB.hom w rfl).app _ x)
    refine IsStronglyFinal.of_edge_from ?_
      ((hx.isInvertibleEdge h₂ e').map (overObjects.mapSquare t.hom j.hom wq hjy))
    exact (congrArg IsStronglyFinal ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app e _) x).trans
        (NatTrans.comp_app_apply _ _ _ _)))).mpr hy₂
  have cast : ∀ {z : D.obj _⦋0⦌} (hz : j.hom.app _ (eB.hom.app _ y') = z),
      IsStronglyFinal ((overObjects.mapSquare t.hom j.hom wq hz).app _
        (adj.counitObject (eB.hom.app _ y'))) →
      IsStronglyFinal ((overObjects.mapSquare t.hom j.hom wq rfl).app _
        (adj.counitObject (eB.hom.app _ y'))) := by
    rintro _ rfl h'
    exact h'
  exact cast hjy key

end Adjunction

end InfinityCat
