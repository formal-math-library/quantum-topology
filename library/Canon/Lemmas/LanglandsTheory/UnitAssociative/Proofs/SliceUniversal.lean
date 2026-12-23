import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion

/-!
# Universal arrows restricted to a slice

A universal arrow to pullback along a map of prestacks in groupoids whose de Rham map is
universally left adjointable restricts, on the slice under a point over an algebra, to a universal
arrow to pullback from the points of that algebra.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `LanglandsTheory.isKeptUniversal_of_isPullback_right`: strict base change along a left fibration.
* `LanglandsTheory.exists_isUniversalArrowTo_slice`: the restriction to a slice.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Universal arrows are kept by strict base change** along a map that is a left fibration on
points. -/
theorem isKeptUniversal_of_isPullback_right {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
    {a : T ⟶ X} {b : T ⟶ U} (H : IsUniversallyLeftAdjointable f)
    (hg : SSet.leftFibrations g.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g)
    {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) : IsKeptUniversal w η := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := (isPointwiseEquivalence_lift_right hg h w).isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl g
  have e : fibreProduct.lift a b w ≫ fibreProduct.toPathReplacement f g =
      b ≫ pathReplacement.incl g := by
    rw [show pathReplacement.incl g = fibreProduct.lift g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
        Category.assoc, fibreProduct.lift_fst, w]
    · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
        Category.assoc, fibreProduct.lift_snd, Category.comp_id]
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path f g)).trans ?_)
      refine (fibreProduct.lift_path a b w).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (fibreProduct.lift_path g (𝟙 U) _))).symm
      rw [w, Category.comp_id]
      exact Category.assoc _ _ _
  have key0 : IsKeptUniversal (fibreProduct.toPathReplacement_proj f g).symm η :=
    H.isKeptUniversal_proj η hη g
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 X) (ι := 𝟙 V)
    (κ' := fibreProduct.lift a b w) (ι' := pathReplacement.incl g)
    (fibreProduct.toPathReplacement_proj f g).symm w (by simp) e
    (by rw [fibreProduct.lift_fst, Category.comp_id])
    ((fibreProduct.lift_fst g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm)).trans (Category.comp_id g).symm)
      η).2 key0
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id X) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

variable {W V : ClassicalPrestack k}

/-- **A universal arrow restricts to a slice**: over the slice under a point it is universal to
pullback from the points of the algebra of that point. -/
theorem exists_isUniversalArrowTo_slice (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (hF : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F))
    {M : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    {N : qcohHo.obj (op (ClassicalPrestack.deRham V))}
    {η : M ⟶ (sheafPullback (ClassicalPrestack.deRhamMap F)).obj N}
    (hη : (sheafPullback (ClassicalPrestack.deRhamMap F)).IsUniversalArrowTo η) (v : V.obj) :
    ∃ (N' : qcohHo.obj (op (ClassicalPrestack.deRham
        (ClassicalPrestack.ofFunctor (coyoneda.obj (op (V.p.obj v)))))))
      (i : (sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj V
        (coyoneda.obj (op v))))).obj N ≅
          (sheafPullback (ClassicalPrestack.deRhamMap (sliceToPoints v))).obj N'),
      (sheafPullback (ClassicalPrestack.deRhamMap (sliceMap F v) ≫
          ClassicalPrestack.deRhamMap (sliceToPoints v))).IsUniversalArrowTo
        ((sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
            (F.toFunctor ⋙ coyoneda.obj (op v))))).map η ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            (sheafPullback_square (deRhamMap_sliceMap_comp F v).symm) N) ≫
          (sheafPullback (ClassicalPrestack.deRhamMap (sliceMap F v))).map i.hom ≫
          eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_comp _ _) N').symm) := by
  let p := ClassicalPrestack.deRhamMap (sliceToPoints v)
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := (isPointwiseEquivalence_deRhamMap_sliceToPoints v).isEquivalence_qcohHo_map
  have : (sheafPullback p).IsEquivalence := this
  let N₁ := (sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj V
    (coyoneda.obj (op v))))).obj N
  let i : N₁ ≅ (sheafPullback p).obj ((sheafPullback p).objPreimage N₁) :=
    ((sheafPullback p).objObjPreimageIso N₁).symm
  refine ⟨(sheafPullback p).objPreimage N₁, i, ?_⟩
  have hk : (sheafPullback (ClassicalPrestack.deRhamMap (sliceMap F v))).IsUniversalArrowTo
      ((sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
          (F.toFunctor ⋙ coyoneda.obj (op v))))).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          (sheafPullback_square (deRhamMap_sliceMap_comp F v).symm) N)) :=
    isKeptUniversal_of_isPullback_right hF
      (ClassicalPrestack.leftFibrations_points_deRhamMap _
        (ClassicalPrestack.leftFibrations_pointsMap_elementsProj V (coyoneda.obj (op v))))
      (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap F v).flip
        (deRhamMap_sliceMap_comp F v).symm)
      (deRhamMap_sliceMap_comp F v).symm hη
  have hi : (sheafPullback p).IsUniversalArrowTo (M := N₁) i.hom := fun Z =>
    (i.symm.homCongr (Iso.refl ((sheafPullback p).obj Z))).bijective.comp
      ⟨(sheafPullback p).map_injective, (sheafPullback p).map_surjective⟩ |> fun h =>
        by simpa [Iso.homCongr, Function.comp_def] using h
  simpa only [Category.assoc] using
    Functor.IsUniversalArrowTo.of_comp (sheafPullback_comp _ p) hk hi

end LanglandsTheory

end
