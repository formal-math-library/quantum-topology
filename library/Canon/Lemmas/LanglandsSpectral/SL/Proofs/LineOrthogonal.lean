import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineToDeRham
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineConservative
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocusOrthogonal

/-!
# Orthogonality to connective sheaves is tested on a chart over the de Rham line

Let `q` be the map from the line to its de Rham prestack given by a coordinate.  Over a prestack
with a strongly initial dg point its base change keeps sheaves orthogonal to connective sheaves
orthogonal to them, as the fibre product is the locus in the product with the line where the
difference of the coordinate and the point is nilpotent.  So the left adjoints of pullback along
the base changes of `q` keep connective sheaves connective, and for a prestack `X` over the de
Rham line pullback along a map out of `X` keeps this orthogonality as soon as pullback on to the
base change of `q` does.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_line_snd`: over an affine;
* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_of_line`: the test on the chart.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
    InfinityCat.MarkedPair
  MonoidalCategory CartesianMonoidalCategory CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y U : Prestack k}

/-- A sheaf is orthogonal to connective sheaves if a faithful pullback of it is. -/
theorem IsOrthogonalToConnective.of_faithful (κ : X ⟶ Y) [(sheafPullback κ).Faithful]
    {M : qcohHo.obj (op Y)} (h : IsOrthogonalToConnective ((sheafPullback κ).obj M)) :
    IsOrthogonalToConnective M := fun _ hN =>
  have := h _ (connectiveHo_pullback κ hN)
  ⟨fun _ _ => (sheafPullback κ).map_injective (Subsingleton.elim _ _)⟩

variable (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
    (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
  (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
    LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
  (hτ : Function.Bijective
    (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
      Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)))

include hq hτ

/-- **Pullback to the base change of the line over an affine keeps orthogonality to connective
sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_line_snd
    (t : U ⟶ (ClassicalPrestack.affineLine k).deRham) {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {M : qcohHo.obj (op U)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (fibreProduct.snd q t)).obj M) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hT := isEquivalence_toAnimated (k := k)
  have hV : IsDiscreteLeftFibration (ClassicalPrestack.affineLine k).deRham.proj :=
    isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))
  let P := polynomialDGAlgebra k 1
  let V := Spec ((toAnimated k).app _ (algebraVertex P))
  let W := fibreProduct (toPoint V) (toPoint U)
  let p₁ := fibreProduct.fst (toPoint V) (toPoint U)
  let p₂ := fibreProduct.snd (toPoint V) (toPoint U)
  let x := Spec.dgIdentityPoint (algebraVertex P)
  have hx : IsStronglyInitial x :=
    isStronglyInitial_dgPoint_of_point hT V (InfinityCat.HomInitial.isStronglyInitial_identity _)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra U).app _ y)
  obtain ⟨b, hb⟩ := LinePoints.exists_eq_pointAt (R := R) (y := (dgPointsMap t).app _ y)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra t) (op ⦋0⦌)) y).trans
      hR.symm)
  obtain ⟨z, hz, ⟨η₂, hη₂⟩, η₁, hη₁⟩ :=
    exists_isStronglyInitial_dgPoints_product V U hx hy (P := P) (R := R) rfl hR.symm
  let T := tensorSemifree R P
  let c₁ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorRight R.1 P.1) τ
  let c₂ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorLeft R.1 P.1) b
  let f : zeroCycles T.1 := LineKoszul.difference R.1 (τ.1 : MvPolynomial (Fin 1) k) b
  have hzT : (dgPoints.algebra W).app _ z = algebraVertex T := by
    rw [← app_app_eq_of_section (dgPointsMap_algebra p₂) z]
    exact (η₂.map (dgPoints.algebra U)).tgt_eq.symm.trans ((congrArg _ hη₂).trans
      (algebraEdge (R := R) (S := T) (CommDGAlgCat.tensorLeft R.1 P.1)).tgt_eq)
  have hdiff : ∀ {S' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (χ : T.1 ⟶ S'.1) (a : Fin 1),
      zeroCyclesMap χ (![f] a) = zeroCyclesMap χ c₁ - zeroCyclesMap χ c₂ := fun χ a => by
    rw [Matrix.cons_val_fin_one, show f = c₁ - c₂ from rfl, map_sub]
  have himg : ∀ (y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y')
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
      (dgPointsMap (p₁ ≫ q)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₁) ∧
        (dgPointsMap (p₂ ≫ t)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₂) :=
    fun y' g S' χ hg => ⟨dgPointsMap_comp_eq_pointAt p₁ q hq η₁ hη₁ g hg,
      dgPointsMap_comp_eq_pointAt p₂ t hb η₂ hη₂ g hg⟩
  -- the slice at the Koszul algebra maps into the pairs with the same image
  have hl : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  obtain ⟨e, he, hea⟩ := hl.exists_lift_edge z
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge
    ((algebraEdge _).src_eq.trans hzT.symm)
  obtain ⟨v', hv'⟩ : ∃ v', (dgPoints W : SSet.{u + 1}).δ 0 e = v' := ⟨_, rfl⟩
  let α : SSet.Edge z v' := SSet.Edge.mk e he hv'
  have hS : ∀ (y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y')
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
        (y' ∈ dgPointsIn (sameImage q t) ↔ ∀ a : Fin 1,
          IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] a)))) :=
    fun y' g S' χ hg => by
      obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
      rw [mem_dgPointsIn_sameImage_iff, h₁, h₂, LinePoints.pointAt_eq_iff, Fin.forall_fin_one,
        hdiff, ← neg_sub (zeroCyclesMap χ c₁), map_neg, isNilpotent_neg_iff]
  have hvS : v' ∈ dgPointsIn (sameImage q t) :=
    (hS v' α (koszulSemifree ![f]) (koszulIncl ![f]) hea).2 fun a =>
      (toZeroHomology_koszulIncl ![f] a).symm ▸ IsNilpotent.zero
  let j := pointSlice.toBase W v'.1.1
  have hjS : ∀ p : (pointSlice W v'.1.1).points _⦋0⦌, (Hom.points j).app _ p ∈ sameImage q t :=
    fun p => by
      have := pointSlice.quasicategory_base W
      obtain ⟨g⟩ := (HomInitial.isStronglyInitial_identity (X := W.points) v'.1.1).nonempty_edge p
      exact sameImage_closed hV _ _ (g.map (Hom.points j))
        (Set.mem_of_eq_of_mem (pointSlice.toBase_identityPoint W v'.1.1) hvS)
  let j' : pointSlice W v'.1.1 ⟶ subprestack _ (sameImage_closed (q := q) (t := t) hV) :=
    ObjectProperty.homMk (Over.homMk
      (SSet.Subcomplex.lift (Hom.points j) (range_le_fullSubcomplex _ hjS))
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (Over.w j.hom)))
  have hj' : j' ≫ subprestackMap _ (sameImage_closed (q := q) (t := t) hV) = j :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (SSet.Subcomplex.lift_ι (Hom.points j) (range_le_fullSubcomplex _ hjS)))
  have hlocus := isOrthogonalToConnective_sheafPullback_koszulLocus (φ := p₂) hz α hea
    (sameImage_closed (q := q) (t := t) hV) hS (O := unitDifference (p₁ ≫ q) (p₂ ≫ t))
    (fun y' g S' χ hg => by
      obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
      rw [mem_unitDifference_iff h₁ h₂, Set.range_unique, Ideal.span_singleton_eq_top, hdiff])
    j' (pointSlice.isStronglyInitial_identityDGPoint W v' hT)
    (by rw [hj']; exact pointSlice.dgPointsMap_identityDGPoint W v')
    (isStronglyInitial_dgPointsMap_of_isHomologyBijective p₂ hy η₂ hη₂ α hea
      (isHomologyBijective_tensorLeft_koszulIncl (R := R.1)
        (LinePoints.bijective_aeval_of_residue τ hτ) b)) hM
  -- the pairs with the same image are the fibre product
  let ι := subprestackMap _ (sameImage_closed (q := q) (t := t) hV)
  have sq := isPullback_sameImage (q := q) (t := t) hV
  have w : (ι ≫ p₁) ≫ q = (ι ≫ p₂) ≫ t := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  let κ := fibreProduct.lift (ι ≫ p₁) (ι ≫ p₂) w
  have hd := fibreProduct.isPullback_of_discrete hV q t
  have hκ : Hom.points κ = (sq.isoIsPullback _ _ hd).hom :=
    hd.hom_ext
      ((congrArg Hom.points (fibreProduct.lift_fst (ι ≫ p₁) (ι ≫ p₂) w)).trans
        (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
      ((congrArg Hom.points (fibreProduct.lift_snd (ι ≫ p₁) (ι ≫ p₂) w)).trans
        (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)
  have : IsIso (Hom.points κ) := hκ ▸ inferInstance
  have : (sheafPullback κ).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp κ (MorphismProperty.of_isIso _ (Hom.points κ))
  rw [← fibreProduct.lift_snd (ι ≫ p₁) (ι ≫ p₂) w, sheafPullback_comp] at hlocus
  exact IsOrthogonalToConnective.of_faithful κ hlocus

/-- **Orthogonality to connective sheaves is tested on the base change of the line**: for a map
`f` out of a prestack over the de Rham line. -/
theorem isOrthogonalToConnective_sheafPullback_of_line
    (π : X ⟶ (ClassicalPrestack.affineLine k).deRham) (f : X ⟶ U) {M : qcohHo.obj (op U)}
    (hM : IsOrthogonalToConnective ((sheafPullback (fibreProduct.snd q π ≫ f)).obj M)) :
    IsOrthogonalToConnective ((sheafPullback f).obj M) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨hshift, _, _, _, _, _, _, htri, hcop, hpres, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hline := isUniversallyLeftAdjointable_lineToDeRham q τ hq hτ
  have hla := hline.isLeftAdjointableAt_field π
  let a := fibreProduct.toPathReplacement q π
  let s := fibreProduct.snd (𝟙 _) π
  let i := pathReplacement.incl π
  have : (sheafPullback i).IsEquivalence := isEquivalence_qcohHo_map_incl π
  have : (sheafPullback s).IsEquivalence :=
    isEquivalence_sheafPullback_of_section s i (pathReplacement.incl_snd π)
  -- sheaves with universal arrows from connective ones are connective
  have huniv : ∀ b, connectiveHo _ b → ∃ (N : qcohHo.obj (op (pathReplacement π)))
      (η : b ⟶ (sheafPullback a).obj N), (sheafPullback a).IsUniversalArrowTo η ∧
        connectiveHo _ (((sheafPullback a).obj N)⟦(1 : ℤ)⟧) := fun b hb => by
    obtain ⟨N, η, hη, hk⟩ := hla b
    have hN : connectiveHo X ((sheafPullback i).obj N) := fun y => by
      let r := pointSlice.toBase X y.1.1
      let o := pointSlice.identityDGPoint X y
      have ho : IsStronglyInitial o := pointSlice.isStronglyInitial_identityDGPoint X y hT
      let v := fibreProduct.mapRight (𝟙 _) r (rfl : r ≫ π = r ≫ π)
      let i' := pathReplacement.incl (r ≫ π)
      let s' := fibreProduct.snd (𝟙 _) (r ≫ π)
      have : (sheafPullback i').IsEquivalence := isEquivalence_qcohHo_map_incl (r ≫ π)
      have hsi : sheafPullback s' ⋙ sheafPullback i' = 𝟭 _ := by
        rw [← sheafPullback_comp, pathReplacement.incl_snd, sheafPullback_id]
      have hNr : connectiveHo _ ((sheafPullback i').obj ((sheafPullback v).obj N)) := by
        refine connectiveHo_of_forall_orthogonal ho fun M' hM' => ?_
        have h' : IsOrthogonalToConnective ((sheafPullback
            (fibreProduct.toPathReplacement q (r ≫ π))).obj ((sheafPullback s').obj M')) := by
          rw [← Functor.comp_obj, ← sheafPullback_comp, fibreProduct.toPathReplacement_snd]
          exact isOrthogonalToConnective_sheafPullback_line_snd q τ hq hτ (r ≫ π) ho hM'
        have := h' _ (connectiveHo_pullback (fibreProduct.mapRight q r rfl) hb)
        have : Subsingleton ((sheafPullback v).obj N ⟶ (sheafPullback s').obj M') :=
          ⟨fun g g' => (hk _ r _ rfl _).1 (Subsingleton.elim _ _)⟩
        let e : (sheafPullback i').obj ((sheafPullback s').obj M') ≅ M' :=
          eqToIso (Functor.congr_obj hsi M')
        exact ⟨fun g g' => (cancel_mono e.inv).1 ((Functor.map_preimage (sheafPullback i') _).symm
          |>.trans ((congrArg (sheafPullback i').map (Subsingleton.elim _ _)).trans
            (Functor.map_preimage (sheafPullback i') _)))⟩
      have hri : sheafPullback v ⋙ sheafPullback i' = sheafPullback i ⋙ sheafPullback r := by
        rw [← sheafPullback_comp, ← sheafPullback_comp, fibreProduct.incl_mapRight]
      rw [← Functor.comp_obj, hri] at hNr
      intro a' n hn
      revert a'
      refine (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
        ((valueTuple_pullback r ((sheafPullback i).obj N).as.as o).trans
          (congrArg _ (pointSlice.dgPointsMap_identityDGPoint X y)))).mp fun a' => hNr o a' n hn
    have hN' : connectiveHo _ N := by
      refine (connectiveHo _).prop_of_iso ?_ (connectiveHo_pullback s hN)
      refine (sheafPullback i).preimageIso (eqToIso (Functor.congr_obj
        (F := sheafPullback s ⋙ sheafPullback i) (G := 𝟭 _) ?_ _))
      rw [← sheafPullback_comp, pathReplacement.incl_snd, sheafPullback_id]
    have hb' := connectiveHo_pullback a hN'
    refine ⟨N, η, hη, fun y c n hn => ?_⟩
    let : HasShift (hoFunctor.obj (QCoh (fibreProduct q π) : SSet.{u + 1})) ℤ := hshift _
    obtain ⟨ψ, -⟩ := hψ (fibreProduct q π)
    exact (homologyVanishes_valueTuple_shift_iff ψ _ y 1 n).2
      (fun c' => hb' y c' _ (by omega)) c
  have hcons : ∀ N, IsZero ((sheafPullback a).obj N) → IsZero N := by
    have key : ∀ (r : _ ⟶ (ClassicalPrestack.affineLine k).deRham) (h : q ≫ 𝟙 _ = r) (N),
        IsZero ((sheafPullback (fibreProduct.mapLeft (g := π) q h)).obj N) → IsZero N := by
      rintro r rfl N hN
      exact isZero_of_pullback_mapLeft_line q τ hq hτ (𝟙 _) π
        (fun T => isStableCategory_qcoh T)
        (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
          exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
          exists_adjunction_baseChange T).2.2) N hN
    have ha : a = fibreProduct.mapLeft q (Category.comp_id q) := by
      refine fibreProduct.hom_ext ?_ ?_ ?_ <;>
        simp [a, fibreProduct.toPathReplacement_fst, fibreProduct.mapLeft_fst,
          fibreProduct.toPathReplacement_snd, fibreProduct.mapLeft_snd,
          fibreProduct.toPathReplacement_path, fibreProduct.mapLeft_path]
    exact fun N hN => key q (Category.comp_id q) N (ha ▸ hN)
  have hGM : (connectiveHo _).rightOrthogonal
      ((sheafPullback a).obj ((sheafPullback (s ≫ f)).obj M)) := fun N g hN => by
    have h : IsOrthogonalToConnective
        ((sheafPullback a).obj ((sheafPullback (s ≫ f)).obj M)) := by
      rw [← Functor.comp_obj, ← sheafPullback_comp, ← Category.assoc,
        fibreProduct.toPathReplacement_snd]
      exact hM
    have := h N hN
    exact Subsingleton.elim _ _
  have key := rightOrthogonal_inverseImage_of_universalArrows.{u} (sheafPullback a)
    (connectiveHo _) hcons huniv hGM
  rw [sheafPullback_comp] at key
  refine IsOrthogonalToConnective.of_faithful s fun N hN => ⟨fun g g' => ?_⟩
  exact (key g (connectiveHo_pullback a hN)).trans (key g' (connectiveHo_pullback a hN)).symm

end LanglandsSpectral

end
