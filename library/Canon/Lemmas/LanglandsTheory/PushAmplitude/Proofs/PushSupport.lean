import Canon.Lemmas.DerivedGeometry.ShiftInverse
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect

/-!
# The support of a push of crystals

A crystal on a scheme that is zero at the field points outside a locally closed subset pushes
along a universally left adjointable map to a crystal zero at the field points outside the image
of the subset: over the points outside the image base change makes the push universal out of a
crystal that is zero at all points.

## Main results

* `LanglandsTheory.vanishesOff_image_of_isUniversalArrowTo`: the support of a push;
* `LanglandsTheory.vanishesOff_image_of_isProper`: the case of proper maps.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- A universal arrow out of a zero object ends in a zero object. -/
theorem isZero_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) (hM : IsZero M) {Z : D}
    (hZ : IsZero Z) : IsZero N :=
  hZ.of_iso ⟨hZ.from_ N, hZ.to_ N, (hη N).1 (hM.eq_of_src _ _), hZ.eq_of_src _ _⟩

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A point of the path replacement of a map starts at the target of an edge out of the image of
its end. -/
theorem nonempty_edge_pathReplacement_proj {U V : Prestack k} (g : U ⟶ V)
    (q : (pathReplacement g).points _⦋0⦌) :
    Nonempty (SSet.Edge
      ((Hom.points g).app _ ((Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q))
      ((Hom.points (pathReplacement.proj g)).app _ q)) := by
  let u₀ := (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q
  let q' := (Hom.points (pathReplacement.incl g)).app _ u₀
  have hw : g ≫ 𝟙 V = 𝟙 U ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  have hq' : (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q' =
      (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q :=
    congrArg (fun φ : U ⟶ U => (Hom.points φ).app _ u₀) (fibreProduct.lift_snd g (𝟙 U) hw)
  obtain ⟨e, -⟩ := exists_edge_lift_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property) (a := q') (b := q)
    ((SSet.Edge.id _).ofEq hq'.symm rfl)
  exact ⟨(e.map (Hom.points (pathReplacement.proj g))).ofEq
    (congrArg (fun φ : U ⟶ V => (Hom.points φ).app _ u₀) (fibreProduct.lift_fst g (𝟙 U) hw)) rfl⟩

/-- **The push of a crystal without values outside a locally closed subset has none outside the
image of the subset.** -/
theorem vanishesOff_image_of_isUniversalArrowTo {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [LocallyOfFiniteType X.hom]
    (hf : IsUniversallyLeftAdjointable ((schemeDeRham k).map f)) {U : Set X.left}
    (hU : IsLocallyClosed U) {C : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hC : vanishesOff X U C) {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    {η : C ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η) :
    vanishesOff Y (f.left '' U) N := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = C :=
    SSet.Truncated.HomotopyCategory.mk_surjective C
  obtain ⟨G, rfl⟩ : ∃ G : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj G : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) = N :=
    SSet.Truncated.HomotopyCategory.mk_surjective N
  refine (vanishesOff_hoObj_iff G).2 fun R p hp _ hpT d => ?_
  let W := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)
  let T := Kashiwara.deRhamSet W {z | ClosedSupport.pointRange z ⊆ (f.left '' U)ᶜ}
  have hT : ∀ a b, SSet.Edge a b → a ∈ T → b ∈ T := fun a b g ha =>
    (ClosedSupport.pointRange_subset
      (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints W)))).trans ha
  let c : subprestack _ hT ⟶ (schemeDeRham k).obj Y := subprestackMap _ hT
  let φ := (schemeDeRham k).map f
  -- every point of the path replacement starts outside the image
  have hproj : ∀ q : (pathReplacement c).points _⦋0⦌,
      (Hom.points (pathReplacement.proj c)).app _ q ∈ T := fun q => by
    obtain ⟨e⟩ := nonempty_edge_pathReplacement_proj c q
    exact hT _ _ e ((vertex_mem_fullSubcomplex_iff _).1
      ((Hom.points (fibreProduct.snd (𝟙 _) c)).app _ q).2)
  have := quasicategory_dgAlgebra k
  have hdet := fun Z : Prestack k => (qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Z).2.2
  -- the crystal is zero on the fibre product
  have h₀ : IsZero ((sheafPullback (fibreProduct.fst φ c)).obj
      (SSet.hoObj F : qcohHo.obj (op ((schemeDeRham k).obj X)))) := by
    refine (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _) (hdet _)
      ((underlyingPullback (fibreProduct.fst φ c)).app _ F)).2 fun y n =>
      forall_homologyVanishes_pullback _ F y n (forall_homologyVanishes_of_outside hU F
        ((vanishesOff_hoObj_iff F).1 hC) ?_ n)
    have he : (dgPointsMap φ).app _ ((dgPointsMap (fibreProduct.fst φ c)).app _ y) =
        (dgPointsMap (pathReplacement.proj c)).app _
          ((dgPointsMap (fibreProduct.toPathReplacement φ c)).app _ y) := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← dgPointsMap_comp,
        ← dgPointsMap_comp, fibreProduct.toPathReplacement_proj]
    have hmem : (dgPointsMap φ).app _ ((dgPointsMap (fibreProduct.fst φ c)).app _ y) ∈
        dgPointsIn T :=
      he ▸ hproj ((dgPointsMap (fibreProduct.toPathReplacement φ c)).app _ y).1.1
    intro x hx hxU
    exact hmem (show f.left x ∈ _ from
      (pointRange_classicalPointAt_dgPointsMap f _).symm ▸ ⟨x, hx, rfl⟩) ⟨x, hxU, rfl⟩
  -- so its push pulled back to the path replacement is zero
  obtain ⟨o, ho⟩ := (isStableCategory_qcoh (pathReplacement c)).exists_zero
  have := (isStableCategory_qcoh (pathReplacement c)).quasicategory
  have hN : IsZero ((sheafPullback (pathReplacement.proj c)).obj
      (SSet.hoObj G : qcohHo.obj (op ((schemeDeRham k).obj Y)))) :=
    isZero_of_isUniversalArrowTo (hf.isKeptUniversal_proj η hη c) h₀ (InfinityCat.isZero_hoObj ho)
  let p' : (InfinityCat.fullSubcomplex (dgPoints ((schemeDeRham k).obj Y) : SSet.{u + 1})
      (dgPointsIn T) : SSet.{u + 1}) _⦋0⦌ := ⟨p, (vertex_mem_fullSubcomplex_iff _).2 hpT⟩
  let x := (subprestack.dgPointsIso hT).inv.app _ p'
  have hx : (dgPointsMap c).app _ x = p := by
    change (dgPointsMap (subprestackMap _ hT)).app _ x = p
    rw [← subprestack.dgPointsIso_hom_ι hT]
    exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hT) _ p')
  have hxq : (dgPointsMap (pathReplacement.proj c)).app _
      ((dgPointsMap (pathReplacement.incl c)).app _ x) = p := by
    rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp,
      show pathReplacement.incl c ≫ pathReplacement.proj c = c from fibreProduct.lift_fst c (𝟙 _)
        ((Category.comp_id c).trans (Category.id_comp c).symm), hx]
  have hv := (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _) (hdet _)
    ((underlyingPullback (pathReplacement.proj c)).app _ G)).1 hN
    ((dgPointsMap (pathReplacement.incl c)).app _ x) d
  rw [valueTuple_pullback (pathReplacement.proj c) G, hxq] at hv
  exact hv

/-- **Pushing along a proper map sends the locus to its image.** -/
theorem vanishesOff_image_of_isProper {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [IsProper f.left] (hY : IsSeparatedFiniteType Y) {U : Set X.left} (hU : IsLocallyClosed U)
    {C : qcohHo.obj (op ((schemeDeRham k).obj X))} (hC : vanishesOff X U C)
    {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    {η : C ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η) :
    vanishesOff Y (f.left '' U) N :=
  have := (IsSeparatedFiniteType.of_isProper f hY).2.1
  vanishesOff_image_of_isUniversalArrowTo f
    (isUniversallyLeftAdjointable_schemeDeRham_of_isProper f hY) hU hC hη

end LanglandsTheory

end
