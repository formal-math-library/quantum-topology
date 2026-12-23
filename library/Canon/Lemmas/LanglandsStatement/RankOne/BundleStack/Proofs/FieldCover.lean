import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.Proofs.LimitDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FlatGroundCover
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoverLocality

/-!
# Classes of sheaves after an extension of the ground field

The stack of single modules does not see the difference between a prestack and its points over
algebras under a faithfully flat one.  Over a field the resolution of an algebra that is not zero
is faithfully flat.  So for a prestack `U` with a point over such an algebra, for instance the
spectrum of an extension of the ground field, pullback of classes of sheaves along `f` is bijective
if all derived stacks are local along `f × U`.

## Main results

* `LanglandsSpectral.RankOne.isLocalAlong_fullPoints`: the stack of single modules.
* `LanglandsSpectral.RankOne.bijective_pullbackClass_of_prodMap`: classes of sheaves.
* `LanglandsSpectral.RankOne.bijective_pullbackClass_of_prod_spec`: extensions of the field.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack
open LanglandsSpectral.LineBundleMaps ClassicalLanglands
open InfinityCat.LeftLocalization (sub subι)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {S : Prestack k} {Φ : singleModuleFamilies k ⟶ S.points} {R : (semifreeAlgebras k).Obj}

/-- The stack of single modules is local along sets of dg points. -/
theorem isLocalAlong_dgPoints (hΦ : InfinityCat.IsEquivalence Φ)
    (hΦp : Φ ≫ S.proj = familiesProj k ≫ toAnimated k) (η : groundAlgebra k ⟶ R.1)
    (hη : CommDGAlgCat.IsFaithfullyFlatMap η) (Y : Prestack k)
    {W : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)}
    (hW : ∀ {a b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}, Edge a b → a ∈ W → b ∈ W)
    (h : ∀ y, Nonempty (Edge (algebraVertex R) ((dgPoints.algebra Y).app _ y)) → y ∈ W) :
    IsLocalAlong (Over.homMk (InfinityCat.fullSubcomplex _ W).ι rfl :
      Over.mk ((InfinityCat.fullSubcomplex _ W).ι ≫ dgPoints.algebra Y ≫ toAnimated k) ⟶
        Over.mk (dgPoints.algebra Y ≫ toAnimated k)) S.obj := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hp : SSet.leftFibrations (familiesProj k) :=
    leftFibrations_markedFamiliesProj hq (singlePosition k) Δ[0]
  have ha (Z : Prestack k) : SSet.leftFibrations (dgPoints.algebra Z) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Z)
      Z.property
  have sq := isPullback_dgPoints S
  let Φ' : Over.mk (familiesProj k) ⟶ Over.mk (dgPoints.algebra S) :=
    Over.homMk (sq.lift Φ _ hΦp) (sq.lift_snd _ _ _)
  have hΦ' : Φ'.left ≫ pointOf S = Φ := sq.lift_fst _ _ _
  obtain ⟨ψ, hψ⟩ := IsEquivalenceOver.exists_overHom_inverse (e := Φ') hp (ha S)
    (InfinityCat.IsEquivalence.isEquivalenceOver
      (InfinityCat.IsEquivalence.of_comp_right (isEquivalence_pointOf S) (hΦ'.symm ▸ hΦ))
      (leftFibrations.isCoCartesianFibration hp) (leftFibrations.isCoCartesianFibration (ha S))
      (Over.w Φ'))
  exact (isLocalAlong_pullback_iff sq _ _).1 (isLocalAlong_of_isEquivalenceOver _ (ha S) hp ψ hψ
    (isLocalAlong_of_restricts hp (MarkedPair.Descends.restricts_markedFamilies hq
      (descends_of_pointsUnder η hη (ha Y) hW h) Δ[0])))

/-- The stack of single modules is local along sets of points. -/
theorem isLocalAlong_fullPoints (hΦ : InfinityCat.IsEquivalence Φ)
    (hΦp : Φ ≫ S.proj = familiesProj k ≫ toAnimated k) (η : groundAlgebra k ⟶ R.1)
    (hη : CommDGAlgCat.IsFaithfullyFlatMap η) (Y : Prestack k) {V : Set (Y.points _⦋0⦌)}
    (hV : ∀ {a b : Y.points _⦋0⦌}, Edge a b → a ∈ V → b ∈ V)
    (h : ∀ y, Nonempty (Edge ((toAnimated k).app _ (algebraVertex R)) (Y.proj.app _ y)) → y ∈ V) :
    IsLocalAlong (subι Y.proj (InfinityCat.fullSubcomplex Y.points V)) S.obj := by
  have := animatedAlgebras.quasicategory k
  have sq := isPullback_dgPoints Y
  have hw (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : Y.proj.app _ ((pointOf Y).app _ z) =
      (toAnimated k).app _ ((dgPoints.algebra Y).app _ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z
  obtain ⟨j, hj, sqj⟩ := exists_isPullback_fullSubcomplex_preimage (pointOf Y) V
  have hd := isLocalAlong_dgPoints hΦ hΦp η hη Y (W := {z | (pointOf Y).app _ z ∈ V})
    (fun e ha => hV (e.map (pointOf Y)) ha) fun z hz => by
      obtain ⟨e⟩ := hz
      exact h _ ⟨(e.map (toAnimated k)).ofEq rfl (hw z).symm⟩
  have hι : SSet.leftFibrations ((InfinityCat.fullSubcomplex Y.points V).ι ≫ Y.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (LeftLocalization.leftFibrations_fullSubcomplex_ι V hV) Y.property
  have hje : InfinityCat.IsEquivalence j := by
    obtain ⟨-, -, G, -, h₂⟩ := id (isEquivalence_toAnimated k)
    exact ((leftFibrations.isCoCartesianFibration hι).exists_isEquivalence_lift_of_isPullback
      (sqj.flip.paste_vert sq) (isEquivalence_toAnimated k) h₂.symm).1
  let P : Over.mk (dgPoints.algebra Y ≫ toAnimated k) ⟶ Y.obj := Over.homMk (pointOf Y) sq.w
  let J : Over.mk ((InfinityCat.fullSubcomplex _ {z | (pointOf Y).app _ z ∈ V}).ι ≫
      dgPoints.algebra Y ≫ toAnimated k) ⟶ sub Y.proj (InfinityCat.fullSubcomplex Y.points V) :=
    Over.homMk j (by
      change j ≫ (InfinityCat.fullSubcomplex Y.points V).ι ≫ Y.proj = _
      rw [← Category.assoc, hj, Category.assoc, sq.w]
      rfl)
  have e : J ≫ subι Y.proj (InfinityCat.fullSubcomplex Y.points V) = Over.homMk
      (InfinityCat.fullSubcomplex _ {z | (pointOf Y).app _ z ∈ V}).ι rfl ≫ P := by
    ext1
    exact hj
  refine (isLocalAlong_of_isEquivalence J hje S.property).of_comp_left ?_
  rw [e]
  exact hd.comp (isLocalAlong_of_isEquivalence P (isEquivalence_pointOf Y) S.property)

/-- Pullback of classes along `f` is bijective if all derived stacks are local along `f × U` for a
prestack `U` with a point over a faithfully flat algebra. -/
theorem bijective_pullbackClass_of_prodMap_of_mem {Y Y' U : Prestack k} (η : groundAlgebra k ⟶ R.1)
    (hη : CommDGAlgCat.IsFaithfullyFlatMap η)
    (hR : (toAnimated k).app _ (algebraVertex R) ∈ imageVertices U.proj) {f : Y' ⟶ Y}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (prod.map f (𝟙 U)).hom V) : Function.Bijective (pullbackClass f) := by
  obtain ⟨S₀, -, Φ, hS, hΦ, hΦp, -⟩ := exists_singleModuleStack_loops k
  refine bijective_pullbackClass_of_singleModules (S := ⟨S₀, hS.1⟩) hΦ hΦp
    (isLocalAlong_of_prodMap U h hS fun Z => isLocalAlong_fullPoints (S := ⟨S₀, hS.1⟩) hΦ hΦp η hη Z
      (fun e he => imageVertices_of_edge (leftFibrations_points_prodFst Z U) e he) fun y hy => ?_)
  obtain ⟨e⟩ := hy
  obtain ⟨u', hu'⟩ := imageVertices_of_edge U.property e hR
  obtain ⟨w, hw, -⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback Z.proj U.proj).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) y u' hu'.symm
  exact ⟨w, hw⟩

/-- A prestack that receives a map from a prestack in groupoids has points over the resolutions of
the algebras of the points of the latter. -/
theorem toAnimated_resolvedObj_mem_imageVertices {U : Prestack k} {V : ClassicalPrestack k}
    (v : V.obj) (γ : V.toPrestack ⟶ U) :
    (toAnimated k).app _ (algebraVertex (resolvedObj k (V.p.obj v))) ∈ imageVertices U.proj := by
  let φ := V.toPrestackUnit ≫ γ.hom
  obtain ⟨e, -⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edge
    (nerveEquiv.symm (V.p.obj v))
  refine imageVertices_of_edge U.property (e.ofEq ?_ (resolvedPoints_app_vertex _))
    ⟨φ.left.app _ (nerveEquiv.symm v), rfl⟩
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w φ) (op ⦋0⦌))
    (nerveEquiv.symm v)).symm
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)

/-- Pullback of classes along `f` is bijective if all derived stacks are local along `f × U` and a
prestack in groupoids with a point over an algebra that is not zero maps to `U`. -/
theorem bijective_pullbackClass_of_prodMap {Y Y' U : Prestack k} {V : ClassicalPrestack k}
    (v : V.obj) [Nontrivial (V.p.obj v)] (γ : V.toPrestack ⟶ U) {f : Y' ⟶ Y}
    (h : ∀ W : Over (animatedAlgebras k), IsDerivedStack W →
      IsLocalAlong (prod.map f (𝟙 U)).hom W) : Function.Bijective (pullbackClass f) :=
  bijective_pullbackClass_of_prodMap_of_mem (groundMap _ _ Function.bijective_id)
    (isFaithfullyFlatMap_resolvedObj _ _) (toAnimated_resolvedObj_mem_imageVertices v γ) h

/-- **Classes of sheaves after an extension of the ground field**: pullback of classes along `f` is
bijective if all derived stacks are local along `f × U`, where the spectrum of an extension of the
ground field maps to `U`. -/
theorem bijective_pullbackClass_of_prod_spec {K : Type u} [Field K] [Algebra k K]
    {Y Y' U : Prestack k} (γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ U) {f : Y' ⟶ Y}
    (h : ∀ W : Over (animatedAlgebras k), IsDerivedStack W →
      IsLocalAlong (prod.map f (𝟙 U)).hom W) : Function.Bijective (pullbackClass f) :=
  let v : (schemePrestack (Picard.specOver k K)).obj := ⟨CommAlgCat.of k K, 𝟙 _⟩
  have : Nontrivial ((schemePrestack (Picard.specOver k K)).p.obj v) :=
    inferInstanceAs (Nontrivial K)
  bijective_pullbackClass_of_prodMap v γ h

end LanglandsSpectral.RankOne

end
