import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FrameData
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.TransformationOfIdentity
import Canon.Lemmas.LanglandsTheory.Tori.DoubleCoverBijection
import Canon.Lemmas.LanglandsTheory.Tori.SignCover
import Canon.Lemmas.LanglandsTheory.Tori.TransformationPullback

/-!
# Base change along the roots of a trivialisation

The roots of a trivialisation form a double cover of the points of the gerbe of square roots that
have one.  Its de Rham prestack is a product with that of the square roots of one over slices, so
pushforward of D-modules exists and satisfies base change.  As the pairs of roots are two copies
of the roots, a map into the pullback of a pushforward is a pair of maps, read by the counit and by
the counit after the action of `-1`.

## Main results

* `LanglandsTheory.isSliceProduct_rootProj`: the product over slices.
* `LanglandsTheory.exists_terminalArrow_rootProj`: pushforward with its decomposition.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open LanglandsSpectral (rootedGerbe rootBundle rootProj rootPairsFst rootPairsSnd rootsIso
  rootPairs unitRoots negTransformation signSection_one_comp_snd)
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace LanglandsTheory

section General

variable {k : Type u} [CommRing k]

/-- The values at a vertex of two equal composites. -/
theorem app_app_eq_of_comp_eq {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') (b : A _⦋0⦌) : g.app _ (f.app _ b) = g'.app _ (f'.app _ b) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) b

/-- Morphisms of prestacks in groupoids with equal functors have equal maps of de Rham
prestacks. -/
theorem deRhamMap_eq_of_toFunctor_eq {S T : ClassicalPrestack k}
    {f g : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : f.toFunctor = g.toFunctor) :
    deRhamMap f = deRhamMap g := by
  cases f; cases g; cases h; rfl

/-- The map of de Rham prestacks of the identity is the identity. -/
theorem deRhamMap_based_id (X : ClassicalPrestack k) :
    deRhamMap (BasedFunctor.id X.toBasedCategory) = 𝟙 X.deRham :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

variable [Algebra ℚ k] {A B C : ClassicalPrestack k}

/-- Pullback of D-modules on homotopy categories. -/
abbrev hoPullback (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    hoFunctor.obj (Prestack.QCoh B.deRham : SSet.{u + 1}) ⥤
      hoFunctor.obj (Prestack.QCoh A.deRham : SSet.{u + 1}) :=
  (hoFunctor.map (dmodPullback F)).toFunctor

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem dmodPullback_comp_eq (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    dmodPullback (F.comp G) = dmodPullback G ≫ dmodPullback F :=
  (congrArg Prestack.underlyingPullback (show deRhamMap (F.comp G) =
    deRhamMap F ≫ deRhamMap G from rfl)).trans (Prestack.underlyingPullback_comp _ _)

/-- Pullback along the identity is the identity. -/
theorem dmodPullback_based_id (X : ClassicalPrestack k) :
    dmodPullback (BasedFunctor.id X.toBasedCategory) = 𝟙 _ :=
  (congrArg Prestack.underlyingPullback (deRhamMap_based_id X)).trans
    (Prestack.underlyingPullback_id _)

/-- In homotopy categories pullback along a composite is the composite of the pullbacks. -/
theorem hoPullback_comp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    hoPullback G ⋙ hoPullback F = hoPullback (F.comp G) :=
  (congrArg Cat.Hom.toFunctor (((congrArg hoFunctor.map (dmodPullback_comp_eq F G)).trans
    (hoFunctor.map_comp _ _)))).symm

/-- In homotopy categories pullback along a morphism with the functor of the identity is the
identity. -/
theorem hoPullback_eq_id {F : A.toBasedCategory ⥤ᵇ A.toBasedCategory}
    (h : F.toFunctor = 𝟭 A.obj) : hoPullback F = 𝟭 _ := by
  have hd : dmodPullback F = 𝟙 _ :=
    (congrArg Prestack.underlyingPullback
      (deRhamMap_eq_of_toFunctor_eq (g := BasedFunctor.id A.toBasedCategory) h)).trans
      (dmodPullback_based_id A)
  exact (congrArg (fun f => (hoFunctor.map f).toFunctor) hd).trans
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))

/-- **A transformation from the identity to a map of prestacks is an isomorphism of inverse
images.** Where it comes from an element of the centre the isomorphism is the action of it. -/
theorem exists_iso_hoPullback_of_transformation {k : Type u} [Field k] [CharZero k]
    {U Z : ClassicalPrestack k} {T : U.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (N : (BasedFunctor.id U.toBasedCategory).toFunctor ⟶ T.toFunctor)
    (hN : transformationFunctor N ⋙ U.p = CategoryTheory.Prod.snd _ _ ⋙ U.p)
    {π : U.toBasedCategory ⥤ᵇ Z.toBasedCategory} {β : Z.baseCenter}
    (hΦ : transformationFunctor N ⋙ π.toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj Z.baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) β).prod π.toFunctor ⋙ Z.centreFunctor) :
    ∃ ν : 𝟭 (hoFunctor.obj (Prestack.QCoh U.deRham : SSet.{u + 1})) ≅ hoPullback T,
      ∀ b : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌,
        ∃ p, ν.hom.app ((hoPullback π).obj (SSet.hoObj b)) =
          (hoPullback π).map (edgeHoClass (MonoidAction.actEdge Z.centreAction
            Z.lift_basePoint_centreAction β b)) ≫ eqToHom p := by
  have := (Prestack.isStableCategory_qcoh U.deRham).quasicategory
  have := quasicategory_dgAlgebra k
  obtain ⟨ν, hν⟩ := exists_iso_of_isInvertibleTransformation
    ((ι₀_pullbackHomotopy_transformationHomotopy N hN).trans (dmodPullback_based_id _))
    (ι₁_pullbackHomotopy_transformationHomotopy N hN)
    (Prestack.isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k)
      (transformationHomotopy N hN) (transformationHomotopy_proj N hN))
  exact ⟨ν, fun b => hν (dmodPullback π) _
    (pullbackHomotopy_transformationHomotopy_edge N hN π β π hΦ b)⟩

/-- Maps of D-modules on the pairs of a point and a sign are pairs of maps. -/
theorem bijective_hoPullback_signPairsSection (Y : ClassicalPrestack k)
    (x y : hoFunctor.obj (Prestack.QCoh (signPairs Y).deRham : SSet.{u + 1})) :
    Function.Bijective fun f : x ⟶ y =>
      ((hoPullback (signPairsSection Y 1)).map f, (hoPullback (signPairsSection Y (-1))).map f) := by
  have := Prestack.quasicategory_qcoh Y.deRham
  let σ : Bool → ℤˣ := fun b => cond b 1 (-1)
  let b : ℤˣ → Bool := fun τ => decide (τ = 1)
  have hb : ∀ τ, σ (b τ) = τ := fun τ => by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rfl
  let Q : SSet.{u + 1} := (Prestack.QCoh Y.deRham : SSet.{u + 1})
  let F : ULift.{u + 1} ℤˣ → ((Prestack.QCoh (signPairs Y).deRham : SSet.{u + 1}) ⟶ Q) :=
    fun τ => dmodPullback (signPairsSection Y τ.down)
  let r : (∏ᶜ fun _ : ULift.{u + 1} ℤˣ => Q) ⟶ ∏ᶜ fun _ : Bool => Q :=
    Pi.lift fun i => Pi.π _ (ULift.up (σ i))
  have : IsIso r := by
    refine ⟨Pi.lift fun τ => Pi.π _ (b τ.down), Pi.hom_ext _ _ fun τ => ?_,
      Pi.hom_ext _ _ fun i => ?_⟩
    · simp [r, hb]
    · cases i <;> simp [r, σ, b]
  have hr : Pi.lift F ≫ r = Pi.lift fun i => dmodPullback (signPairsSection Y (σ i)) :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
  have h : InfinityCat.IsEquivalence
      (Pi.lift fun i => dmodPullback (signPairsSection Y (σ i))) := hr ▸
    (isEquivalence_piLift_signPairsSection Y).comp (isEquivalence_of_isIso r)
  have hE := isEquivalence_pi'_of_isEquivalence_pi_lift h
  let P := CategoryTheory.Functor.pi' fun i => hoPullback (signPairsSection Y (σ i))
  have hP : P.IsEquivalence := hE
  refine ⟨fun f g e => P.map_injective (funext fun i => ?_), fun w => ?_⟩
  · cases i
    · exact congrArg Prod.snd e
    · exact congrArg Prod.fst e
  · let w' : P.obj x ⟶ P.obj y := fun i => match i with
      | true => w.1
      | false => w.2
    obtain ⟨f, hf⟩ := P.map_surjective w'
    exact ⟨f, Prod.ext (congrFun hf true) (congrFun hf false)⟩

end General

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The automorphism `-1` of the gerbe on its rooted points. -/
def rootedNeg : (rootedGerbe e).baseCenter :=
  ⟨{ app := fun P => (LanglandsSpectral.hasTrivialisingRoot e).homMk ((gerbeNeg L).hom.app P.obj)
     naturality := fun _ _ m => (LanglandsSpectral.hasTrivialisingRoot e).hom_ext
       ((gerbeNeg L).hom.naturality m.hom) },
    fun _ => X.p.map_id _⟩

omit [CharZero k] in
/-- It is an involution. -/
theorem rootedNeg_mul_self : rootedNeg e * rootedNeg e = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P =>
    (LanglandsSpectral.hasTrivialisingRoot e).hom_ext ((gerbeNeg L).hom_inv_id_app P.obj)))

/-- The action of `-1` on the class of a crystal on the rooted points. -/
abbrev rootedInvolution (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌) :
    (SSet.hoObj b : hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1})) ⟶
      SSet.hoObj b :=
  edgeHoClass (MonoidAction.actEdge (rootedGerbe e).centreAction
    (rootedGerbe e).lift_basePoint_centreAction (rootedNeg e) b)

/-- The action squares to the identity. -/
theorem rootedInvolution_comp_self
    (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌) :
    rootedInvolution e b ≫ rootedInvolution e b = 𝟙 _ := by
  have := (Prestack.isStableCategory_qcoh (rootedGerbe e).deRham).quasicategory
  have h : (rootedGerbe e).hoCentre (rootedNeg e) * (rootedGerbe e).hoCentre (rootedNeg e) = 1 := by
    rw [← map_mul, rootedNeg_mul_self, map_one]
  exact (CatCenter.mul_app _ _ (Truncated.HomotopyCategory.mk b)).symm.trans
    (congrArg (fun z : CatCenter _ => z.app _) h)

omit [CharZero k] in
/-- **The roots are a product with the square roots of one over slices.** -/
theorem isSliceProduct_rootProj [CharZero k] :
    Prestack.IsSliceProduct (ofFunctor (unitRoots k)).deRham (deRhamMap (rootProj e))
      (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)) := fun z => by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let c : (rootPairs e).toBasedCategory ⥤ᵇ (ofFunctor (unitRoots k)).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  have hQ : IsPullback (pointsMap (rootPairsSnd e)) (pointsMap (rootPairsFst e))
      (pointsMap (rootProj e)) (pointsMap (rootProj e)) :=
    isPullback_nerveMap_elementsMap (rootsIso e)
  have hcQ : IsPullback (pointsMap c) (pointsMap (rootPairsFst e))
      (ofFunctor (unitRoots k)).pointsProjection (rootBundle e).pointsProjection :=
    isPullback_nerveMap_elementsMap (Iso.refl ((rootBundle e).p ⋙ unitRoots k))
  obtain ⟨φ⟩ := (nerveEquiv ((deRhamPoints (rootedGerbe e)).app _ z.1.1) :
    (LanglandsSpectral.hasTrivialisingRoot e).FullSubcategory).property
  obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
    ((isPullback_deRhamPoints (rootProj e)).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show (rootBundle e).points _⦋0⦌ from nerveEquiv.symm (⟨_, φ⟩ : (rootBundle e).obj))
    z.1.1 (ComposableArrows.ext₀ rfl)
  exact Prestack.exists_isPullback_pointSlice
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))
    (isPullback_points_deRhamMap hQ
      (deRhamMap_eq_of_toFunctor_eq (f := (rootPairsSnd e).comp (rootProj e))
        (g := (rootPairsFst e).comp (rootProj e)) rfl))
    (isPullback_points_deRhamMap_toPoint hcQ) z.1.1 hp

/-- The second root of a sign. -/
abbrev signRoot (σ : ℤˣ) : (rootBundle e).toBasedCategory ⥤ᵇ (rootBundle e).toBasedCategory :=
  (signPairsSection (rootBundle e) σ).comp (rootPairsSnd e)

/-- **The exchange of the two sheets**: pullback along the root of sign `-1` is isomorphic to the
identity, by an isomorphism that is the action of `-1` at pullbacks from the rooted points. -/
theorem exists_exchangeIso :
    ∃ ν : 𝟭 (hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})) ≅
        hoPullback (signRoot e (-1)),
      ∀ b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌,
        ∃ p, ν.hom.app ((hoPullback (rootProj e)).obj (SSet.hoObj b)) =
          (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ eqToHom p := by
  let U := rootBundle e
  let N : (BasedFunctor.id U.toBasedCategory).toFunctor ⟶ (signRoot e (-1)).toFunctor :=
    negTransformation e
  have hN : transformationFunctor N ⋙ U.p = CategoryTheory.Prod.snd _ _ ⋙ U.p := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z w m => ?_
    · obtain ⟨i, x⟩ := z
      fin_cases i <;> rfl
    · obtain ⟨i, x⟩ := z
      obtain ⟨j, y⟩ := w
      obtain ⟨v, n⟩ := m
      fin_cases i <;> fin_cases j <;> first
        | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
        | exact heq_of_eq ((U.p.map_comp _ _).trans
            ((congrArg (· ≫ _) (X.p.map_id _)).trans (Category.id_comp _)))
  have hΦ : transformationFunctor N ⋙ (rootProj e).toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj (rootedGerbe e).baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) (rootedNeg e)).prod (rootProj e).toFunctor ⋙
        (rootedGerbe e).centreFunctor := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z w m => ?_
    · obtain ⟨i, x⟩ := z
      fin_cases i <;> rfl
    · obtain ⟨i, x⟩ := z
      obtain ⟨j, y⟩ := w
      obtain ⟨v, n⟩ := m
      fin_cases i <;> fin_cases j <;> first
        | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
        | exact heq_of_eq rfl
  exact exists_iso_hoPullback_of_transformation N hN hΦ

/-- Pullback to the pairs of roots of the pullback from the rooted points, along either root. -/
theorem hoPullback_rootPairs :
    hoPullback (rootProj e) ⋙ hoPullback (rootPairsFst e) =
      hoPullback (rootProj e) ⋙ hoPullback (rootPairsSnd e) :=
  ((hoPullback_comp _ _).trans
    (congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
      (deRhamMap_eq_of_toFunctor_eq (f := (rootPairsFst e).comp (rootProj e))
        (g := (rootPairsSnd e).comp (rootProj e)) rfl))).trans (hoPullback_comp _ _).symm

/-- If maps into the pullback of `b` are maps over the pairs of roots by `ε`, then they are pairs
of maps, by `ε` and by `ε` after the action of `-1`. -/
theorem bijective_pair_rootProj {b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})}
    (ε : (hoPullback (rootProj e)).obj (SSet.hoObj b) ⟶ M)
    (hbc : Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
      (hoPullback (rootPairsFst e)).map g ≫
        eqToHom (CategoryTheory.Functor.congr_obj (hoPullback_rootPairs e) (SSet.hoObj b)) ≫
          (hoPullback (rootPairsSnd e)).map ε) :
    Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
      (g ≫ ε, g ≫ (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ ε) := by
  obtain ⟨ν, hν⟩ := exists_exchangeIso e
  obtain ⟨p, hp⟩ := hν b
  exact bijective_pair_of_baseChange
    (Φ₁ := hoPullback (signPairsSection (rootBundle e) 1))
    (Φ₂ := hoPullback (signPairsSection (rootBundle e) (-1)))
    ((hoPullback_comp _ _).trans (hoPullback_eq_id rfl))
    ((hoPullback_comp _ _).trans (hoPullback_eq_id rfl))
    ((hoPullback_comp _ _).trans (hoPullback_eq_id (signSection_one_comp_snd e)))
    (hoPullback_comp _ _) (hoPullback_rootPairs e) (bijective_hoPullback_signPairsSection _) ν
    (rootedInvolution e b) (rootedInvolution_comp_self e b) hp hbc

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {Gq : underlyingQCat (Prestack.qcohMonoidal hq (ofFunctor (unitRoots k)).deRham) ⟶
    underlyingQCat (Prestack.qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hq (Prestack.point k))
    (D := Prestack.qcohMonoidal hq (ofFunctor (unitRoots k)).deRham)
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint (ofFunctor (unitRoots k)).deRham))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

include hq adjq hGq in
/-- **Pushforward along the roots, with the decomposition of its pullback.** -/
theorem exists_terminalArrow_rootProj
    (M : hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})) :
    ∃ (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌)
      (ε : (hoPullback (rootProj e)).obj (SSet.hoObj b) ⟶ M),
      (∀ x, Function.Bijective fun f : x ⟶ SSet.hoObj b =>
        (hoPullback (rootProj e)).map f ≫ ε) ∧
      ∀ N, Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
        (g ≫ ε, g ≫ (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ ε) := by
  have hB := (Prestack.isStableCategory_qcoh (rootedGerbe e).deRham).quasicategory
  have hP := (Prestack.isStableCategory_qcoh (rootBundle e).deRham).quasicategory
  have := hB
  have := hP
  have := Prestack.quasicategory_qcoh (rootPairs e).deRham
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨m, rfl⟩ : ∃ m : (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1}) _⦋0⦌,
      SSet.hoObj m = M := Truncated.HomotopyCategory.mk_surjective M
  have hπ : SSet.leftFibrations (Prestack.Hom.points (deRhamMap (rootProj e))) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  have hloc := isSliceProduct_rootProj e
  have hpw := Prestack.hasPointwisePushforward_of_isSliceProduct hq hloc adjq hGq
  obtain ⟨G₀, adj₀, -⟩ := Prestack.exists_pushforward_of_isSliceProduct hq hloc adjq hGq
  let G : (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hB⟩ := G₀
  let adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap (rootProj e))) :
        (⟨_, hB⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩) G := adj₀
  have hsq : deRhamMap (rootPairsSnd e) ≫ deRhamMap (rootProj e) =
      deRhamMap (rootPairsFst e) ≫ deRhamMap (rootProj e) :=
    deRhamMap_eq_of_toFunctor_eq (f := (rootPairsSnd e).comp (rootProj e))
      (g := (rootPairsFst e).comp (rootProj e)) rfl
  have hA : IsPullback (Prestack.dgPointsMap (deRhamMap (rootPairsSnd e)))
      (Prestack.dgPointsMap (deRhamMap (rootPairsFst e)))
      (Prestack.dgPointsMap (deRhamMap (rootProj e)))
      (Prestack.dgPointsMap (deRhamMap (rootProj e))) :=
    Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (isPullback_nerveMap_elementsMap (rootsIso e)) hsq) hsq
  have hw : dmodPullback (rootProj e) ≫ dmodPullback (rootPairsSnd e) =
      dmodPullback (rootProj e) ≫ dmodPullback (rootPairsFst e) :=
    (Prestack.underlyingPullback_comp _ _).symm.trans
      ((congrArg Prestack.underlyingPullback hsq).trans (Prestack.underlyingPullback_comp _ _))
  have hfin := Prestack.isStronglyFinal_mapSquare_of_leftFibration hq.1
    (hq.1.of_isPullback isPullback_moduleOneProj) (deRhamMap (rootProj e)) hπ hpw (hX := hP)
    (hY := hB) adj (deRhamMap (rootProj e)) hA hw m
  let b := G.hom.app _ m
  let E : Edge ((dmodPullback (rootProj e)).app _ b) m := adj.counitArrow m
  let E' : Edge ((dmodPullback (rootPairsFst e)).app _ ((dmodPullback (rootProj e)).app _ b))
      ((dmodPullback (rootPairsSnd e)).app _ m) :=
    (E.map (dmodPullback (rootPairsSnd e))).ofEq
      (app_app_eq_of_comp_eq hw b) rfl
  have huniv := adj.isStronglyFinal_counitObject m
  rw [adj.counitObject_eq_pointOfEdge] at hfin huniv
  rw [← SSet.yonedaEquiv_comp] at hfin
  replace hfin := (congrArg (fun z => IsStronglyFinal (SSet.yonedaEquiv z))
    (overObjects.pointOfEdge_mapSquare (a := Prestack.underlyingPullback (deRhamMap (rootProj e)))
      (b := Prestack.underlyingPullback (deRhamMap (rootPairsSnd e))) (h := hw) (hd := rfl)
      (adj.counitArrow m) E' rfl)).mp hfin
  refine ⟨b, Truncated.HomotopyCategory.homMk E.toTruncated, fun x => ?_, fun N => ?_⟩
  · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact overObjects.bijective_map_comp_of_isStronglyFinal (ε := E) huniv x
  · obtain ⟨n, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    refine bijective_pair_rootProj e (Truncated.HomotopyCategory.homMk E.toTruncated) ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      (overObjects.bijective_map_comp_of_isStronglyFinal (F := dmodPullback (rootPairsFst e))
        (ε := E') hfin n)
    refine congrArg ((hoPullback (rootPairsFst e)).map g ≫ ·) ?_
    exact (eqToHom_comp_homMk (E.map (dmodPullback (rootPairsSnd e))) _ _).symm

end LanglandsTheory

end
