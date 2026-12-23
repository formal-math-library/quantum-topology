import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.DescendedSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionIso
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceInstance
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepLeafSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepOffSection
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepSection

/-!
# The universal map of the pair where the first step is trivial

The chains of two steps with trivial first step come from algebras of finite type, where they are
one section of the chains over their whole, and the product of the values at the steps has no
values off it.  So the universal map from that product to a sheaf pulled back from the whole is
invertible at every point with trivial first step, over any algebra.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1; Mirković and Vilonen (2007), Lemma 4.4.

## Main results

* `LanglandsTheory.isInvertibleEdge_valueEdgeAt_of_map_eq`: descended maps at points;
* `LanglandsTheory.UnitAssociative.isInvertibleEdge_valueEdgeAt_of_firstStepExtends`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  InfinityCat.Operators ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open DerivedGeometry.Prestack (dgPoints dgPointsMap underlyingPullback sheafPullback qcohHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams)

namespace LanglandsTheory

section Maps

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- An edge of dg points of a de Rham prestack over a degenerate edge of algebras is invertible,
with its end taken up to equality. -/
theorem exists_invertibleEdge_of_algebra_degenerate {W : ClassicalPrestack k}
    {x y y' : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge x y)
    {a : (DGAlgebra k) _⦋0⦌}
    (hc : (dgPoints.algebra W.deRham).app _ c.edge = (DGAlgebra k).σ 0 a) (h : y = y') :
    ∃ e : SSet.Edge x y', (dgPoints W.deRham : SSet.{u + 1}).IsInvertibleEdge e.edge := by
  subst h
  have := quasicategory_dgAlgebra k
  refine ⟨c, SSet.leftFibrations.isInvertibleEdge_of_map
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints W.deRham) W.deRham.2) ?_⟩
  rw [hc]
  exact nonempty_invStruct_of_eq rfl

/-- The value of a map of sheaves at the image of a point is invertible exactly if the functor of
values at the point inverts the pullback of its class. -/
theorem isInvertibleEdge_valueEdgeAt_iff {Q U : Prestack k}
    {q : (dgPoints Q : SSet.{u + 1}) _⦋0⦌} (hq : (dgPoints.algebra Q).app _ q = algebraVertex R)
    (t : Q ⟶ U) {v : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hqv : (dgPointsMap t).app _ q = v)
    (hv : (dgPoints.algebra U).app _ v = algebraVertex R)
    {m a : (Prestack.QCoh U : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge m a) :
    (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge ↔
      IsIso ((SSet.hoFunctor.map (Prestack.pointValue hq ≫ moduleCategoryIncl R)).toFunctor.map
        ((sheafPullback t).map (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))) := by
  have := quasicategory_moduleFamily (k := k)
  refine (congrArg (moduleFamily k).IsInvertibleEdge
    (valueEdgeAt_pullback hq t hqv hv d)).symm.to_iff.trans
      ((SSet.isInvertibleEdge_iff_isIso_homMk ((d.map (underlyingPullback t)).map
        (Prestack.pointValue hq ≫ moduleCategoryIncl R))).trans
          (congrArg (fun g => IsIso g) ?_).to_iff)
  exact ((congrArg (SSet.hoFunctor.map (Prestack.pointValue hq ≫
    moduleCategoryIncl R)).toFunctor.map (SSet.Truncated.mapHomotopyCategory_homMk
      ((SSet.truncation 2).map (underlyingPullback t)) d.toTruncated)).trans
        (SSet.Truncated.mapHomotopyCategory_homMk _ _)).symm

/-- **Values of two maps of sheaves whose pullbacks agree up to isomorphisms at both ends are
invertible together**: if the second has an invertible value, so has the first. -/
theorem isInvertibleEdge_valueEdgeAt_of_map_eq {Q U S W : Prestack k}
    {q : (dgPoints Q : SSet.{u + 1}) _⦋0⦌} (hq : (dgPoints.algebra Q).app _ q = algebraVertex R)
    (t : Q ⟶ U) (s : Q ⟶ S) (φ : Q ⟶ W) {v : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hqv : (dgPointsMap t).app _ q = v) (hv : (dgPoints.algebra U).app _ v = algebraVertex R)
    (hz : (dgPoints.algebra W).app _ ((dgPointsMap φ).app _ q) = algebraVertex R)
    {m a : (Prestack.QCoh U : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge m a)
    {m₀ a₀ : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌} (d₀ : SSet.Edge m₀ a₀)
    {C D : qcohHo.obj (op S)} (i : C ≅ D)
    (j : (sheafPullback t).obj (SSet.Truncated.HomotopyCategory.mk m) ≅
      (sheafPullback φ).obj (SSet.Truncated.HomotopyCategory.mk m₀))
    (e₁ : (sheafPullback t).obj (SSet.Truncated.HomotopyCategory.mk a) = (sheafPullback s).obj C)
    (e₂ : (sheafPullback s).obj D = (sheafPullback φ).obj (SSet.Truncated.HomotopyCategory.mk a₀))
    (hE : (sheafPullback t).map (SSet.Truncated.HomotopyCategory.homMk d.toTruncated) ≫
        eqToHom e₁ ≫ (sheafPullback s).map i.hom ≫ eqToHom e₂ =
      j.hom ≫ (sheafPullback φ).map (SSet.Truncated.HomotopyCategory.homMk d₀.toTruncated))
    (h : (moduleFamily k).IsInvertibleEdge (valueEdgeAt hz d₀).edge) :
    (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge := by
  have hiso : ∀ {C : Type (u + 1)} {D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      (G : C ⥤ D) {A B A' B' : C} (f : A ⟶ B) (g : B ⟶ B') (p : A ⟶ A') (q : A' ⟶ B'),
      IsIso g → IsIso p → f ≫ g = p ≫ q → IsIso (G.map q) → IsIso (G.map f) := by
    intro C D _ _ G A B A' B' f g p q _ _ hfg _
    have : IsIso (G.map f ≫ G.map g) := by
      rw [← G.map_comp, hfg, G.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (G.map g)
  exact (isInvertibleEdge_valueEdgeAt_iff hq t hqv hv d).2 (hiso _ _ _ _ _
    (eqToIso e₁ ≪≫ (sheafPullback s).mapIso i ≪≫ eqToIso e₂).isIso_hom j.isIso_hom hE
    ((isInvertibleEdge_valueEdgeAt_iff hq φ rfl hz d₀).1 h))

omit [CharZero k] in
/-- The parameter of a point over a field is over a field. -/
private theorem isField_obj {W : ClassicalPrestack k} {A : CommAlgCat.{u} k}
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op A))).toBasedCategory)
    {z : W.obj} (hz : IsField (W.p.obj z)) : IsField (P.obj z).1 :=
  (congrArg (fun A : CommAlgCat.{u} k => IsField A) (P.w_obj z)).mpr hz

/-- A map of sheaves which restricts to an isomorphism along a section is invertible at the points
with a morphism from the section. -/
private theorem isInvertibleEdge_valueEdgeAt_of_section {W : ClassicalPrestack k}
    {A : CommAlgCat.{u} k}
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op A))).toBasedCategory)
    {G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hG : G.comp P = BasedFunctor.id _) {z : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPoints.algebra W.deRham).app _ z = algebraVertex R)
    (χ : G.obj (P.obj (ClassicalPrestack.classicalPointAt z)) ⟶
      ClassicalPrestack.classicalPointAt z)
    {m a : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge m a)
    (h : IsIso ((sheafPullback (classifiedSection G)).map
      (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))) :
    (moduleFamily k).IsInvertibleEdge (valueEdgeAt hz d).edge := by
  let a₀ : (coyoneda.obj (op A)).Elements := ⟨_, 𝟙 _⟩
  let a := P.obj (ClassicalPrestack.classicalPointAt z)
  let φ₀ : a₀ ⟶ a := CategoryOfElements.homMk a₀ a a.2
    (show 𝟙 _ ≫ a.2 = a.2 from Category.id_comp _)
  have : IsIso (ClassicalPrestack.valueAt P (G.obj a₀)) := by
    have h₁ : ClassicalPrestack.valueAt (G.comp P) a₀ = _ :=
      congrArg (fun F => ClassicalPrestack.valueAt F a₀) hG
    erw [ClassicalPrestack.valueAt_comp] at h₁
    have key : ∀ {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (p : B = C) (g : A ⟶ C),
        f ≫ eqToHom p = g → IsIso g → IsIso f := by
      rintro A B C f rfl g rfl hg
      simpa using hg
    exact key _ _ _ (h₁.trans (Functor.map_id_apply _ _ _)) (inferInstanceAs (IsIso (𝟙 _)))
  obtain ⟨c, hca⟩ := exists_edge_sectionPoint P hG z (G.map φ₀) (G.map φ₀ ≫ χ)
  let y₀ := (dgPointsMap (classifiedProjection P)).app _ z
  have hy₀ : (dgPoints.algebra _).app _ y₀ = algebraVertex R :=
    (algebra_dgPointsMap _ z).trans hz
  have hy : (dgPointsMap (deRhamMap G)).app _ ((dgPointsMap (deRhamMap P)).app _ z) =
      (dgPointsMap (classifiedSection G)).app _ y₀ := by
    have hcancel : classifiedProjection P ≫ classifiedSection G = deRhamMap P ≫ deRhamMap G :=
      (Category.assoc _ _ _).trans (congrArg (deRhamMap P ≫ ·)
        (((functorDeRham k).mapIso (coyonedaIsoSchemePoints _)).hom_inv_id_assoc _))
    refine (congrArg (fun f => f.app (op ⦋0⦌) z)
      (Prestack.dgPointsMap_comp (deRhamMap P) (deRhamMap G))).symm.trans ?_
    rw [← hcancel, Prestack.dgPointsMap_comp]
    rfl
  obtain ⟨c', hc'⟩ := exists_invertibleEdge_of_algebra_degenerate c hca hy
  exact isInvertibleEdge_valueEdgeAt_of_edge hz (classifiedSection G) hy₀ c' hc' d h

/-- A nested existential is taken apart at once. -/
private theorem exists_elim {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    {δ : ∀ a b, γ a b → Type*} {ε : ∀ a b c, δ a b c → Type*}
    {P P' : ∀ a b c d, ε a b c d → Prop} {r : Prop}
    (h : ∃ a b c d e, P a b c d e ∧ P' a b c d e)
    (f : ∀ a b c d e, P a b c d e → P' a b c d e → r) : r := by
  obtain ⟨a, b, c, d, e, h, h'⟩ := h
  exact f a b c d e h h'

end Maps

namespace UnitAssociative

open LanglandsTheory.Hecke (RootedFibre outputPart toOutputPart forgetObj sliceForget
  chainBase_exists_lift chainBase_existsUnique_factor)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
    (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  (hhalf : IsHalfTwisted (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2))))
  (hoff : ∀ y, ClassicalPrestack.classicalPointAt y ∈
      UnitSupport.offUnit (k := k) (H := H) (X := X) →
    ∀ (n : ℤ) i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj
      i).toDGModule.HomologyVanishes n)
  {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
    (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
  {n : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
    (outputPart (stepsOperation.{u} 1))).deRham : SSet.{u + 1}) _⦋0⦌}
  (d : SSet.Edge m ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
    (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))))).app _ n))
  (hd : (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))))).IsUniversalArrowTo
    (N := SSet.Truncated.HomotopyCategory.mk n)
    (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))
  (θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hR hR' hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hR hR' hc hW _)).app _
        (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := 1))
          (isCorrespondenceSection_sectionAt F hF _)))) m.1)
  (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
    ((SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1))))
  (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)

include hH hFM hinert hhalf hoff hd hθp hθ in
/-- **Where the first of two steps is trivial the universal map of sheaves is invertible.** -/
theorem isInvertibleEdge_valueEdgeAt_of_firstStepExtends
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex R)
    (h : FirstStepExtends (ClassicalPrestack.classicalPointAt v).1.chain
      (ClassicalPrestack.classicalPointAt v).2.symm) :
    (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge := by
  classical
  let hinv := invertible_runDet_chainPoint (X := X) hH
  let hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E),
      _ := fun {_ _} f {_ _} h => exists_runPushMap hH f h
  have hmul := fun (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH P h
  have hcomp := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃} =>
      @isRunComposite_of_isRunPushed k H _ _ _ _ _ _ _ X _ hH _ _ f _ _ _ _ _ _ h₁ h₂ h₃ h h'
        x₁ x₂ x₃ y₁ y₂ y₃
  -- the chain over an algebra of finite type, and the section over its whole
  obtain ⟨w, ⟨g⟩, hft₀, hred₀, hext⟩ := exists_steps_descend hH
    (ClassicalPrestack.classicalPointAt v) (Kashiwara.isReduced_obj_classicalPointAt v) h
  have hw : ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).obj w).1.chain.algebra = w.1.chain.algebra :=
    (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).w_obj w
  have hft : Algebra.FiniteType k ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation 1))).obj w).1.chain.algebra := hw ▸ hft₀
  have hred : _root_.IsReduced ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation 1))).obj w).1.chain.algebra := hw ▸ hred₀
  obtain ⟨G, hG, hrec⟩ := exists_section_of_firstStepExtends hH hR @hR' w hext
  -- the map descended to the slice
  have hs := isCorrespondenceSection_sectionAt F hF pairSteps.{u + 1}
  have hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1
      ⟨pairSteps.{u + 1}, sectionAt F hF pairSteps.{u + 1}, hs⟩) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, ((nerve FactorisationOperad.{u + 1}).δ 1 pairSteps.{u + 1} :
        (nerve FactorisationOperad.{u + 1}) _⦋0⦌) = σ ∧
          σ = ComposableArrows.mk₀ (steps.{u + 1} 2) := ⟨_, rfl, ComposableArrows.ext₀ rfl⟩
    have h' : (localHeckeSheaves k H X).δ 1
        ⟨pairSteps.{u + 1}, sectionAt F hF pairSteps.{u + 1}, hs⟩ =
          F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2)) :=
      (congrArg ((localHeckeSheaves k H X).δ 1)
        (exists_sectionAt F hF pairSteps.{u + 1}).choose_spec).symm.trans
          ((SSet.δ_naturality_apply F 1 _).symm.trans (congrArg _ (hσ.1.trans hσ.2)))
    exact h'.symm ▸ hhalf
  refine exists_elim (exists_descended_stepSlice hH hinv @hpush hR @hR' hmul @hcomp
    ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).obj w)
    hft hred hd (hoCentre_stepCentre_app_eq_id hR @hR' chainBase_exists_lift
      (@chainBase_existsUnique_factor k H _ _ _ X _) hinv @hpush hmul @hcomp hc hW _ hs hx θ hθ
        hθp)) fun N' i₀ M₀ j₀ η₀ hη₀ hE => ?_
  have := Prestack.quasicategory_qcoh (stepSlice 1 (forgetObj
    ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).obj w))).deRham
  obtain ⟨d₀, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq η₀
  -- it restricts to an isomorphism along the section
  obtain ⟨Fc, πc, cc, D, κ, qq, hcc, hP, hiso, hsurj, hκ, hqq, hqκ⟩ :=
    Translations.exists_stepSlice_classification hH 1 (forgetObj
      ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation 1))).obj w))
  have hres := isIso_sectionPullback_map_of_classified _ hcc hP hiso hsurj hft hκ qq hqq hqκ G hG
    hη₀ fun R' y hy hR' hempty n' => forall_homologyVanishes_of_not_firstStepExtends hR _ hc hW hH
      _ F hF hFM hinert hoff θ hθp hθ j₀ hR' hy rfl (fun he => (hrec _ he).elim
        (hempty _ (isField_obj _ (isField_classicalPointAt hR' hy))).false) n'
  -- the point of the slice and its edge to the section
  obtain ⟨q, g', hqv, hqc, -, hqa⟩ := exists_dgPoint_slice
    (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))) v
    ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).map g) (𝟙 _) rfl
    ((CategoryTheory.Functor.map_id _ _).trans (eqToHom_refl _ _).symm)
  let Sf := sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1))
    ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation 1))).obj w)
  have hq : (dgPoints.algebra _).app _ q = algebraVertex R := hqa.trans hv
  have hz : (dgPoints.algebra _).app _ ((dgPointsMap (deRhamMap Sf)).app _ q) = algebraVertex R :=
    (algebra_dgPointsMap _ q).trans hq
  obtain ⟨χ⟩ := hrec (ClassicalPrestack.classicalPointAt ((dgPointsMap (deRhamMap Sf)).app _ q))
    (((classicalPointAt_dgPointsMap Sf q).trans (congrArg Sf.obj hqc)).symm ▸ h)
  exact isInvertibleEdge_valueEdgeAt_of_map_eq hq _ _ _ hqv hv hz d d₀ i₀ j₀ _ _ hE
    (isInvertibleEdge_valueEdgeAt_of_section _ hG hz χ d₀ hres)

end UnitAssociative

end LanglandsTheory

end
