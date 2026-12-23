import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap
import Canon.Lemmas.LanglandsTheory.Family.DGPointSections
import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.LeftAdjointClauses

/-!
# Universal pushes on dg points

Let a space over operations and animated algebras be a left fibration.  If along each output of
an operator some map of the prestacks of points over its two operations, with paths to it, is
universally left adjointable, then tuples of sheaves on the dg points have universal pushes along
every transport to the end of that output: the left adjoint of pullback after the tensor product.

## Main results

* `LanglandsTheory.exists_isUniversalOver_pullback`
* `LanglandsTheory.hasUniversalPushes_dgPoints`
* `LanglandsTheory.hasUniversalPushes_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **A universal arrow out of a tuple of sheaves** along a universally left adjointable map. -/
theorem exists_isUniversalOver_pullback {X V : Prestack k} {φ : X ⟶ V}
    (hφ : Prestack.IsUniversallyLeftAdjointable φ) {a b : FinPtd.{u + 1}} (g : a ⟶ b)
    (hb : b = FinPtd.of 1)
    {x : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra X)}
    (hx : (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).obj x = a) :
    ∃ (y : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
      (θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ)).obj y),
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V)).obj y = b ∧
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).IsHomLift g θ ∧
      ∀ ⦃m : FinPtd.{u + 1}⦄ (ψ : b ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
          (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
          (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
            (Prestack.dgPointsMap_algebra φ)) g ψ θ := by
  obtain ⟨hV, hX, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hφ
  have hR : ∀ Z : Colour (homotopyIndex (Prestack.qcohProj X)), ∃ (Y : Colour _) (Θ : _),
      (colourMap hf).IsUniversalArrowTo (M := Z) (N := Y) Θ := by
    intro Z
    let D : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj X, hX⟩
    have : (underlyingToColours D).IsEquivalence := isEquivalence_underlyingToColours D
    obtain ⟨M, hM⟩ := Truncated.HomotopyCategory.mk_surjective
      ((underlyingToColours D).objPreimage Z)
    let e : colourAt D M ≅ Z :=
      (underlyingToColours D).mapIso (eqToIso hM) ≪≫ (underlyingToColours D).objObjPreimageIso Z
    have : IsIso e.inv := e.isIso_inv
    exact ⟨_, e.inv ≫ colourUnit hf adj M, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      (isUniversalArrowTo_colourUnit hf adj M)⟩
  have key : ∀ (F : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra V) ⟶
      sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra X)) (_ : F = Prestack.pullback φ),
      ∃ (y : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
        (θ : x ⟶ (Truncated.mapHomotopyCategory ((truncation 2).map F)).obj y),
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V)).obj y = b ∧
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).IsHomLift g θ ∧
        ∀ ⦃m : FinPtd.{u + 1}⦄ (ψ : b ⟶ m), (∀ i, ∃ j, ψ j = some i) →
          IsUniversalOver (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
            (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
            (Truncated.mapHomotopyCategory ((truncation 2).map F)) g ψ θ := by
    rintro F rfl
    exact exists_isUniversalOver_of_colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) (ofSymMon hf) hR g hb hx
  exact key _ (sectionsPullback_dgPointsMap φ)

section Transport

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}

omit [CharZero k] in
include hW in
/-- The dg points form a left fibration over operations and dg algebras. -/
theorem leftFibrations_dgLift :
    SSet.leftFibrations
      (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))) := by
  have key : ∀ {s : W ⟶ animatedAlgebras k} {t : W ⟶ nerve (Operation π)},
      lift ω a ≫ snd _ _ = s → lift ω a ≫ fst _ _ = t →
      SSet.leftFibrations (lift (pullback.fst s (toAnimated k) ≫ t)
        (pullback.snd s (toAnimated k))) := by
    rintro _ _ rfl rfl
    exact leftFibrations_lift_dgPoints (lift ω a) (toAnimated k) hW
  exact key (lift_snd _ _) (lift_fst _ _)

include hW in
/-- **Universal pushes from universal left adjointability** of the maps of the points over the
operations. -/
theorem hasUniversalPushes_dgPoints
    (hU : ∀ c : Fin (π.obj (σ.obj 1)).card,
      ∃ (h : operationPrestack ω a hW ((SubOperation.toOperation σ).obj (startPart c)) ⟶
          operationPrestack ω a hW ((SubOperation.toOperation σ).obj (endPart c)))
        (L : operationPoints ω ((SubOperation.toOperation σ).obj (startPart c)) ⊗
          (Δ[1] : SSet.{u + 1}) ⟶ W),
        L ≫ ω = snd _ _ ≫ partEdge (pushHom c) ≫ nerveMap (SubOperation.toOperation σ) ∧
        L ≫ a = fst _ _ ≫ operationPoints.base ω a _ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
        ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _ ∧
        Prestack.IsUniversallyLeftAdjointable h) :
    HasUniversalPushes (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) σ := by
  intro c T' x hx
  obtain ⟨h, L, hω, ha, h₀, h₁, hadj⟩ := hU c
  obtain ⟨T, hT⟩ := exists_partTransport_operationPrestack hW (pushHom c) h L hω ha h₀ h₁
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact exists_universalPush hfam.1 (leftFibrations_dgLift hW) T T' (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) (Prestack.dgPointsMap h) (Prestack.dgPointsMap_algebra h)
    hT (fun z hz => exists_isUniversalOver_pullback hadj _ (toFinPtd_endPart c) hz) x hx

end Transport

section Fibres

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}

include hc hW in
/-- **Universal pushes from transport of objects**: the pushes of the outputs move the objects
along universally left adjointable maps of de Rham prestacks. -/
theorem hasUniversalPushes_of_transports
    (hU : ∀ i : Fin (π.obj (σ.obj 1)).card, Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap
        (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom i))))) :
    HasUniversalPushes (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) σ := by
  intro i T' x hx
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport hlift hfac hc hW (pushHom i)
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact exists_universalPush hfam.1 (leftFibrations_dgLift hW) T T'
    (Hecke.fibreSpaceIso hlift hfac hc hW _) (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)
    (Hecke.fibreSpaceIso hlift hfac hc hW _) (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)
    (Prestack.dgPointsMap _) (Prestack.dgPointsMap_algebra _) hT
    (fun z hz => exists_isUniversalOver_pullback (hU i) _ (toFinPtd_endPart i) hz) x hx

end Fibres

end LanglandsTheory
