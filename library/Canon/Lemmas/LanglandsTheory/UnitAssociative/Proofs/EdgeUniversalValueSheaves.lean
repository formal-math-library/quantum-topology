import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Family.UniversalFromSections
import Canon.Lemmas.LanglandsTheory.Family.UniversalPulledValue
import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence

/-!
# Universal values of sheaves on the fibres over operations

Let the points over animated algebras be the chains of a category cofibred in groupoids over
operations and algebras.  A universal value at an output, read on the dg points of the de Rham
prestacks of the fibres, is a coCartesian arrow out of the tuple of sheaves at the start followed by
an arrow to the pullback along the transport of the sheaf at the end, and the second arrow is
universal among sheaves.

## Main results

* `LanglandsTheory.exists_isUniversalArrowTo_valueEdge`: along a given transport.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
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
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

include hc hW in
/-- **A universal value gives a universal arrow of sheaves along each transport of parts** that is
the transport of objects on dg points. -/
theorem exists_isUniversalArrowTo_valueEdge (r : Fin (π.obj (σ.obj 1)).card)
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (pushHom r))
    (hT : (Hecke.fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom r)))) ≫
        (Hecke.fibreSpaceIso hlift hfac hc hW _).hom) :
    ∃ (x : (Prestack.QCohTensor (operationFibre q hlift hfac
        ((SubOperation.toOperation σ).obj (startPart r))).deRham : SSet.{u + 1}) _⦋0⦌)
      (m : (Prestack.QCoh (operationFibre q hlift hfac
        ((SubOperation.toOperation σ).obj (startPart r))).deRham : SSet.{u + 1}) _⦋0⦌)
      (n : (Prestack.QCoh (operationFibre q hlift hfac
        ((SubOperation.toOperation σ).obj (endPart r))).deRham : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge x m.1)
      (d : Edge m ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom r))))).app _ n))
      (g : Edge x ((Prestack.pullback (ClassicalPrestack.deRhamMap
        (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom r))))).app _
          n.1)),
      x = (sectionsPullback (moduleFamilyProj k)
          (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (startPart r) hs)) ∧
      n.1 = (sectionsPullback (moduleFamilyProj k)
          (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (endPart r) hs)) ∧
      g.edge = (sectionsPullback (moduleFamilyProj k)
          (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _ (T.valueEdge hs).edge ∧
      (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) ∧
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (Subfunctor.ι _)) g) ∧
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (operationTransport q hlift hfac ((SubOperation.toOperation σ).map
          (pushHom r))))).IsUniversalArrowTo (N := HomotopyCategory.mk n)
        (HomotopyCategory.homMk d.toTruncated) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨g, hg, hgp, hgu⟩ := exists_pulledValue hs T
    (hu.forall_transport hs hfam.1 (leftFibrations_dgLift hW) T)
    (Hecke.fibreSpaceIso hlift hfac hc hW _) (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)
    (Hecke.fibreSpaceIso hlift hfac hc hW _) (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)
    (Prestack.dgPointsMap _) (Prestack.dgPointsMap_algebra _) hT _ (sectionsPullback_dgPointsMap _)
  let φ := ClassicalPrestack.deRhamMap
    (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom r)))
  let N := (sectionsPullback (moduleFamilyProj k)
    (Hecke.fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj (endPart r))).hom
    (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
      (SSet.yonedaEquiv (partValue (endPart r) hs))
  have hn : N ∈ (Prestack.QCoh (operationFibre q hlift hfac
      ((SubOperation.toOperation σ).obj (endPart r))).deRham).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_proj (moduleFamilyProj k)
        (Hecke.fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj (endPart r))).hom
        (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)) _)
      (SSet.yonedaEquiv (partValue (endPart r) hs))).trans
        ((pointedSetAt_partValue hs (endPart r)).trans ((positionsVertex_eq _).trans
          (congrArg nerveEquiv.symm (toFinPtd_endPart r)))))
  obtain ⟨m, θ, d, hθp, hθ, hc', hd⟩ := exists_factor_isUniversalArrowTo
    (C := ⟨_, Prestack.qcohProj _, Prestack.isSymmetricMonoidal_qcohProj hfam _⟩)
    (D := ⟨_, Prestack.qcohProj _, Prestack.isSymmetricMonoidal_qcohProj hfam _⟩)
    (f := Prestack.pullback φ) (Prestack.isSymMonFunctor_pullback hfam φ) (n := ⟨N, hn⟩) g
    (toFinPtd_endPart r) hgp hgu
  exact ⟨_, m, ⟨N, hn⟩, θ, d, g, rfl, rfl, hg, hθp, hθ, hc', hd⟩

end LanglandsTheory

end
