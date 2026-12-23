import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbeCentre
import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoops
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepRuns

/-!
# The central element of two steps fixes the product of the values at the steps

Transport to a part with one run under a run on which an automorphism of a chain with roots
changes the sign gives the change of sign of the root.  So the central element of the slice of two
steps changes the sign at both leaves, and with a half-twisted start it is the identity on the
product of their values.

## Main results

* `LanglandsTheory.Hecke.isNegation_transport_map`
* `LanglandsTheory.UnitAssociative.hoCentre_stepCentre_app_eq_id`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (Hecke.chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (Hecke.chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (Hecke.chainBase k H X).obj b ⟶ (Hecke.chainBase k H X).obj c),
    (Hecke.chainBase k H X).map φ ≫ w = (Hecke.chainBase k H X).map g →
      ∃! χ : b ⟶ c, (Hecke.chainBase k H X).map χ = w ∧ φ ≫ χ = g)

/-- An endomorphism over the identity of a chain with one run under which an endomorphism changes
the sign of the root of a run over it changes the sign of its root. -/
theorem Hecke.isNegation_of_comp_eq {A B : RootedChainPoint.{u, u + 1} k H X} (t : A ⟶ B)
    (χ : A ⟶ A) (ψ : B ⟶ B) (hψ : RootedChainPoint.Hom.chain ψ = ChainPoint.Hom.id B.chain)
    (nat : t ≫ ψ = χ ≫ t) {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t).operation D E) (hone : ∀ p, p = E)
    (hD : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D D)
    (hχ : ∀ x, RootedChainPoint.Hom.root χ hD x = -x) : RootedChainPoint.IsNegation ψ := by
  refine ⟨⟨E⟩, ⟨fun p q => (hone p).trans (hone q).symm⟩, hψ, fun {P P'} h e x => ?_⟩
  subst e
  obtain rfl := hone P
  rw [RootedChainPoint.rootCast_rfl]
  have key : ∀ {φ φ' : A ⟶ B} (_ : φ = φ')
      (h : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D P)
      (h' : RootSet.IsComap (RootedChainPoint.Hom.chain φ').operation D P) (y),
      RootedChainPoint.Hom.root φ h y = RootedChainPoint.Hom.root φ' h' y := by
    rintro _ _ rfl h h' y
    rfl
  have hx := (RootedChainPoint.Hom.span_root t hE).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, rfl⟩ := hz
    refine ((RootedChainPoint.Hom.comp_root t ψ (hE.comp h) hE h y).symm.trans
      ((key nat (hE.comp h) (hD.comp hE) y).trans
        ((RootedChainPoint.Hom.comp_root χ t (hD.comp hE) hD hE y).trans ?_)))
    rw [hχ, map_neg]
  | zero => rw [map_zero, neg_zero]
  | add z z' _ _ hz hz' => rw [map_add, hz, hz', neg_add]
  | smul c z _ hz =>
    rw [map_smulₛₗ, hz, smul_neg]
    exact congrArg (fun r : B.chain.algebra => -(r • z))
      (congrArg (fun m : ChainPoint.Hom B.chain B.chain => m.map.hom c) hψ)

include hC hC' in
/-- An automorphism over the identity of a chain that changes the sign of a run goes, at a part
with one run under it, to the change of sign of the root. -/
theorem Hecke.isNegation_transport_map {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)
    {D : RootSet ρ} {E : RootSet σ} (hE : RootSet.IsComap f D E) (hone : ∀ p, p = E)
    {a : Hecke.RootedFibre k H X ρ} (χ : a ⟶ a) (hc : Hecke.forgetMap χ = 𝟙 _)
    (hχ : ∀ x, χ.1.root (Hecke.isComap_runAt (Hecke.forgetMap χ) D) x = -x) :
    RootedChainPoint.IsNegation
      ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ).1 := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR' f
  let b := transportObj (RootedChainPoint.toBase k H X) hR f a
  let t := transportHom (RootedChainPoint.toBase k H X) hR f a
  let ψ : b ⟶ b := TR.map χ
  have hψ : RootedChainPoint.Hom.chain ψ.1 = ChainPoint.Hom.id b.1.chain := by
    have h : Hecke.forgetMap ψ = 𝟙 _ := by
      refine (cancel_mono (Hecke.forgetTransportIso hR hC hC' f a).hom).1
        ((Hecke.forgetTransportIso_naturality hR @hR' hC @hC' f χ).trans ?_)
      refine (congrArg (_ ≫ ·) ((congrArg (fun e =>
        (operationTransport (Hecke.chainBase k H X) hC hC' f).map e) hc).trans
          (CategoryTheory.Functor.map_id _ _))).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact congrArg Subtype.val h
  have nat : t ≫ ψ.1 = χ.1 ≫ t :=
    (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR @hR' f χ).choose_spec.1.2
  have hEt : RootSet.IsComap (RootedChainPoint.Hom.chain t).operation
      (Hecke.runAt (Hecke.forgetObj a) D) (Hecke.runAt (Hecke.forgetObj b) E) :=
    Hecke.isComap_transport_run hR f hE a
  exact Hecke.isNegation_of_comp_eq t χ.1 ψ.1 hψ nat hEt
    (Hecke.eq_runAt_of_forall (Hecke.forgetObj b) hone)
    (Hecke.isComap_runAt (Hecke.forgetMap χ) D) hχ

namespace UnitAssociative

open LanglandsTheory.Translations (stepsOperation)

/-- Both steps lie over the whole. -/
theorem card_leaves_pairSteps :
    (startPart (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1)).leaves.card =
      2 := by
  refine (congrArg Finset.card (Finset.eq_univ_of_forall fun (a : Fin 2) => ?_)).trans
    (Finset.card_fin 2)
  exact SubOperation.mem_leaves.2 (positionMap_stepsMap.{u + 1} (all 2) (surjective_all 1) a)

variable [CharZero k]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (CartesianMonoidalCategory.lift (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
    (CartesianMonoidalCategory.lift
      (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (CartesianMonoidalCategory.lift
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (v : Hecke.RootedFibre k H X (Hecke.outputPart (stepsOperation.{u} 1)))

/-- **The central element of two steps fixes the product of the values at the steps**, when the
start is half-twisted. -/
theorem hoCentre_stepCentre_app_eq_id
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        pairSteps.{u + 1} s)
    (hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩))
    {m : (Prestack.QCoh (Hecke.partFibre hR hR'
      (startPart (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1))).deRham :
        SSet.{u + 1}) _⦋0⦌}
    (θ : SSet.Edge (startTuple hR hR' hc hW hs (0 : Fin 1)) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd pairSteps.{u + 1}).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1)))) :
    let T := operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (Hecke.toOutputPart (stepsOperation.{u} 1))
    ((sliceTotal T v).hoCentre (Hecke.stepCentre hinv hpush hR hR' hC hC' hmul hcomp
        (Hecke.toOutputPart (stepsOperation.{u} 1)) isSplit_twoSteps eq_twoSteps
        (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun v)).app
        ((Prestack.sheafPullback (deRhamMap (elementsProj
          (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
          (T.toFunctor ⋙ coyoneda.obj (op v))))).obj (Truncated.HomotopyCategory.mk m)) = 𝟙 _ := by
  intro T
  refine hoCentre_app_eq_id_of_isHalfTwisted hR @hR' hc hW ⟨pairSteps.{u + 1}, s, hs⟩ (0 : Fin 1) hx
    (card_leaves_pairSteps.{u} ▸ even_two) _ _
    (Hecke.stepCentre_mul_self hinv @hpush hR @hR' hC @hC' hmul @hcomp _ isSplit_twoSteps
      eq_twoSteps (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun v)
    (fun i w => ⟨_, _, ?_, rfl⟩) θ hθ hθp
  obtain ⟨hc', h₁, h₂, -⟩ := Hecke.root_stepCentre hinv @hpush hR @hR' hC @hC' hmul @hcomp _
    isSplit_twoSteps eq_twoSteps (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun
    v w
  let a : Fin 2 := (startPart (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1})
    (0 : Fin 1)).leaves.orderEmbOfFin rfl i
  have hone : ∀ p, p = stepPartRun.{u} a := fun p =>
    (subsingleton_rootSet_of_hom_eq_id (stepsOperation.{u} 1).src a).elim p _
  have key := fun (hχ) => Hecke.isNegation_transport_map hR @hR' hC @hC' (toStepPart.{u} (p := 1) a)
    (D := stepRun a) (E := stepPartRun a) (isComap_stepRun a) hone _ hc' hχ
  refine key ?_
  revert h₁ h₂
  generalize a = a'
  fin_cases a' <;> intro h₁ h₂
  exacts [h₁, h₂]

end UnitAssociative

end LanglandsTheory

end
