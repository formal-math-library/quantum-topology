import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart

/-!
# Universal pushes of the sheaves on the local spaces

When chains with roots are cofibred in groupoids over operations and algebras and their transports
to the parts at outputs are universally left adjointable, tuples of sheaves on the local spaces
have universal pushes over every operator.

## Main results

* `LanglandsTheory.isPullback_localChains`: the points over animated algebras are the chains over
  the reduced algebras.
* `LanglandsTheory.hasUniversalPushes_localPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- Chains in the product are pairs of chains. -/
theorem operationChains_lift {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
    (q : C ⥤ OperationWithAlgebra k) :
    lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)) ≫ operationChains = nerveMap q :=
  rfl

/-- Pairs of chains are determined by the chain in the product. -/
theorem mono_operationChains (k : Type u) [Field k] : Mono (operationChains (k := k)) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (mono_iff_injective _).2 fun x y h => ?_
  exact Prod.ext (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ =>
    z ⋙ CategoryTheory.Prod.fst _ _) h) (congrArg
      (fun z : ComposableArrows (OperationWithAlgebra k) _ => z ⋙ CategoryTheory.Prod.snd _ _) h)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- The points of the local spaces over operations and animated algebras are the chains with roots
over the operations and the reduced algebras. -/
theorem isPullback_localChains :
    IsPullback (automorphicPoints.toChains k H X)
      (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) := by
  have := mono_operationChains k
  have e : lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
      (automorphicPoints k H X).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  rw [e]
  refine IsPullback.mk' ((cancel_mono (operationChains (k := k))).1 ?_)
    (fun T φ φ' h₁ h₂ => pullback.hom_ext h₂ h₁) fun T a b h =>
      ⟨pullback.lift b a ?_, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  · simp only [Category.assoc, operationChains_lift]
    exact pullback.condition.symm
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ operationChains (k := k)) h.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (operationChains_lift _)))

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hL in
/-- The points of the local spaces form a left fibration. -/
theorem leftFibrations_localPoints :
    leftFibrations (lift (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) := by
  rw [show lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
    (automorphicPoints k H X).hom from
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)]
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _).flip hL

variable [CharZero k]

/-- **Universal pushes on the local spaces**, from universal left adjointability of the transports
to the parts at outputs. -/
theorem hasUniversalPushes_localPoints
    (hOut : ∀ ρ : FactorisationOperation.{u + 1}, Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        (Hecke.toOutputPart ρ))))
    (σ : ComposableArrows FactorisationOperad.{u + 1} 1) :
    HasUniversalPushes
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      σ := by
  refine hasUniversalPushes_of_transports (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) fun c => ?_
  have key : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (RootedChainPoint.toBase k H X)
          (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
          o)) := by
    intro ρ g hg o e₁ e₂
    subst hg
    rw [show o = Hecke.toOutputPart ρ from Operation.Hom.ext e₁ e₂]
    exact hOut ρ
  exact key ((SubOperation.toOperation σ).obj (startPart c)) _ (σ.map_id 1)
    ((SubOperation.toOperation σ).map (pushHom c)) rfl (σ.map_id 1)

end LanglandsTheory

end
