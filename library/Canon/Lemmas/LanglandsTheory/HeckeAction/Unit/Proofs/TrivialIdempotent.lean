import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.CarriedUnit
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitIdempotent

/-!
# The value on trivial modifications is idempotent

For a section of the crystals on the local spaces whose moves along the inert maps to the steps are
coCartesian, and whose moves along the convolution of two steps are coCartesian at the points whose
steps carry the chain of one colour of a trivial modification, the sheaf of the value at the colour
on trivial modifications has a class that is its own square.

See more: Gaitsgory's outline for GL(2), on spherical units.

## Main results

* `LanglandsTheory.sheafClass_mul_self_of_trivialValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (IsMapOver card_leaves_eq_one)
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras stepsChain stepsWhole inertChain
  inertPart inertMove IsStep)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (hW : leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

include hR hR' hW in
/-- **A sheaf with the value of the colour on trivial modifications is idempotent.** -/
theorem sheafClass_mul_self_of_trivialValue
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      IsCoCartesianEdge (moduleFamilyProj k)
        ((sectionAt F hF (inertChain.{u} i)).app _ (inertMove i a ha).edge))
    (hpair : ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (stepsChain.{u} (p := 1))).obj (stepsWhole (p := 1))))
      (Y : RootedChainPoint.{u, u + 1} k H X), chainsOf a = ComposableArrows.mk₀ Y →
      ∀ (z : DroppedChain χ hχ) (C : RootedChainPoint.{u, u + 1} k H X)
        (hC : C.chain.operation = ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))
        (m : (trivialModification χ hχ 0).obj ((toForgetChain χ hχ 0).obj z) ⟶
          Collage.right (.inl ⟨colourIdentity.{u} 0, C, hC⟩)),
        IsMapOver (HeckeChain.toBase χ hχ)
          ((unitInsertion.{u + 1} 0).toBaseOperation.map (unitSingle.{u + 1} 0).longToInsert) m →
        (∀ i, IsStep (p := 1) i Y C) →
          IsCoCartesianEdge (moduleFamilyProj k)
            ((sectionAt F hF (stepsChain.{u} (p := 1))).app _
              (moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
                (σ := stepsChain.{u} (p := 1)) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl
                (Fin.zero_le 1) le_rfl (0 : Fin 1) a ha).edge))
    (x : (Prestack.QCoh (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1.1.1 =
      trivialValue hχ hG (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0))) :
    Prestack.sheafClass x * Prestack.sheafClass x = Prestack.sheafClass x := by
  obtain ⟨ψ, part, span, ζ, hψζ, hψ, hspan, hspanζ, hζ⟩ := exists_unitSteps χ hχ hG hR hR'
  rw [sheafClass_eq_partClass_of_trivialValue hχ hG hR hR' hW _ (card_leaves_eq_one _ rfl) hζ x hx]
  refine HeckeAction.partClass_mul_self hW F hF hinert hψζ hψ hspan hspanζ fun v => ?_
  obtain ⟨m, hm, -⟩ := hζ
  let z : DroppedChain χ hχ := ClassicalPrestack.classicalPointAt v
  refine hpair _ _ (ψ.obj z).1 ?_ z (ζ.obj z).1 (ζ.obj z).2 (m z) (hm z) fun i => ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Hecke.fibreSpaceIso_hom_chains hR hR'
      (isPullback_localChains k H X) hW
      (Hecke.partOperation (startPart (π := FactorisationOperad.toFinPtd)
        (σ := stepsChain.{u} (p := 1)) (0 : Fin 1)))) (op ⦋0⦌))
      ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap ψ)).app _ v)).trans ?_
    exact ComposableArrows.ext₀ rfl
  · obtain ⟨l, hl, -⟩ := hψ i
    obtain ⟨n, hn, -⟩ := hspan i
    obtain ⟨g, hg, -⟩ := hspanζ i
    exact ⟨(part i).obj z |>.1, (span i).obj z |>.1, l z, n z, g z, hl z, hn z, hg z⟩

end LanglandsTheory

end
