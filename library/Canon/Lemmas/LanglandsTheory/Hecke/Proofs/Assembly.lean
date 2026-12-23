import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.ReductiveFibrations
import Canon.Lemmas.LanglandsSpectral.HK.ActionOfFamilies
import Canon.Lemmas.LanglandsTheory.Hecke.SquaresAgree
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable
import Canon.Lemmas.LanglandsTheory.Hecke.DetLineExists
import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.ClassicalLanglands.Curve
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.Lemmas.SatakeTheory.HeckeAction.Laws
import Canon.Lemmas.SatakeTheory.HeckeAction.Proofs.SatakeFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarEdges

/-!
# The clauses of the Hecke action theorem from their inputs

The determinant line exists, push-forward along `h'` is linear, keeps the twists and commutes with
base change, and the automorphic family
over the sources of a Satake functor is an action with commuting squares once the automorphic family
is a coCartesian fibration, relative determinants of runs have images and composites and units act
trivially.

## Main results

* `LanglandsTheory.heckeAction_clauses`: the action and its three composition laws.
* `LanglandsTheory.heckeFunctorsAct_of_pieces`: all clauses together.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite Limits ClassicalLanglands DerivedGeometry SSet InfinityCat LanglandsStatement

namespace LanglandsTheory

open SymmetricMonoidalInfinityCategory HeckeActionOperad SatakeTheory
open scoped TensorProduct

section Action

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The action and its composition laws**: left fibrations of chains with roots on the curve
and on discs, a coCartesian family, scalars of coCartesian edges that are coCartesian, and units
over one Hecke colour make the automorphic family over the sources of `S` an action in which the
three squares of operations agree by the comparison of transports. -/
theorem heckeAction_clauses
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hK : ∀ e, IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e →
      IsCoCartesianEdge (scalarFamily.proj k)
        ((globalAutomorphicFamily.keepScalars χ hχ).app _ e))
    {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hc : ∀ (n : ℕ) (v : (representationFamily X BG) _⦋0⦌), U n v →
      (representationFamily.proj X BG).app _ v = nerveEquiv.symm (heckeObject.{u + 1} n).points)
    (hU : IsUnitalAt
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
        globalAutomorphicFamily.proj χ hχ)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U) :
    let p := pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
      globalAutomorphicFamily.proj χ hχ
    let e {a b : HeckeActionOperad.{u + 1}} (f : a ⟶ b) := nerve.edgeMk f
    let canonical {a b b' c : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} (f : Edge a b)
        (g : Edge b c) (f' : Edge a b') (g' : Edge b' c) :=
      ∃ (d : Edge a c) (σ : Edge.CompStruct f g d) (σ' : Edge.CompStruct f' g' d),
        Nonempty (CanonicalEquivalence p σ σ')
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S ≫ representationFamily.proj X BG =
          p ≫ nerveMap HeckeActionOperad.algebraPart ∧
        IsCoCartesianFibration p ∧
        (∀ e, IsCoCartesianEdge p e → IsLocallyCoCartesianEdge (representationFamily.proj X BG)
          ((pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S).app _ e)) ∧
        IsUnitalAt p (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U) ∧
      (∀ (n m : ℕ) (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q),
        canonical (e (heckeMap n)) (e (moduleDiagonal q)) (e (colourDiagonal q hq))
          (e (heckeMap m))) ∧
      ∀ n m : ℕ,
        canonical (e (convolveMap n m)) (e (heckeMap (n + m + 1))) (e (actFirstMap n m))
          (e (actSecondMap n m)) ∧
        canonical (e (convolveMap n m)) (e (disjointMap n m)) (e (exteriorMap n m))
          (e (𝟙 (disjointObject n m))) := by
  have h := isHeckeAction_satakeFamily hχ hS hG hL hA hK hc hU
  have hl := h.2.2.2.2
  refine ⟨⟨hl.colours_comp, h.isCoCartesianFibration, fun e he => ?_, h.unit⟩,
    fun n m q hq => agree_diagonal h.isCoCartesianFibration q hq, fun n m =>
      ⟨agree_convolve h.isCoCartesianFibration n m, agree_disjoint h.isCoCartesianFibration n m⟩⟩
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    hl.isCoCartesianFibration_colours _).1 (hl.isCoCartesianEdge_colours e he)

end Action

/-- **Hecke functors act**, from its inputs: ratios of determinant lines along modifications,
images and composites of relative determinants of runs, coCartesianness of the automorphic family
and the action of units. -/
theorem heckeFunctorsAct_of_pieces (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hH : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ))
    (hratio : ∀ L : StackLine (bunStack X (hopfGroup k H)), IsDetLine L →
      ∃ χ : RatioFamily.{u, u + 1} L, IsDetRatio χ)
    (hrunPush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hrunMul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hrunComp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (hfamily : ∀ (L : StackLine (bunStack X (hopfGroup k H))), IsDetLine L →
      ∀ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
        IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hunit : ∀ (L : StackLine (bunStack X (hopfGroup k H))), IsDetLine L →
      ∀ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
        (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
        IsUnitalAt
          (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
            globalAutomorphicFamily.proj χ hχ)
          (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
          (fun n v => ∃ V : PowerRepresentation k Hd (n + 1), Module.finrank k V.carrier = 1 ∧
            (∀ i x, V.coact i x = x ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v)) :
    let G := hopfGroup k H
    (∃ L : StackLine (bunStack X G), IsDetLine L) ∧
    ∀ (L : StackLine (bunStack X G)), IsDetLine L →
      (∃ χ : RatioFamily.{u, u + 1} L, IsDetRatio χ) ∧
      (∀ n : ℕ, let ι := ULift.{u} (Fin n)
          ∀ (Hl : ClassicalPrestack k) (ρ : StackLine Hl)
          (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ Hl.toBasedCategory)
          (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
            (L.pullback (heckeModified X G ι)))
          (T : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T.hom)
          (g : (pointsStack T PUnit.{u+1}).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory),
          let T₀ := pointsStack T PUnit.{u+1}
          let target := heckeGerbeTarget L ρ r g φ
          let pull {Y Z : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :=
            Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)
          HasLinearLeftAdjoint (Prestack.qcohProj _) (Prestack.qcohProj _)
              (Prestack.pullback (ClassicalPrestack.deRhamMap target)) ∧
            LeftAdjointRestricts (pull target)
              (heckeTwisted L ρ r g) (halfTwistedProd L T₀) ∧
            ∀ (T' : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T'.hom)
              (t : (pointsStack T' PUnit.{u+1}).toBasedCategory ⥤ᵇ T₀.toBasedCategory),
              LeftAdjointsCommute (pull target)
                (pull (heckeGerbeTarget L ρ r (t.comp g) φ))
                (pull (heckeGerbeBaseChange L ρ r g t))
                (pull (rootGerbeBaseChange L t))) ∧
      ∀ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
        (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
        ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
          IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
          let colours := globalAutomorphicFamily.keepColours χ hχ
          let p := pullback.fst colours S ≫ globalAutomorphicFamily.proj χ hχ
          let e {a b : HeckeActionOperad.{u + 1}} (f : a ⟶ b) := nerve.edgeMk f
          let canonical {a b b' c : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} (f : Edge a b)
              (g : Edge b c) (f' : Edge a b') (g' : Edge b' c) :=
            ∃ (d : Edge a c) (σ : Edge.CompStruct f g d) (σ' : Edge.CompStruct f' g' d),
              Nonempty (CanonicalEquivalence p σ σ')
          (pullback.snd colours S ≫ representationFamily.proj X BG =
              p ≫ nerveMap HeckeActionOperad.algebraPart ∧
            IsCoCartesianFibration p ∧
            (∀ e, IsCoCartesianEdge p e →
              IsLocallyCoCartesianEdge (representationFamily.proj X BG)
                ((pullback.snd colours S).app _ e)) ∧
            IsUnitalAt p (pullback.snd colours S)
              (fun n v => ∃ V : PowerRepresentation k Hd (n + 1),
                Module.finrank k V.carrier = 1 ∧
                (∀ i x, V.coact i x = x ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v)) ∧
          (∀ (n m : ℕ) (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q),
            canonical (e (heckeMap n)) (e (moduleDiagonal q)) (e (colourDiagonal q hq))
              (e (heckeMap m))) ∧
          ∀ n m : ℕ,
            canonical (e (convolveMap n m)) (e (heckeMap (n + m + 1))) (e (actFirstMap n m))
              (e (actSecondMap n m)) ∧
            canonical (e (convolveMap n m)) (e (disjointMap n m)) (e (exteriorMap n m))
              (e (𝟙 (disjointObject n m))) := by
  refine ⟨exists_detLine H X, fun L hL => ⟨hratio L hL, ?_, ?_⟩⟩
  · intro n ι Hl ρ r φ T hT g
    exact SatakeTheory.Hecke.heckePushforward_clauses hH L ρ r g φ
  · intro χ hχ BG η hη S hS
    obtain ⟨hLoc, hG⟩ := leftFibrations_chains_of_laws hH hrunPush hrunMul hrunComp
    have hA := hfamily L hL χ hχ
    exact heckeAction_clauses hχ hS.1 (hG L χ hχ) hLoc hA
      (fun _ => isCoCartesianEdge_keepScalars hH χ hχ)
      (fun n v ⟨_, _, _, hv, _⟩ => hv.trans (ComposableArrows.ext₀ rfl))
      (hunit L hL χ hχ BG η hη S hS)

end LanglandsTheory

end
