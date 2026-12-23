import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourLifts
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.IdleChains
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.TwoColours
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts

/-!
# Chains of two steps whose steps are trivial modifications

From the chains over the projection there are, naturally, chains of two steps, their parts at the
steps, the inert chains over them and one chain of one colour, related as the steps are to the
chain of steps and the convolution to its output; this one chain is that of the trivial
modification.

## Main results

* `LanglandsTheory.exists_unitSteps`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (NatOver)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (stepPart toStepPart stepSpan spanToPart spanToIdentity
  stepsMap all surjective_all)
open LanglandsTheory.TwoColours

noncomputable section

namespace LanglandsTheory

/-- The map of operations of the convolution of two steps to the identity at its output. -/
def pairToIdentity : stepsOperation.{u} 1 ⟶
    FactorisationOperation.identity (FactorisationColour.whole 0 true) :=
  ⟨stepsMap (all 2) (surjective_all 1), 𝟙 _,
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _),
    congrFun (positionMap_id (π := FactorisationOperad.toFinPtd) _) _⟩

/-- The Hecke map to the identity of its colour. -/
abbrev actedToColour : actedOperation.{u} 0 ⟶ (colourIdentity.{u} 0).whole :=
  (unitInsertion.{u + 1} 0).toBaseOperation.map (unitSingle.{u + 1} 0).longToInsert

namespace UnitChains

/-- The convolution of two colours. -/
abbrev pairColour : ColourOperation.{u + 1} :=
  ⟨pairObject.{u}, heckeObject 0, join, onlyColour.{u + 1} 0⟩

/-- One of two colours. -/
abbrev partAtColour (i : Fin 2) : ColourOperation.{u + 1} :=
  ⟨pairObject.{u}, pairObject, 𝟙 _, i⟩

/-- The inert map to the first colour. -/
abbrev firstSpan : ColourOperation.{u + 1} :=
  ⟨pairObject.{u}, heckeObject 0, inert 0, onlyColour.{u + 1} 0⟩

/-- The first acts and the second is the output. -/
abbrev secondSpan : ColourOperation.{u + 1} :=
  ⟨pairObject.{u}, keptObject, actFirst, (0 : Fin 1)⟩

/-- The colour kept. -/
abbrev keptColour : ColourOperation.{u + 1} :=
  ⟨keptObject.{u}, keptObject, 𝟙 _, (0 : Fin 1)⟩

/-- The colour as the kept one. -/
abbrev keptSpan : ColourOperation.{u + 1} :=
  ⟨heckeObject.{u + 1} 0, keptObject, keepInclusion, (0 : Fin 1)⟩

end UnitChains

open UnitChains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)

/-- The chains over the projection. -/
abbrev UnitChains.droppedChains : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) :=
  (chainPrestack χ hχ hG (droppedOperation.{u} 0)).toBasedCategory

/-- The chains with roots over an operation of colours. -/
abbrev UnitChains.rootedChains (ρ : FactorisationOperation.{u + 1}) :
    BasedCategory.{u, u + 1} (CommAlgCat.{u} k) :=
  (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ).toBasedCategory

/-- **The chains of two steps that are trivial modifications.** -/
theorem exists_unitSteps :
    ∃ (ψ : droppedChains χ hχ hG ⥤ᵇ rootedChains hR hR' (stepsOperation.{u} 1))
      (part : ∀ i : Fin 2, droppedChains χ hχ hG ⥤ᵇ rootedChains hR hR' (stepPart.{u} i))
      (span : ∀ i : Fin 2, droppedChains χ hχ hG ⥤ᵇ rootedChains hR hR' (stepSpan.{u} i))
      (ζ : droppedChains χ hχ hG ⥤ᵇ
        rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))),
      NatOver pairToIdentity ψ ζ ∧ (∀ i, NatOver (toStepPart i) ψ (part i)) ∧
        (∀ i, NatOver (spanToPart i) (span i) (part i)) ∧
        (∀ i, NatOver (spanToIdentity i) (span i) ζ) ∧
        NatOver actedToColour (trivialFibreMap χ hχ 0 hG)
          (ζ.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) hR hR' (colourIdentity 0))) := by
  -- maps of operations
  let a₂ : (idleOperation (join.{u} ≫ heckeMap 0)).toOperationObj ⟶ pairColour.whole :=
    ⟨𝟙 _, heckeMap 0, Category.id_comp _, rfl⟩
  let wj : (idleOperation (join.{u} ≫ heckeMap 0)).toOperationObj ⟶
      (idleOperation (heckeMap.{u + 1} 0)).toOperationObj :=
    ⟨join, 𝟙 _, congrArg (join ≫ ·) (Category.comp_id _),
      congrFun (positionMap_id (π := toFinPtd) _) _⟩
  let bJ : pairColour.{u} ⟶ colourIdentity 0 :=
    (⟨join, 𝟙 _, (congrArg (join ≫ ·) (Category.id_comp _)).trans (Category.comp_id _),
      congrFun (positionMap_id (π := toFinPtd) _) _⟩ : pairColour.whole ⟶ (colourIdentity 0).whole)
  let bP : ∀ i, pairColour.{u} ⟶ partAtColour i := fun i =>
    (⟨𝟙 _, join, (Category.id_comp _).trans (Category.id_comp _), by fin_cases i <;> rfl⟩ :
      pairColour.whole ⟶ (partAtColour i).whole)
  let oρ : (idleOperation (join.{u} ≫ heckeMap 0)).toOperationObj ⟶
      (idleOperation actFirst.{u}).toOperationObj :=
    ⟨𝟙 _, actKept, (Category.id_comp _).trans actFirst_comp_actKept, rfl⟩
  let o₀ : (idleOperation (inert.{u} 0 ≫ heckeMap 0)).toOperationObj ⟶
      (idleOperation actFirst.{u}).toOperationObj :=
    ⟨𝟙 _, forgetKept, (Category.id_comp _).trans actFirst_comp_forgetKept, rfl⟩
  let oP : (idleOperation actFirst.{u}).toOperationObj ⟶ (partAtColour 0).whole :=
    ⟨𝟙 _, actFirst, (Category.id_comp _).trans (Category.id_comp _), rfl⟩
  let aS₀ : (idleOperation (inert.{u} 0 ≫ heckeMap 0)).toOperationObj ⟶ firstSpan.whole :=
    ⟨𝟙 _, heckeMap 0, Category.id_comp _, rfl⟩
  let w₀ : (idleOperation (inert.{u} 0 ≫ heckeMap 0)).toOperationObj ⟶
      (idleOperation (heckeMap.{u + 1} 0)).toOperationObj :=
    ⟨inert 0, 𝟙 _, congrArg (inert 0 ≫ ·) (Category.comp_id _),
      congrFun (positionMap_id (π := toFinPtd) _) _⟩
  let bS₀ : firstSpan.{u} ⟶ partAtColour 0 :=
    (⟨𝟙 _, inert 0, (Category.id_comp _).trans (Category.id_comp _), rfl⟩ :
      firstSpan.whole ⟶ (partAtColour 0).whole)
  let bI₀ : firstSpan.{u} ⟶ colourIdentity 0 :=
    (⟨inert 0, 𝟙 _, (congrArg (inert 0 ≫ ·) (Category.id_comp _)).trans (Category.comp_id _),
      congrFun (positionMap_id (π := toFinPtd) _) _⟩ : firstSpan.whole ⟶ (colourIdentity 0).whole)
  let aS : (idleOperation (join.{u} ≫ heckeMap 0)).toOperationObj ⟶ secondSpan.whole :=
    ⟨𝟙 _, actKept, (Category.id_comp _).trans actFirst_comp_actKept, rfl⟩
  let wS : (idleOperation (join.{u} ≫ heckeMap 0)).toOperationObj ⟶
      (idleOperation actKept.{u}).toOperationObj :=
    ⟨actFirst, 𝟙 _, (congrArg (actFirst ≫ ·) (Category.comp_id _)).trans actFirst_comp_actKept,
      congrFun (positionMap_id (π := toFinPtd) _) _⟩
  let aY : (idleOperation actKept.{u}).toOperationObj ⟶ keptColour.whole :=
    ⟨𝟙 _, actKept, (Category.id_comp _).trans (Category.id_comp _), rfl⟩
  let bSY : secondSpan.{u} ⟶ keptColour :=
    (⟨actFirst, 𝟙 _, (congrArg (actFirst ≫ ·) (Category.id_comp _)).trans (Category.comp_id _),
      congrFun (positionMap_id (π := toFinPtd) _) _⟩ : secondSpan.whole ⟶ keptColour.whole)
  let bS₁ : secondSpan.{u} ⟶ partAtColour 1 :=
    (⟨𝟙 _, actFirst, (Category.id_comp _).trans (Category.id_comp _), rfl⟩ :
      secondSpan.whole ⟶ (partAtColour 1).whole)
  let aK : (idleOperation (heckeMap.{u + 1} 0)).toOperationObj ⟶ keptSpan.whole :=
    ⟨𝟙 _, actKept, (Category.id_comp _).trans keepInclusion_comp_actKept, rfl⟩
  let wK : (idleOperation (heckeMap.{u + 1} 0)).toOperationObj ⟶
      (idleOperation actKept.{u}).toOperationObj :=
    ⟨keepInclusion, 𝟙 _,
      (congrArg (keepInclusion ≫ ·) (Category.comp_id _)).trans keepInclusion_comp_actKept,
      congrFun (positionMap_id (π := toFinPtd) _) _⟩
  let bKY : keptSpan.{u} ⟶ keptColour :=
    (⟨keepInclusion, 𝟙 _, (congrArg (keepInclusion ≫ ·) (Category.id_comp _)).trans
      (Category.comp_id _), congrFun (positionMap_id (π := toFinPtd) _) _⟩ :
      keptSpan.whole ⟶ keptColour.whole)
  let bKI : keptSpan.{u} ⟶ colourIdentity 0 :=
    (⟨𝟙 _, keepInclusion, (Category.id_comp _).trans (Category.id_comp _), rfl⟩ :
      keptSpan.whole ⟶ (colourIdentity 0).whole)
  -- lifts of a relation to chains with roots
  have lift : ∀ {τ : ColourOperation.{u + 1}} {σ} {g : σ ⟶ τ.whole}
      {Φ : droppedChains χ hχ hG ⥤ᵇ (chainPrestack χ hχ hG σ).toBasedCategory}
      (Ψ : droppedChains χ hχ hG ⥤ᵇ (chainPrestack χ hχ hG τ.whole).toBasedCategory),
      NatOver (hfac := existsUnique_factor_of_leftFibrations hG) g Φ Ψ →
      ∃ φ : droppedChains χ hχ hG ⥤ᵇ rootedChains hR hR' (ColourOperation.toFactorisation.obj τ),
        NatOver (hfac := existsUnique_factor_of_leftFibrations hG) g Φ
          (φ.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) hR hR' τ)) := fun Ψ h => by
    obtain ⟨φ, hφ⟩ := Hecke.exists_colourLift (hR := hR) (hR' := hR') Ψ
    exact ⟨φ, (h.comp hφ.symm).congr (Category.comp_id _)⟩
  -- the chains and their relations
  obtain ⟨ζ, hζ⟩ := lift _ (NatOver.transport (trivialFibreMap χ hχ 0 hG) actedToColour)
  have hHζ := ((natOver_idleFunctor_trivialFibreMap χ hχ hG).comp hζ).congr (Category.id_comp _)
  obtain ⟨ψ, hψ⟩ := lift _ (NatOver.transport (idleFunctor χ hχ hG (join.{u} ≫ heckeMap 0)) a₂)
  have hψζ : NatOver ((KeptOperation.toWhole algebraEmbedding).map bJ) _ _ :=
    hψ.factor ((natOver_idleFunctor χ hχ hG wj).comp hHζ) (Operation.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  choose part hpart using fun i => lift _ (hψ.comp (NatOver.transport
    (ψ.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hR hR' _))
    ((KeptOperation.toWhole algebraEmbedding).map (bP i))))
  have hψpart : ∀ i, NatOver ((KeptOperation.toWhole algebraEmbedding).map (bP i)) _ _ := fun i =>
    hψ.factor (hpart i) rfl
  -- the first step
  have hρ₀ : NatOver oP _ _ := (natOver_idleFunctor χ hχ hG oρ).factor (hpart 0)
    (Operation.Hom.ext rfl actFirst_comp_actKept)
  obtain ⟨span₀, hspan₀⟩ :=
    lift _ (NatOver.transport (idleFunctor χ hχ hG (inert.{u} 0 ≫ heckeMap 0)) aS₀)
  have hs₀ : NatOver ((KeptOperation.toWhole algebraEmbedding).map bS₀) _ _ :=
    hspan₀.factor ((natOver_idleFunctor χ hχ hG o₀).comp hρ₀) (Operation.Hom.ext rfl
      actFirst_comp_forgetKept.symm)
  have hi₀ : NatOver ((KeptOperation.toWhole algebraEmbedding).map bI₀) _ _ :=
    hspan₀.factor ((natOver_idleFunctor χ hχ hG w₀).comp hHζ) (Operation.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  -- the second step
  obtain ⟨span₁, hspan₁⟩ :=
    lift _ (NatOver.transport (idleFunctor χ hχ hG (join.{u} ≫ heckeMap 0)) aS)
  have hs₁ : NatOver ((KeptOperation.toWhole algebraEmbedding).map bS₁) _ _ :=
    hspan₁.factor (hpart 1) (Operation.Hom.ext rfl (actFirst_comp_actKept.trans rfl))
  obtain ⟨kept, hkept⟩ := lift _ (NatOver.transport (idleFunctor χ hχ hG actKept.{u}) aY)
  have hsY : NatOver ((KeptOperation.toWhole algebraEmbedding).map bSY) _ _ :=
    hspan₁.factor ((natOver_idleFunctor χ hχ hG wS).comp hkept) (Operation.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  obtain ⟨keep, hkeep⟩ := lift _ (NatOver.transport (idleFunctor χ hχ hG (heckeMap.{u + 1} 0)) aK)
  have hkY : NatOver ((KeptOperation.toWhole algebraEmbedding).map bKY) _ _ :=
    hkeep.factor ((natOver_idleFunctor χ hχ hG wK).comp hkept) (Operation.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hkI : NatOver ((KeptOperation.toWhole algebraEmbedding).map bKI) _ _ :=
    hkeep.factor hHζ (Operation.Hom.ext (Category.id_comp _) keepInclusion_comp_actKept)
  -- the chains with roots
  have hYζ : NatOver (𝟙 (FactorisationOperation.identity (FactorisationColour.whole 0 true)))
      kept ζ :=
    (hkY.of_colourChains.congr (f' := 𝟙 _) (Operation.Hom.ext rfl rfl)).symm.comp
      (hkI.of_colourChains.congr (f' := 𝟙 _) (Operation.Hom.ext rfl rfl)) |>.congr
        (Category.id_comp _)
  refine ⟨ψ, part, Fin.cons span₀ (Fin.cons span₁ fun i => i.elim0), ζ,
    hψζ.of_colourChains.congr (Operation.Hom.ext rfl rfl),
    fun i => (hψpart i).of_colourChains.congr (Operation.Hom.ext rfl rfl), ?_, ?_, hζ⟩
  · exact Fin.forall_fin_two.2 ⟨hs₀.of_colourChains.congr (Operation.Hom.ext rfl rfl),
      hs₁.of_colourChains.congr (Operation.Hom.ext rfl rfl)⟩
  · exact Fin.forall_fin_two.2 ⟨hi₀.of_colourChains.congr (Operation.Hom.ext rfl rfl),
      ((hsY.of_colourChains.congr (f' := spanToIdentity 1) (Operation.Hom.ext rfl rfl)).comp
        hYζ).congr (Category.comp_id _)⟩

end LanglandsTheory

end
