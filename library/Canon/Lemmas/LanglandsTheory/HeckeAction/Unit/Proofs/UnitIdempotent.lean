import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitChains
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues

/-!
# The class at the chains of one colour of steps without modifications is idempotent

Chains of two steps whose parts at the steps and whose output are, through the inert operations,
one chain of one colour give this chain a class that is its own square, when the moves along the
inert maps and along the convolution are coCartesian.

## Main results

* `LanglandsTheory.HeckeAction.partClass_mul_self`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (NatOver card_leaves_eq_one)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras stepsChain inertChain
  inertPart inertMove inertStart stepAtStart stepPart toStepPart stepSpan spanToPart spanToIdentity
  stepInert)
open LanglandsTheory.UnitChains (rootedChains)

noncomputable section

namespace LanglandsTheory.HeckeAction

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g}
  (hW : leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {Z : ClassicalPrestack k}

/-- The class at a step in the chain of steps is that in the chain of its inert map. -/
theorem partClass_stepAtStart_eq (a : Fin 2)
    (Ψ : Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepPart.{u} a)) :
    partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 1)))
        (stepAtStart.{u} (p := 1) a) (card_leaves_eq_one _ rfl) Ψ =
      partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
        (inertStart.{u} a) (card_leaves_eq_one _ rfl) Ψ := by
  let τ : ComposableArrows FactorisationOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ ((stepsChain.{u} (p := 1)).obj 0)
  let x₀ : SubOperation FactorisationOperad.toFinPtd.{u + 1} τ := ⟨0, 0, 0, le_rfl, le_rfl, a⟩
  exact (partClass_eq_of_restrict (isPullback_localChains k H X) hW F hF
      (σ := stepsChain.{u} (p := 1)) (τ := τ) (θ := OrderHom.const _ (0 : Fin 2))
      (ComposableArrows.ext₀ rfl) (x := x₀) (x' := stepAtStart.{u} (p := 1) a) rfl rfl rfl HEq.rfl
      (card_leaves_eq_one _ rfl) (card_leaves_eq_one _ rfl) (Ψ := Ψ) (Ψ' := Ψ) rfl).trans
    (partClass_eq_of_restrict (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW F hF
      (σ := inertChain.{u} a) (τ := τ) (θ := OrderHom.const _ (0 : Fin 2))
      (ComposableArrows.ext₀ rfl) (x := x₀) (x' := inertStart.{u} a) rfl rfl rfl HEq.rfl
      (card_leaves_eq_one _ rfl) (card_leaves_eq_one _ rfl) (Ψ := Ψ) (Ψ' := Ψ) rfl).symm

/-- The class at the output of the chain of steps is that at the colour. -/
theorem partClass_steps_end
    (ζ : Z.toBasedCategory ⥤ᵇ
      rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))) :
    partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 1)))
        (endPart (π := FactorisationOperad.toFinPtd) (0 : Fin 1)) (card_leaves_eq_one _ rfl) ζ =
      partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
        (card_leaves_eq_one _ rfl) ζ :=
  partClass_eq_of_restrict (isPullback_localChains k H X) hW F hF
    (τ := colourChain.{u} 0) (θ := OrderHom.const _ (1 : Fin 2)) (ComposableArrows.ext₀ rfl)
    (x := colourPart.{u} 0) rfl rfl rfl HEq.rfl (card_leaves_eq_one _ rfl) _ rfl

/-- The class at the end of an inert map to a step is that at the colour. -/
theorem partClass_inert_end (a : Fin 2)
    (ζ : Z.toBasedCategory ⥤ᵇ
      rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))) :
    partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
        (endPart (π := FactorisationOperad.toFinPtd) (0 : Fin 1)) (card_leaves_eq_one _ rfl) ζ =
      partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
        (card_leaves_eq_one _ rfl) ζ :=
  partClass_eq_of_restrict (isPullback_localChains k H X) hW F hF
    (τ := colourChain.{u} 0) (θ := OrderHom.const _ (1 : Fin 2)) (ComposableArrows.ext₀ rfl)
    (x := colourPart.{u} 0) rfl rfl rfl HEq.rfl (card_leaves_eq_one _ rfl) _ rfl

/-- **The class at a step is that at the colour.** -/
theorem partClass_inert_start (a : Fin 2)
    (hinert : ∀ (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (hv : (spaceOperations k H X).app _ v = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} a)).obj (inertPart a 0))),
      IsCoCartesianEdge (moduleFamilyProj k)
        ((sectionAt F hF (inertChain.{u} a)).app _ (inertMove a v hv).edge))
    {part : Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepPart.{u} a)}
    {span : Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepSpan.{u} a)}
    {ζ : Z.toBasedCategory ⥤ᵇ
      rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))}
    (hspan : NatOver (spanToPart a) span part) (hspanζ : NatOver (spanToIdentity a) span ζ) :
    partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
        (inertStart.{u} a) (card_leaves_eq_one _ rfl) part =
      partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
        (endPart (π := FactorisationOperad.toFinPtd) (0 : Fin 1)) (card_leaves_eq_one _ rfl) ζ := by
  let π := FactorisationOperad.toFinPtd.{u + 1}
  let r : Fin (π.obj ((inertChain.{u} a).obj 1)).card := (0 : Fin 1)
  have hmem : ∀ b, b ∈ (startPart (π := π) r).leaves → b = a := fun b hb =>
    (UnitAssociative.stepInert_index_eq_some.{u} a).1 (SubOperation.mem_leaves.1 hb)
  have hcard : (startPart (π := π) r).leaves.card = 1 :=
    Finset.card_eq_one.2 ⟨a, Finset.eq_singleton_iff_unique_mem.2
      ⟨SubOperation.mem_leaves.2 ((UnitAssociative.stepInert_index_eq_some.{u} a).2 rfl), hmem⟩⟩
  have gen : ∀ b, b = a → ∃ Ψ : Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepPart.{u} b),
      (∀ g : stepSpan.{u} a ⟶ stepPart b, g.pre = 𝟙 _ → g.post = stepInert a →
        NatOver g span Ψ) ∧
      ∀ hb : (⟨0, 0, 0, le_rfl, le_rfl, b⟩ : SubOperation π (inertChain.{u} a)).leaves.card = 1,
        partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
            (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
            (inertStart.{u} a) (card_leaves_eq_one _ rfl) part =
          partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
            (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
            ⟨0, 0, 0, le_rfl, le_rfl, b⟩ hb Ψ := by
    rintro b rfl
    exact ⟨part, fun g h₁ h₂ => hspan.congr (Operation.Hom.ext h₁.symm h₂.symm), fun _ => rfl⟩
  choose Ψl hl hc using fun j => gen _ (hmem _
    (Finset.orderEmbOfFin_mem (startPart (π := π) r).leaves rfl j))
  refine (hc (Fin.cast hcard.symm 0) _).trans (partClass_eq_of_card_eq_one
    (isPullback_localChains k H X) hW (isCorrespondenceSection_sectionAt F hF (inertChain.{u} a))
    (r := r) (Ψ := span) (Ψe := ζ) (Ψl := Ψl)
    (hspanζ.congr (Operation.Hom.ext rfl ((inertChain.{u} a).map_id _).symm))
    (fun j => hl j _ ((inertChain.{u} a).map_id _) rfl) (fun v => hinert _ _) hcard).symm

/-- **The class at one colour of two steps without modifications is idempotent.** -/
theorem partClass_mul_self
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      IsCoCartesianEdge (moduleFamilyProj k)
        ((sectionAt F hF (inertChain.{u} i)).app _ (inertMove i a ha).edge))
    {ψ : Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepsOperation.{u} 1)}
    {part : ∀ i : Fin 2, Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepPart.{u} i)}
    {span : ∀ i : Fin 2, Z.toBasedCategory ⥤ᵇ rootedChains hR hR' (stepSpan.{u} i)}
    {ζ : Z.toBasedCategory ⥤ᵇ
      rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))}
    (hψζ : NatOver pairToIdentity ψ ζ) (hψ : ∀ i, NatOver (toStepPart i) ψ (part i))
    (hspan : ∀ i, NatOver (spanToPart i) (span i) (part i))
    (hspanζ : ∀ i, NatOver (spanToIdentity i) (span i) ζ)
    (hκ : ∀ v, IsCoCartesianEdge (moduleFamilyProj k)
      ((sectionAt F hF (stepsChain.{u} (p := 1))).app _
        (moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
          (σ := stepsChain.{u} (p := 1)) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl
          (Fin.zero_le 1) le_rfl (0 : Fin 1) _ (app_snd_partSpace
            (startPart (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1))
              (0 : Fin 1))
            ((partMapOf (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
              (startPart (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1))
                (0 : Fin 1)) ψ).app (op ⦋0⦌) v))).edge)) :
    partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
          (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
          (card_leaves_eq_one _ rfl) ζ *
        partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
          (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
          (card_leaves_eq_one _ rfl) ζ =
      partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW
        (isCorrespondenceSection_sectionAt F hF (colourChain.{u} 0)) (colourPart.{u} 0)
        (card_leaves_eq_one _ rfl) ζ := by
  let π := FactorisationOperad.toFinPtd.{u + 1}
  let r : Fin (π.obj ((stepsChain.{u} (p := 1)).obj 1)).card := (0 : Fin 1)
  have hall : (startPart (π := π) r).leaves = Finset.univ :=
    Finset.eq_univ_of_forall fun b => SubOperation.mem_leaves.2 rfl
  have h2 : (startPart (π := π) r).leaves.card = 2 := by
    rw [hall]
    exact Fintype.card_fin 2
  have h := partClass_eq_mul (isPullback_localChains k H X) hW
    (isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 1))) (r := r) (Ψ := ψ)
    (Ψe := ζ) (Ψl := fun j => part ((startPart (π := π) r).leaves.orderEmbOfFin rfl j))
    (hψζ.congr (Operation.Hom.ext rfl ((stepsChain.{u} (p := 1)).map_id _).symm))
    (fun j => (hψ _).congr (Operation.Hom.ext ((stepsChain.{u} (p := 1)).map_id _).symm rfl))
    hκ h2
  have hleaf := fun a : Fin 2 => (partClass_stepAtStart_eq hW F hF a (part a)).trans
    ((partClass_inert_start hW F hF a (hinert a) (hspan a) (hspanζ a)).trans
      (partClass_inert_end hW F hF a ζ))
  exact ((((partClass_steps_end hW F hF ζ).symm.trans h)).trans
    (congrArg₂ (· * ·) (hleaf _) (hleaf _))).symm

end LanglandsTheory.HeckeAction

end
