import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpectatorMoves

/-!
# Points over steps with spectators

A point of the local Hecke spaces over the part at one output of a convolution of steps comes,
over a constant algebra, from a point over the composite with the selection of that output: that
part has the labels, nodes and runs of the composite.  The point lies also over the composite of
the selection of the steps over the output with their convolution.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_spaceLift`: lifts along bijective parts;
* `LanglandsTheory.UnitAssociative.isBijectivePart_spectatorPart`;
* `LanglandsTheory.UnitAssociative.exists_spectatorLift`: the points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver IsBijectivePart)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

variable {p q' : ℕ} (f : Fin p →o Fin q') (hf : Function.Surjective f) (b₀ : Fin q')

/-- The map to the part at the kept output. -/
abbrev spectatorPart :
    (⟨steps.{u + 1} p, steps 1, stepsMap f hf ≫ selectSteps (fun _ : Fin 1 => b₀)
      (Function.injective_of_subsingleton _), (0 : Fin 1)⟩ : FactorisationOperation.{u + 1}) ⟶
      ⟨steps p, steps q', stepsMap f hf, b₀⟩ :=
  ⟨𝟙 _, selectSteps (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _),
    Category.id_comp _,
    (positionMap_selectSteps_eq_some (a := b₀) (b := (0 : Fin 1)) (fun _ : Fin 1 => b₀)
      (Function.injective_of_subsingleton _)).2 rfl⟩

/-- The part at the kept output has the labels, nodes and runs of the whole. -/
theorem isBijectivePart_spectatorPart : IsBijectivePart (spectatorPart.{u} f hf b₀) := by
  refine Hecke.isBijectivePart_of_inputs
    (fun _ _ ha hb => (Option.some_injective _ ha).trans (Option.some_injective _ hb).symm)
    (fun _ _ _ => trivial) Function.bijective_id id
    (Set.Subset.antisymm inputsBelow_subset fun (a : Fin p) ha => ⟨rfl, a, trivial, rfl, ?_⟩)
  have h := ha.2
  obtain ⟨x, hx, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
  obtain rfl : f a = x := Option.some_injective _ hx
  exact congrArg some ((positionMap_selectSteps_eq_some.{u + 1} (fun _ : Fin 1 => b₀)
    (Function.injective_of_subsingleton _) (a := f a) (b := (0 : Fin 1))).1 hb).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hinv hpush hmul hcomp in
/-- **Points over a part with the same nodes and runs lift over a constant algebra.** -/
theorem exists_spaceLift {ρ τ : FactorisationOperation.{u + 1}} (o : ρ ⟶ τ)
    (ho : IsBijectivePart o) (b : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀ τ) :
    ∃ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (e : SSet.Edge a b),
      (spaceOperations k H X).app _ a = ComposableArrows.mk₀ ρ ∧
        (spaceOperations k H X).app _ e.edge = ComposableArrows.mk₁ o ∧
          (spaceAlgebras k H X).app _ e.edge =
            (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a) := by
  obtain ⟨B, hB, hBR, hBop⟩ := exists_chain_of_spacePoint b
  obtain rfl : B.chain.operation = τ :=
    congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hBop.symm.trans hb)
  obtain ⟨A, m, ⟨hA, _, hAB, em⟩, -⟩ :=
    Hecke.exists_rootedBackLift hinv hpush hmul hcomp B o ho
  obtain ⟨a, ha, haR, haop⟩ := exists_spacePoint (algebrasOf b) A (hAB.trans hBR)
  obtain ⟨e, -, heR, heop⟩ := exists_spaceEdge (algebrasOf b) (hAB.trans hBR) hBR m
    (congrArg Prod.snd em) ha haR hB rfl
  exact ⟨a, e, haop.trans (ComposableArrows.ext₀ hA),
    heop.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst em)).trans (mk₁_conj hA o rfl)),
    heR.trans (congrArg ((DGAlgebra k).σ 0) haR.symm)⟩

variable {m : ℕ} (ι : Fin (m + 1) →o Fin p) (hι : StrictMono ι)
  (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)

include hinv hpush hmul hcomp hfι in
/-- **A point over the part at an output lifts to the steps with spectators and lies over the
selection of the steps over the output.** -/
theorem exists_spectatorLift (b : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
        (partAtLevel _ _ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) b₀))) :
    ∃ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρ : SSet.Edge a b),
      (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
          (partAtLevel _ _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))) ∧
      (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (selectedSteps.{u} ι hι)).obj
          (partAtLevel _ _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))) ∧
      (spaceOperations k H X).app _ ρ.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).map
          (dropLast (positionMap_spectatorSteps f hf b₀) (Fin.zero_le 1))) ∧
      (spaceAlgebras k H X).app _ ρ.edge =
        (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a) := by
  obtain ⟨a, e, ha, he, heR⟩ := exists_spaceLift hinv hpush hmul hcomp (spectatorPart f hf b₀)
    (isBijectivePart_spectatorPart f hf b₀) b hb
  refine ⟨a, e, ha, ha.trans (congrArg ComposableArrows.mk₀ ?_), ?_, heR⟩
  · exact (congrArg (fun h => (⟨steps.{u + 1} p, steps 1, h, (0 : Fin 1)⟩ :
      FactorisationOperation.{u + 1})) (stepsMap_comp_selectSteps f hf b₀ ι hι hfι))
  · exact he.trans (congrArg ComposableArrows.mk₁
      (Operation.Hom.ext ((spectatorSteps.{u} f hf b₀).map_id (0 : Fin 3)).symm rfl))

end LanglandsTheory.UnitAssociative

end
