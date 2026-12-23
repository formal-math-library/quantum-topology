import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ThreeTranslations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TwoStepHom
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepRuns

/-!
# Chains of three trivial translations with one restriction to two steps

Translations by zero restrict along every regrouping to translations by zero.  So a chain with
roots on three of them over a local algebra in which units are squares restricts, along the
regroupings of both bracketings, to one chain of two steps with roots over one at the output, and
each step of both chains is a translation by zero.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_trivialTriple`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationsAt translationsHom partCocharacters)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

/-- Sums of zero cocharacters are zero. -/
theorem partCocharacters_zero {Λ : Type u} [AddCommGroup Λ]
    {ρ ρ' : FactorisationOperation.{u + 1}} (f : ρ ⟶ ρ') :
    partCocharacters f (fun _ => (0 : Λ →+ ℤ)) = fun _ => 0 := by
  funext b
  simp [partCocharacters, Translations.stepsSum]

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ρ₀ : FactorisationOperation.{u + 1}} {h₀ : (colour ρ₀).isHecke = true}
  (v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode h₀).disc fun _ => x) : Type u)ˣ)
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
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)

include hinv hpush hmul hcomp hassoc in
/-- **Three translations by zero with one restriction to both regroupings**, over the output, over
a local algebra in which units are squares. -/
theorem exists_trivialTriple [IsLocalRing (R : Type u)]
    (hsqr : ∀ c : R, IsUnit c → IsSquare c) :
    ∃ (Y Z W : RootedChainPoint.{u, u + 1} k H X) (m₁ m₂ : Y ⟶ Z) (n : Z ⟶ W),
      Y.chain = translationsAt P (isHecke_stepsOperation 2) v (fun _ => 0) ∧
      Z.chain = translationsAt P (isHecke_stepsOperation 1) v (fun _ => 0) ∧
      IsMapOver (RootedChainPoint.toBase k H X) (regroup joinFirst surjective_joinFirst) m₁ ∧
      IsMapOver (RootedChainPoint.toBase k H X) (regroup joinLast surjective_joinLast) m₂ ∧
      IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation 1)) n ∧
      m₁ ≫ n = m₂ ≫ n := by
  have hmul' := fun (Q : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet Q.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) =>
      (hmul Q h).imp fun c hc => hc.2
  let C₂ := translationsAt P (isHecke_stepsOperation 1) v fun _ => (0 : Λ →+ ℤ)
  have : IsLocalRing
      (translationsAt P (isHecke_stepsOperation 2) v fun _ => (0 : Λ →+ ℤ)).algebra := ‹IsLocalRing R›
  have : IsLocalRing C₂.algebra := ‹IsLocalRing R›
  obtain ⟨Y, hY⟩ := exists_rootedPoint_of_steps hinv hmul hassoc
    (translationsAt P (isHecke_stepsOperation 2) v fun _ => (0 : Λ →+ ℤ)) rfl
  let e := translationsHom P (isHecke_stepsOperation 1) (isHecke_outputPart 1) v
    (Hecke.toOutputPart (stepsOperation.{u} 1)) (partCocharacters_zero (Λ := Λ) _)
  let g (j : Fin 3 →o Fin 2) (hj : Function.Surjective j) :=
    translationsHom P (isHecke_stepsOperation 2) (isHecke_stepsOperation 1) v (regroup.{u} j hj)
      (partCocharacters_zero (Λ := Λ) _)
  have hcongr : ∀ f, f = Hecke.toOutputPart (stepsOperation.{u} 2) →
      translationsHom P (isHecke_stepsOperation 2) (isHecke_outputPart 2) v f
          (partCocharacters_zero (Λ := Λ) _) =
        translationsHom P (isHecke_stepsOperation 2) (isHecke_outputPart 2) v
          (Hecke.toOutputPart (stepsOperation.{u} 2)) (partCocharacters_zero (Λ := Λ) _) := by
    rintro f rfl
    rfl
  have hc : ∀ (j : Fin 3 →o Fin 2) (hj : Function.Surjective j),
      ChainPoint.Hom.comp (g j hj) e = translationsHom P (isHecke_stepsOperation 2)
      (isHecke_outputPart 2) v (Hecke.toOutputPart (stepsOperation.{u} 2))
        (partCocharacters_zero (Λ := Λ) _) := fun j hj =>
    (Translations.translationsHom_comp P _ _ v _ (regroup j hj) _ (partCocharacters_zero _)
      (partCocharacters_zero _) (partCocharacters_zero _)
      (lift_inputs_regroup_toOutputPart j hj)).trans (hcongr _ (regroup_toOutputPart j hj))
  obtain ⟨Z, m₁, hZ, hm₁, hg₁⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_stepsOperation 1) (regroup joinFirst surjective_joinFirst)
    (partCocharacters_zero (Λ := Λ) _) hY
  obtain ⟨Z', m₂, hZ', hm₂, hg₂⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_stepsOperation 1) (regroup joinLast surjective_joinLast)
    (partCocharacters_zero (Λ := Λ) _) hY
  obtain ⟨W, n, hW, hn, hd⟩ := exists_translationsRestriction hinv hpush hmul' hcomp
    (isHecke_outputPart 1) (Hecke.toOutputPart (stepsOperation 1))
    (partCocharacters_zero (Λ := Λ) _) hZ
  have hl : (RootedChainPoint.Hom.chain (m₁ ≫ n) : Y.chain ⟶ W.chain) ≫ eqToHom hW =
      eqToHom hY ≫ translationsHom P (isHecke_stepsOperation 2) (isHecke_outputPart 2) v
          (Hecke.toOutputPart (stepsOperation 2)) (partCocharacters_zero (Λ := Λ) _) := by
    change ((RootedChainPoint.Hom.chain m₁ : Y.chain ⟶ Z.chain) ≫
      (RootedChainPoint.Hom.chain n : Z.chain ⟶ W.chain)) ≫ eqToHom hW = _
    rw [Category.assoc, hd, ← Category.assoc, hg₁, Category.assoc]
    exact congrArg (eqToHom hY ≫ ·) (hc _ _)
  obtain ⟨n', hn', hn'', hd'⟩ := exists_rootedSquare hpush hY hZ' hW hg₂ hl e _
    (Translations.translationsHom_map ..) (hc _ _)
  obtain ⟨W₀, rootW, hiW, sqW, hbW, mulW, w₁, w₂, w₃, w₄⟩ := W
  dsimp only at hW
  subst hW
  have hhom : ∀ {A : RootedChainPoint.{u, u + 1} k H X} {D E : ChainPoint.{u, u + 1} X (hopfGroup k H)}
      (h : A.chain = D) (a : A.chain ⟶ E) (b : D ⟶ E), a ≫ eqToHom rfl = eqToHom h ≫ b →
        a = eqToHom h ≫ b := fun h a b hab => (Category.comp_id a).symm.trans hab
  have he : (ChainPoint.Hom.operation e) = Hecke.toOutputPart (stepsOperation.{u} 1) :=
    Translations.translationsHom_operation ..
  obtain ⟨χ, hχ, hχn⟩ := exists_twoStepHom hmul hpush hZ hZ' hsqr isSplit_twoSteps eq_twoSteps
    eq_of_isSplit_twoSteps e Function.bijective_id
    (E := outputRun) (he.symm ▸ isComap_bothSteps) eq_outputRun n n'
    (hhom hZ _ _ hd) (hhom hZ' _ _ hd')
  refine ⟨Y, Z, _, m₁, m₂ ≫ χ, n, hY, hZ, hm₁,
    IsMapOver.congr (Category.comp_id _) (hm₂.comp hχ), hn, ?_⟩
  rw [Category.assoc, hχn]
  exact hn''.symm

end LanglandsTheory.UnitAssociative

end
