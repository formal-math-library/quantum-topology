import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.RootedBackLift
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SpectatorLift
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions

/-!
# The steps of some steps of many

A chain of steps restricts to the part at an output of a convolution, that lifts along the
forgotten steps, and the lift restricts to the chain of the steps over the output alone.  The
steps of this chain are those of the first at the selected positions.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.isStep_of_selection`: the steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.Hecke (IsMapOver IsBijectivePart)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

section Operations

variable {p q m : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) (hf : Function.Surjective f)
  (b₀ : Fin (q + 1)) (ι : Fin (m + 1) →o Fin (p + 1)) (hι : StrictMono ι)
  (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a) (b : Fin (m + 1))

/-- The part at an output of a convolution of steps. -/
abbrev joinedPart : FactorisationOperation.{u + 1} :=
  ⟨steps.{u + 1} (p + 1), steps (q + 1), stepsMap f hf, b₀⟩

/-- The whole goes to it. -/
abbrev toJoinedPart : stepsOperation.{u} p ⟶ joinedPart f hf b₀ :=
  ⟨𝟙 _, stepsMap (all (q + 1)) (surjective_all q),
    (Category.id_comp _).trans (stepsMap_comp f hf (all (q + 1)) (surjective_all q)), rfl⟩

/-- The convolution with the other outputs forgotten. -/
abbrev keptOperation : FactorisationOperation.{u + 1} :=
  ⟨steps.{u + 1} (p + 1), steps 1, stepsMap f hf ≫ selectSteps (fun _ : Fin 1 => b₀)
    (Function.injective_of_subsingleton _), (0 : Fin 1)⟩

/-- It goes to the steps over the output. -/
abbrev toSelected : keptOperation.{u} f hf b₀ ⟶ stepsOperation m :=
  ⟨selectSteps ι hι.injective, 𝟙 _, ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
    (stepsMap_comp_selectSteps f hf b₀ ι hι hfι).symm, rfl⟩

/-- The selection of the steps, at one of them. -/
abbrev selectedPart : FactorisationOperation.{u + 1} :=
  ⟨steps.{u + 1} (p + 1), steps (m + 1), selectSteps ι hι.injective, b⟩

/-- The position of a selected step. -/
theorem positionMap_select :
    (selectSteps.{u + 1} ι hι.injective).index (ι b) = some b :=
  (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).2 rfl

/-- The selection, then the inert map to a step, is the inert map to the selected step. -/
theorem selectSteps_comp_stepInert :
    selectSteps.{u + 1} ι hι.injective ≫ stepInert (p := m) b =
      stepInert.{u} (p := p) (ι b) := by
  refine FactorisationOperad.Hom.ext_of (funext fun (a : Fin (p + 1)) => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun c j a a' => ?_
  · refine Option.ext fun (z : Fin 1) => ?_
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (stepInert_index_eq_some.{u} (ι b)).symm
    · obtain ⟨x, hx, hxz⟩ := FactorisationOperad.exists_of_comp_eq_some h
      rw [← (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hx,
        (stepInert_index_eq_some.{u} b).1 hxz]
    · obtain rfl := h
      exact (congrArg (Option.bind · _) (positionMap_select.{u} ι hι b)).trans
        ((stepInert_index_eq_some.{u} b).2 rfl)
  · constructor
    · rintro ⟨-, -, ⟨_, -, _, -, -, -, h⟩ | ⟨_, _, -, -, -, -, h⟩⟩
      exact h.elim
    · exact fun h => h.elim

/-- The part at the output goes to the part at a selected step. -/
abbrev joinedToStep : joinedPart.{u} f hf b₀ ⟶ stepPart (ι b) :=
  ⟨𝟙 _, stepsMap f hf, (Category.id_comp _).trans (Category.id_comp _),
    congrArg some ((hfι _).2 ⟨b, rfl⟩)⟩

/-- The kept operation goes to the selection at a step. -/
abbrev keptToSelection : keptOperation.{u} f hf b₀ ⟶ selectedPart ι hι b :=
  ⟨𝟙 _, stepsMap (all (m + 1)) (surjective_all m),
    (Category.id_comp _).trans (stepsMap_comp_selectSteps f hf b₀ ι hι hfι).symm,
    congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The selection at a step goes to the part at the selected step. -/
abbrev selectionToLarge : selectedPart.{u} ι hι b ⟶ stepPart (ι b) :=
  ⟨𝟙 _, selectSteps ι hι.injective, (Category.id_comp _).trans (Category.id_comp _),
    positionMap_select.{u} ι hι b⟩

/-- The selection at a step goes to the part at the step. -/
abbrev selectionToSmall : selectedPart.{u} ι hι b ⟶ stepPart b :=
  ⟨selectSteps ι hι.injective, 𝟙 _, by simp,
    congrFun (positionMap_id (π := FactorisationOperad.toFinPtd) _) _⟩

/-- The inert operation to the selected step goes to the selection at the step. -/
abbrev spanToSelection : stepSpan.{u} (ι b) ⟶ selectedPart ι hι b :=
  ⟨𝟙 _, stepInert b, (Category.id_comp _).trans (selectSteps_comp_stepInert ι hι b),
    (stepInert_index_eq_some.{u} b).2 rfl⟩

/-- The inert operation to the selected step goes to that to the step. -/
abbrev spanSelect : stepSpan.{u} (ι b) ⟶ stepSpan b :=
  ⟨selectSteps ι hι.injective, 𝟙 _,
    ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
      (selectSteps_comp_stepInert ι hι b),
    congrFun (positionMap_id (π := FactorisationOperad.toFinPtd) _) _⟩

/-- The inert operation over a selected step has the labels, nodes and runs of the selection. -/
theorem isBijectivePart_spanToSelection : IsBijectivePart (spanToSelection.{u} ι hι b) := by
  refine Hecke.isBijectivePart_of_inputs
    (fun ha hb _ _ => (mem_heckeInputs_stepSpan (ι b) ha).trans
      (mem_heckeInputs_stepSpan (ι b) hb).symm)
    (fun _ _ _ => trivial) Function.bijective_id id
    (Set.Subset.antisymm inputsBelow_subset fun (a : Fin (p + 1)) ha =>
      ⟨rfl, a, trivial, rfl, ?_⟩)
  exact (congrArg _ (mem_heckeInputs_stepSpan (ι b) ha)).trans (positionMap_select.{u} ι hι b)

/-- The two ways from the kept operation to the part at a selected step agree. -/
theorem spectatorPart_comp_joinedToStep :
    spectatorPart.{u} f hf b₀ ≫ joinedToStep f hf b₀ ι hfι b =
      keptToSelection f hf b₀ ι hι hfι b ≫ selectionToLarge ι hι b :=
  Operation.Hom.ext rfl (stepsMap_comp_selectSteps f hf b₀ ι hι hfι)

end Operations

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

include hR in
/-- A chain with roots has an image over its algebra along a map of operations. -/
theorem exists_mapOver {A : RootedChainPoint.{u, u + 1} k H X}
    {ρ σ : FactorisationOperation.{u + 1}} (hA : A.chain.operation = ρ) (o : ρ ⟶ σ) :
    ∃ (B : RootedChainPoint.{u, u + 1} k H X) (g : A ⟶ B),
      IsMapOver (RootedChainPoint.toBase k H X) o g := by
  obtain ⟨B, g, hg⟩ := hR A (d := (σ, A.chain.algebra))
    (Prod.mkHom (eqToHom hA ≫ o) (𝟙 A.chain.algebra))
  have hB := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hg
  exact ⟨B, g, hA, congrArg Prod.fst hB, (congrArg Prod.snd hB).symm,
    (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hg).trans
      ((Category.id_comp _).trans (conj_over (eqToHom hA) o hB.symm))⟩

include hinv hpush hmul hcomp in
/-- A chain with roots over the target of a bijective part has a lift over the source through
which all others map. -/
theorem exists_universalLift {B : RootedChainPoint.{u, u + 1} k H X}
    {ρ σ : FactorisationOperation.{u + 1}} (hB : B.chain.operation = σ) (o : ρ ⟶ σ)
    (ho : IsBijectivePart o) :
    ∃ (A : RootedChainPoint.{u, u + 1} k H X) (m : A ⟶ B),
      IsMapOver (RootedChainPoint.toBase k H X) o m ∧
        ∀ (A' : RootedChainPoint.{u, u + 1} k H X) (l : A' ⟶ B),
          IsMapOver (RootedChainPoint.toBase k H X) o l →
            ∃ χ : A' ⟶ A, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = l := by
  subst hB
  obtain ⟨A, m, hm, hu⟩ := Hecke.exists_rootedBackLift hinv hpush hmul hcomp B o ho
  exact ⟨A, m, hm, fun A' l hl => (hu A' l hl).exists⟩

variable {p q m : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) (hf : Function.Surjective f)
  (b₀ : Fin (q + 1)) (ι : Fin (m + 1) →o Fin (p + 1)) (hι : StrictMono ι)
  (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)

include hR hR' hinv hpush hmul hcomp in
/-- **The steps of the chain of the steps over an output** are those of the whole at the selected
positions. -/
theorem isStep_of_selection {Y B A C P : RootedChainPoint.{u, u + 1} k H X} {r : Y ⟶ B}
    {e : A ⟶ B} {g : A ⟶ C}
    (hr : IsMapOver (RootedChainPoint.toBase k H X) (toJoinedPart f hf b₀) r)
    (he : IsMapOver (RootedChainPoint.toBase k H X) (spectatorPart f hf b₀) e)
    (hg : IsMapOver (RootedChainPoint.toBase k H X) (toSelected f hf b₀ ι hι hfι) g)
    (b : Fin (m + 1)) (h : IsStep (ι b) Y P) : IsStep b C P := by
  obtain ⟨Q, S, l, mS, gS, hl, hmS, hgS⟩ := h
  obtain ⟨hA, -, -, -⟩ := id he
  obtain ⟨-, hC, -, -⟩ := id hg
  obtain ⟨-, hQ, -, -⟩ := id hl
  -- the lift at the selection
  obtain ⟨uB, ⟨huB, -⟩, -⟩ := (hr.existsUnique_factor hR' (g := joinedToStep f hf b₀ ι hfι b)
    (hl.congr (Operation.Hom.ext (Category.id_comp _).symm
      (stepsMap_comp f hf (all (q + 1)) (surjective_all q)).symm)) :)
  obtain ⟨M, eM, heM⟩ := exists_mapOver hR hA (keptToSelection f hf b₀ ι hι hfι b)
  obtain ⟨uM, ⟨huM, -⟩, -⟩ := heM.existsUnique_factor hR' (g := selectionToLarge ι hι b)
    ((he.comp huB).congr (spectatorPart_comp_joinedToStep f hf b₀ ι hι hfι b))
  -- the part at the step of the steps over the output
  obtain ⟨Q', l', hl'⟩ := exists_mapOver hR hC (toStepPart b)
  obtain ⟨vM, ⟨hvM, -⟩, -⟩ := heM.existsUnique_factor hR' (g := selectionToSmall ι hι b)
    ((hg.comp hl').congr (Operation.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  -- the inert operations over the steps
  obtain ⟨-, hM, -, -⟩ := id heM
  obtain ⟨S₂, mM, hmM, -⟩ := exists_universalLift hinv hpush hmul hcomp hM
    (spanToSelection ι hι b) (isBijectivePart_spanToSelection ι hι b)
  obtain ⟨S₀, m₀, hm₀, hu⟩ := exists_universalLift hinv hpush hmul hcomp hQ
    (spanToPart (ι b)) (isBijectivePart_spanToPart (ι b))
  obtain ⟨χ, hχ, -⟩ := hu S mS hmS
  obtain ⟨χ', hχ', -⟩ := hu S₂ (mM ≫ uM) ((hmM.comp huM).congr (Operation.Hom.ext
    (Category.comp_id _) (selectSteps_comp_stepInert ι hι b)))
  obtain ⟨χi, hχi, -⟩ := hχ.exists_inverse hR'
  have hgS₂ := ((hχ'.comp hχi).comp hgS).congr (show (𝟙 _ ≫ 𝟙 _) ≫ spanToIdentity (ι b) =
    spanSelect ι hι b ≫ spanToIdentity b from (by
      rw [Category.comp_id, Category.id_comp]
      exact Operation.Hom.ext (selectSteps_comp_stepInert ι hι b).symm (Category.comp_id _).symm))
  obtain ⟨hS₂, -, -, -⟩ := id hmM
  obtain ⟨S', eS, heS⟩ := exists_mapOver hR hS₂ (spanSelect ι hι b)
  obtain ⟨m', ⟨hm', -⟩, -⟩ := heS.existsUnique_factor hR' (g := spanToPart b)
    ((hmM.comp hvM).congr (Operation.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  obtain ⟨g', ⟨hg', -⟩, -⟩ := heS.existsUnique_factor hR' (g := spanToIdentity b) hgS₂
  exact ⟨Q', S', l', m', g', hl', hm', hg'⟩

end LanglandsTheory.UnitAssociative

end
