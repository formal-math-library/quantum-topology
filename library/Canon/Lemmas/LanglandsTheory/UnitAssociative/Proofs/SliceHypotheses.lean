import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.SliceDimension
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.StepOfRoots
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.GerbeLifts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepGerbe

/-!
# Roots and positions for the strata of two steps

Families of chains of two steps over a point of their whole with roots have, after an injective
change of the domain, roots over that of the whole, and the positions of the steps of a chain with
roots over the field are those of its steps as chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.hasStepPosition_twoSteps`
* `LanglandsTheory.UnitAssociative.exists_dominant_sliceLift`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry LanglandsSpectral HopfAlgebra
open LanglandsTheory.Translations (stepsOperation stepSlice isHecke_stepsOperation)
open LanglandsTheory.Hecke
open LanglandsTheory.LoopFamilies (HasStepPosition nodeAt firstStepNode)
open SatakeTheory.PointFibre (constantPoint)
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}

/-- The cuts of two steps, by the inputs before them. -/
theorem inputs_cuts_twoSteps :
    (ChainPoint.startNode (isHecke_stepsOperation.{u} 1)).inputs = {a : Fin 2 | a < 0} ∧
      (firstStepNode.{u}).inputs = {a : Fin 2 | a ≤ 0} ∧
      (firstStepNode.{u}).inputs = {a : Fin 2 | a < 1} ∧
      (ChainPoint.endNode (isHecke_stepsOperation.{u} 1)).inputs = {a : Fin 2 | a ≤ 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Set.eq_empty_of_forall_notMem fun (a : Fin 2) (h : a < 0) => Fin.not_lt_zero a h).symm
  · exact Set.ext fun (a : Fin 2) => show a = 0 ↔ a ≤ 0 from (Fin.le_zero_iff).symm
  · refine Set.ext fun (a : Fin 2) => show a = 0 ↔ a < 1 from ?_
    revert a
    decide
  · refine (Translations.heckeInputs_stepsOperation 1).trans (Set.ext fun (a : Fin 2) => ?_)
    exact iff_of_true trivial (Fin.le_last a)

/-- **The steps of a chain with the chain of steps with roots over it have their positions.** -/
theorem hasStepPosition_twoSteps {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (y : ChainFibre k H X (stepsOperation 1)) (Y : RootedFibre k H X (stepsOperation 1))
    (j : y ⟶ forgetObj Y) (hy : ∀ i, y.1.points i = constantPoint x (y.1.algebra : Type u))
    (e : y.1.algebra ≅ CommAlgCat.of k k) (e' : Y.1.chain.algebra ≅ CommAlgCat.of k k)
    (l : Fin 2 → (Λ →+ ℤ)) (hl : ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i Y.1 G.obj.point ∧ G.obj.HasPosition T (l i)) :
    HasStepPosition ht T hy e
        (nodeAt y.2.symm (ChainPoint.startNode (isHecke_stepsOperation 1)))
        (nodeAt y.2.symm firstStepNode) (l 0) ∧
      HasStepPosition ht T hy e (nodeAt y.2.symm firstStepNode)
        (nodeAt y.2.symm (ChainPoint.endNode (isHecke_stepsOperation 1))) (l 1) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inputs_cuts_twoSteps.{u}
  have hY := LoopFamilies.points_image j.1 hy
  have hh : (colour y.1.operation).isHecke = true :=
    LoopFamilies.isHecke_of_eq y.2 (isHecke_stepsOperation 1)
  have hh' : (colour Y.1.chain.operation).isHecke = true :=
    LoopFamilies.isHecke_of_eq Y.2 (isHecke_stepsOperation 1)
  have hT := LoopFamilies.lift_topNode (y.2.trans Y.2.symm)
    (fiber_map_fst (chainBase k H X) j) hh hh'
  have hn := fun c => (LoopFamilies.lift_fibreHom j c).ge
  obtain ⟨G, hG, hGl⟩ := hl 0
  obtain ⟨G', hG', hGl'⟩ := hl 1
  exact ⟨LoopFamilies.hasStepPosition_of_image j.1 hT.ge (hn _) (hn _)
      (LoopFamilies.hasStepPosition_of_isStep hG hY e' Y.2.symm h₀ h₁ hGl),
    LoopFamilies.hasStepPosition_of_image j.1 hT.ge (hn _) (hn _)
      (LoopFamilies.hasStepPosition_of_isStep hG' hY e' Y.2.symm h₂ h₃ hGl')⟩

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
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

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hinv hpush hmul hcomp in
/-- **Families in the slice of two steps have roots after an injective change of the domain.** -/
theorem exists_dominant_sliceLift (v : RootedFibre k H X (outputPart (stepsOperation 1)))
    (a : (stepSlice 1 (forgetObj v)).obj) [IsDomain ((stepSlice 1 (forgetObj v)).p.obj a)]
    [Algebra.FiniteType k ((stepSlice 1 (forgetObj v)).p.obj a)] :
    ∃ (z : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation 1))) v).obj)
      (m : a ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation 1)) v).obj z),
      IsDomain z.1.1.chain.algebra ∧ Algebra.FiniteType k z.1.1.chain.algebra ∧
        Function.Injective ((stepSlice 1 (forgetObj v)).p.map m).hom := by
  refine exists_dominant_lift (sliceRoots hinv hpush hR hR' chainBase_exists_lift
    chainBase_existsUnique_factor (toOutputPart (stepsOperation 1)) v) (stepRun 0)
    (fun Q _ _ => ?_) a
  obtain ⟨w, φ, h, hφ⟩ := exists_hom_stepGerbe hinv @hpush hR @hR' chainBase_exists_lift
    chainBase_existsUnique_factor hmul @hcomp v (y := Q.point)
    ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩
  exact ⟨w, φ, hφ ▸ (eqToIso h).isIso_hom⟩

end LanglandsTheory.UnitAssociative

end
