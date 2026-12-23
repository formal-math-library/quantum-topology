import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.TranslationWhole
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceHypotheses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceStrata

/-!
# Strata of the chains of two steps over a translation point

Over the translation point of a cocharacter `ν` with a root, the families of chains of two steps
have the strata of the injectivity in degree `-⟨2ρ, ν⟩`, for a crystal whose values at points with
steps of shapes `l` vanish above `-⟨2ρ, l₀ + l₁⟩`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main results

* `LanglandsTheory.UnitAssociative.exists_strata_of_translation`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry LanglandsSpectral HopfAlgebra
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams translationPoint
  isHecke_outputPart)
open LanglandsTheory.Hecke
open DerivedGeometry.Prestack (dgPoints valueTuple)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped TensorProduct Simplicial

noncomputable section

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) (T : BorelTorus k H Λ)
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
variable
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
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {v : (functionsFunctor.obj ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) :
    Type u)ˣ}
  {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
  (hgen : ∀ i,
    pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
    Ideal.span {ϖ})
  (hv : v.val = (toPuncturedAt ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
    ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
  {ν : Λ →+ ℤ} (hν : T.IsDominant ν) (w : RootedFibre k H X (outputPart (stepsOperation 1)))
  (hw : forgetObj w = translationPoint T v ν)

include hH hinv hpush hmul hcomp hgen hv hν hw in
/-- **The strata over a translation point.** -/
theorem exists_strata_of_translation
    {M : Prestack.qcohHo.obj (op (stepSlice 1 (forgetObj w)).deRham)}
    (Q : (stepSlice 1 (forgetObj w)).obj → Prop)
    (hvals : ∀ l : Fin 2 → (Λ →+ ℤ), (∀ i, T.IsDominant (l i)) →
      ∀ z : (stepSlice 1 (forgetObj w)).obj, IsField ((stepSlice 1 (forgetObj w)).p.obj z) →
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation 1))) w).obj)
        (_ : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
          (toOutputPart (stepsOperation 1)) w).obj z')
        (_ : z'.1.1.chain.algebra ≅ CommAlgCat.of k K),
        (∀ i, ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i z'.1.1 G.obj.point ∧
          HasPositionShape G.obj T (l i) ∧
          (Nonempty (z'.1.1.chain.algebra ≅ CommAlgCat.of k k) → G.obj.HasPosition T (l i))) →
        Q z →
        ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (y : (dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R' →
            IsFieldAlgebra R' → ClassicalPrestack.classicalPointAt y = z →
              ∀ n, -((l 0 + l 1) T.twoRho) < n → ∀ i, ((valueTuple
                (stepSlice 1 (forgetObj w)).deRham M.as.as y).obj
                  i).toDGModule.HomologyVanishes n) :
    ∀ a : (stepSlice 1 (forgetObj w)).obj, IsDomain ((stepSlice 1 (forgetObj w)).p.obj a) →
      Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj a) →
      ∃ (g₀ : (stepSlice 1 (forgetObj w)).p.obj a) (r : ℕ), g₀ ≠ 0 ∧
        (∀ (z : (stepSlice 1 (forgetObj w)).obj) (φ : a ⟶ z),
          IsField ((stepSlice 1 (forgetObj w)).p.obj z) →
          ((stepSlice 1 (forgetObj w)).p.map φ).hom g₀ ≠ 0 → Q z →
          ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (y : (dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌),
            (dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R' →
              IsFieldAlgebra R' → ClassicalPrestack.classicalPointAt y = z →
                ∀ n, -(ν T.twoRho) - 2 * (r : ℤ) < n → ∀ i, ((valueTuple
                  (stepSlice 1 (forgetObj w)).deRham M.as.as y).obj
                    i).toDGModule.HomologyVanishes n) ∧
        ∀ b : (stepSlice 1 (forgetObj w)).obj,
          Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj b) →
          _root_.IsReduced ((stepSlice 1 (forgetObj w)).p.obj b) →
          (∀ s : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ∃ (z : (stepSlice 1 (forgetObj w)).obj) (φ : a ⟶ z) (ψ : b ⟶ z)
              (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k),
              (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e = s ∧
                ((stepSlice 1 (forgetObj w)).p.map φ).hom g₀ ≠ 0) →
          (∀ s s' : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s =
              ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s') →
          (∀ (z z' : (stepSlice 1 (forgetObj w)).obj) (ψ : b ⟶ z) (ψ' : b ⟶ z')
            (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k)
            (e' : (stepSlice 1 (forgetObj w)).p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
            (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e =
              (stepSlice 1 (forgetObj w)).p.map ψ' ≫ eqToHom e') →
          ringKrullDim ((stepSlice 1 (forgetObj w)).p.obj b) ≤ r := by
  refine exists_strata_of_stepSlice hH T hR hR' hinv hpush
    (fun A _ _ _ h => let ⟨m, _, hm⟩ := hmul A h; ⟨m, hm⟩) hcomp w hν
    (fun ht V g hV e => LoopFamilies.hasStepPosition_translationPoint (ht := ht) hgen hv
      (eqToHom hw.symm ≫ g) hV e)
    (fun ht y Y j hy e e' l h => hasStepPosition_twoSteps ht y Y j hy e e' l h)
    (fun a _ _ => exists_dominant_sliceLift hR hR' hinv hpush hmul hcomp w a) Q hvals

end LanglandsTheory.UnitAssociative

end
