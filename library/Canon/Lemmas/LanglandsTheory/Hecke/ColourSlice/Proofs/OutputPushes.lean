import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.PointOutputs
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceParams
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.PointsDescend
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Transport
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Transports of chains with roots to the parts at outputs

For a reductive group the transport of chains with roots to the part at the output of an operation
is universally left adjointable: points over the part descend to reduced algebras of finite type,
at outputs without nodes the slices are finite, and at Hecke outputs they are universally left
adjointable over the points of the algebra as soon as their map of parameters is.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_toOutputPart_of_heckeSlices`
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry InfinityCat
open FactorisationOperation (colour)
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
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
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)

include hH hpush hmul hcomp in
/-- **Transports to the parts at outputs are universally left adjointable** when, at Hecke
outputs and over reduced algebras of finite type, the slices of that of chains are so over the
points of the algebra and their reduced points descend. -/
theorem isUniversallyLeftAdjointable_toOutputPart_of_heckeSlices
    (hHecke : ∀ ρ : FactorisationOperation.{u + 1}, (colour ρ).isHecke = true →
      ∀ v : ChainFibre k H X (outputPart ρ), Algebra.FiniteType k v.1.algebra →
        IsReduced v.1.algebra →
          Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
              (sliceParams (chainBase k H X) hC hC' (toOutputPart ρ) v)) ∧
            ∀ x : (sliceTotal
                (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj,
              IsReduced x.1.1.algebra →
              ∃ y : (sliceTotal
                  (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj,
                Nonempty (y ⟶ x) ∧ Algebra.FiniteType k y.1.1.algebra ∧
                  IsReduced y.1.1.algebra)
    (ρ : FactorisationOperation.{u + 1}) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (RootedChainPoint.toBase k H X) hR hR' (toOutputPart ρ))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  refine isUniversallyLeftAdjointable_rootedTransport (invertible_runDet_chainPoint hH) hpush hmul
    hcomp hR hR' hC hC' _ (fun x hx => exists_rootedFibre_descend hμ
      (invertible_runDet_chainPoint hH) hpush
      (fun A _ _ _ h => (hmul A h).imp fun _ hm => hm.2) hcomp x hx)
    (fun v hv hv' => ?_) fun v hv hv' x hx => ?_
  · by_cases hρ : (colour ρ).isHecke = true
    · exact isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_sliceParams
        (chainBase k H X) hC hC' (toOutputPart ρ) (forgetObj v)
        (hHecke ρ hρ (forgetObj v) hv hv').1
    · exact isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_not_isHecke hC hC' hρ (forgetObj v)
        hv hv'
  · by_cases hρ : (colour ρ).isHecke = true
    · exact (hHecke ρ hρ (forgetObj v) hv hv').2 x hx
    · exact exists_descended_slice_of_not_isHecke hC hC' hρ (forgetObj v) hv hv' x

end LanglandsTheory.Hecke
