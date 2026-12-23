import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.RestrictedTransform
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearValues

/-!
# Linear functors through a right adjoint

Let `hC : C ⟶ E` be a monoidal functor under `A` with a linear right adjoint `R`, and let `J` be a
functor to the linear functors into `E`.  If `J` followed by composition with `R` is an
equivalence, universal arrows to `J` have values that exhibit values of the right adjoint.
Conversely `J` followed by composition with `R` is an equivalence if it is conservative and every
linear functor into `C` has a universal arrow to `J` that has such values locally.

## Main results

* `FurtherTheorems.PerfectTransforms.isRightAdjointValue_of_isUniversalArrow`
* `FurtherTheorems.PerfectTransforms.isEquivalence_of_local_values`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace FurtherTheorems.PerfectTransforms

variable {A C E M B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C} {hC : C ⟶ E} {gE : A ⟶ E} {r : M ⟶ A}
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE gE}
  {hM : Quasicategory (leftModuleOfFunctor qC g)}
  {hN : Quasicategory (leftModuleOfFunctor qE gE)}
  {R : leftModuleOfFunctor qE gE ⟶ leftModuleOfFunctor qC g}
  {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
    (ObjectProperty.homMk R)}
  (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
  (hg : IsMonoidalFunctor p qC g) (hhC : IsMonoidalFunctor qC qE hC) (hgE : g ≫ hC = gE)
  (hφ : φ ≫ arrow qE gE = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
  (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g) (toAlgebra qE gE) a)
  (hφc : SSet.PreservesSmallColimits.{w} ha.1.underlying)
  (hRc : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
  [Quasicategory B] {J : B ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qE gE) : SSet.{u})}

include hp hqC hqE hg hhC hgE hφ ha hφc hRc

/-- **Universal arrows have values of the right adjoint** if composition with it is an
equivalence. -/
theorem isRightAdjointValue_of_isUniversalArrow
    (hJ : IsEquivalence (J ≫ cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc))
    {x : (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g) : SSet.{u}) _⦋0⦌} {b : B _⦋0⦌}
    {θ : Edge ((cocontinuousPostcomposition.{w} (r := r) ha.1 hφc).app _ x) (J.app _ b)}
    (hθ : IsUniversalArrow J θ) (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    IsRightAdjointValue hC hhC.1
      ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)) m.1).app _ x)
      ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qE gE)) m.1).app _
        θ.edge) := by
  subst hgE
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have := (hg.isLeftTensored_module hp hqC).isIsofibration.2.2.1
  have := (hgE.isLeftTensored_module hp hqE).isIsofibration.2.2.1
  let L := cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)
  let N := cocontinuousLinearFunctors.{w} p r (toAlgebra qE (g ≫ hC))
  obtain ⟨η, ε, hε, ⟨s⟩, hu⟩ :=
    exists_transpose (ha.cocontinuousPostcomposition (r := r) hφc hRc) (J := J) θ
  have : Quasicategory (L : SSet.{u}) := quasicategory_cocontinuousLinearFunctors
  refine isRightAdjointValue_of_triangle (h := hhC.1)
    (comp_valueAt (L := L) (L' := N) rfl (IntegralKernel.source_of_arrow hφ) m.1)
    (valueAt_comp (hg.comp_proj hhC) (inf_le_left.trans inf_le_left) m)
    (valueAt_comp hg.1 (inf_le_left.trans inf_le_left) m) s
    ((isInvertibleEdge_of_isUniversalArrow hJ (hu hθ)).map _) ?_
  exact (congrArg (fun z => IsRightAdjointValue hC hhC.1 _ ((valueAt N m.1).app _ z)) hε).mpr
    (isRightAdjointValue_valueAt hp hqC hqE hg hhC hφ ha hφc hRc (J.app _ b) m)

/-- **Equivalences from local values of the right adjoint.** Composition with a linear right adjoint
after `J` is an equivalence if it is conservative and every linear functor into `C` has a universal
arrow to `J` whose values exhibit, locally, values of right adjoints. -/
theorem isEquivalence_of_local_values (hr : IsCoCartesianFibration (r ≫ p))
    (hJ : IsConservative (J ≫ cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc)) {I : Type*}
    {C' E' : I → SSet.{u}} {qC' : ∀ i, C' i ⟶ NDelta.{u} 1} {qE' : ∀ i, E' i ⟶ NDelta.{u} 1}
    [∀ i, InnerFibration (qC' i)] [∀ i, InnerFibration (qE' i)] {hC' : ∀ i, C' i ⟶ E' i}
    {h' : ∀ i, hC' i ≫ qE' i = qC' i} {v : ∀ i, C ⟶ C' i} {k : ∀ i, E ⟶ E' i}
    (hv : ∀ i, v i ≫ qC' i = qC) (hk : ∀ i, k i ≫ qE' i = qE)
    (hvk : ∀ i, hC ≫ k i = v i ≫ hC' i)
    (hval : ∀ i {c e}, IsRightAdjointValue hC hhC.1 c e →
      IsRightAdjointValue (hC' i) (h' i) ((v i).app _ c) ((k i).app _ e))
    (hcons : ∀ {c d : C _⦋0⦌} (e : Edge c d), qC.app _ e.edge = (Edge.id (NDelta.corolla 1)).edge →
      (∀ i, InfinityCat.IsInvertibleEdge (e.map (v i))) → InfinityCat.IsInvertibleEdge e)
    (hθ : ∀ x : (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g) : SSet.{u}) _⦋0⦌,
      ∃ (b : B _⦋0⦌) (θ : Edge ((cocontinuousPostcomposition.{w} (r := r) ha.1 hφc).app _ x)
        (J.app _ b)), IsUniversalArrow J θ ∧
        ∀ i (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌), IsRightAdjointValue (hC' i) (h' i)
          ((v i).app _
            ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)) m.1).app _ x))
          ((k i).app _ ((valueAt (cocontinuousLinearFunctors.{w} p r
            (toAlgebra qE gE)) m.1).app _ θ.edge))) :
    IsEquivalence (J ≫ cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc) := by
  subst hgE
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have := (hg.isLeftTensored_module hp hqC).isIsofibration.2.2.1
  have := (hgE.isLeftTensored_module hp hqE).isIsofibration.2.2.1
  let L := cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)
  let N := cocontinuousLinearFunctors.{w} p r (toAlgebra qE (g ≫ hC))
  have : Quasicategory (L : SSet.{u}) := quasicategory_cocontinuousLinearFunctors
  refine isEquivalence_of_isUniversalArrow hJ fun x => ?_
  obtain ⟨b, θ, hu, hv'⟩ := hθ x
  obtain ⟨η, ε, hε, ⟨s⟩, hη⟩ :=
    exists_transpose (ha.cocontinuousPostcomposition (r := r) hφc hRc) (J := J) θ
  refine ⟨b, η, hη hu, isInvertibleEdge_of_valueAt_cocontinuous hp hqC hg hr η fun m =>
    hcons (η.map (valueAt L m.1)) ?_ fun i => ?_⟩
  · have h := congrArg (fun z : (L : SSet.{u}) ⟶ _ => z.app _ η.edge)
      (valueAt_comp hg.1 (L := L) (inf_le_left.trans inf_le_left) m)
    exact h.trans (SSet.const_app_edge _ _)
  · have h₁ := hval i ((congrArg (fun z => IsRightAdjointValue hC hhC.1 _
      ((valueAt N m.1).app _ z)) hε).mpr
        (isRightAdjointValue_valueAt hp hqC hqE hg hhC hφ ha hφc hRc (J.app _ b) m))
    refine isInvertibleEdge_of_triangle (h := h' i) (c := valueAt L m.1 ≫ v i)
      (d := valueAt N m.1 ≫ k i) ?_ ?_ ?_ s (hv' i m) h₁
    · have h := comp_valueAt (K := cocontinuousPostcomposition.{w} (r := r) ha.1 hφc) (L := L)
        (L' := N) rfl (IntegralKernel.source_of_arrow hφ) m.1
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k i) h).trans
        (by simp only [Category.assoc, hvk]))
    · exact (Category.assoc _ _ _).trans ((congrArg (valueAt N m.1 ≫ ·) (hk i)).trans
        (valueAt_comp (hg.comp_proj hhC) (inf_le_left.trans inf_le_left) m))
    · exact (Category.assoc _ _ _).trans ((congrArg (valueAt L m.1 ≫ ·) (hv i)).trans
        (valueAt_comp hg.1 (inf_le_left.trans inf_le_left) m))

end FurtherTheorems.PerfectTransforms
