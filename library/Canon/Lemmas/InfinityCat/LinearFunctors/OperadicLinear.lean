import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.EquivalenceInvariance
import Canon.Lemmas.InfinityCat.LinearFunctors.Comparison
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredMap
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Linear functors are the linear functors over `LM^⊗`

Let `M^⊗` and `N^⊗` be left tensored infinity-categories, as families over the operad `LM^⊗` of left
modules.  A functor `M^⊛ ⟶ N^⊛` of the tensored infinity-categories over `N(Δᵒᵖ)` is linear exactly
when it is equivalent to the functor `F^⊛` of a linear functor `F : M^⊗ ⟶ N^⊗` over `LM^⊗`.

## Main results

* `InfinityCat.isLinearFunctor_iff_exists_isOperadicLinearFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (uncurry)

noncomputable section

namespace InfinityCat

open LinearFunctors

namespace LinearFunctors

variable {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}
  {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} {F : M ⟶ N}

/-- The members of a family that applies maps to inert edges apply its members to them. -/
theorem value_comp_inertArrow {K : SSet.{u}}
    {R : K ⟶ (ihom (lmNaturalInert q : SSet.{u})).obj (lmNaturalInert q' : SSet.{u})}
    {i : K ⟶ (ihom M).obj N} (h : uncurry (uncurry R ≫ inertArrow q') =
      (α_ _ _ _).inv ≫ uncurry (inertArrow q) ▷ _ ≫ uncurry i) (v : K _⦋0⦌) :
    (homVertexEquiv _ _).symm (R.app _ v) ≫ inertArrow q' =
      inertArrow q ≫ (ihom (Δ[1] : SSet.{u})).map ((homVertexEquiv M N).symm (i.app _ v)) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    Category.assoc, MonoidalClosed.uncurry_natural_left, h, MonoidalClosed.uncurry_natural_right]
  simp only [← Category.assoc]
  refine congrArg (· ≫ uncurry i) ?_
  ext n x <;> rfl

/-- A map over `C^⊛` is a map over `N(Δᵒᵖ)`. -/
theorem comp_operadicTensoredBase {hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q}
    {H : (lmNaturalInert q : SSet.{u}) ⟶ lmNaturalInert q'}
    (h : H ≫ operadicTensored q' = operadicTensored q ≫ operadicMonoidalMap φ hφ) :
    H ≫ operadicTensoredBase q' = operadicTensoredBase q := by
  rw [← operadicTensored_snd, ← Category.assoc, h, Category.assoc, operadicMonoidalMap,
    pullback.lift_snd, Category.comp_id, operadicTensored_snd]

/-- A linear functor over `LM^⊗`, as a vertex. -/
theorem vertex_mem_operadicLinearFunctors (hF : IsOperadicLinearFunctor q q' φ F) :
    homVertexEquiv M N F ∈ (operadicLinearFunctors q q' φ).obj (op ⦋0⦌) := by
  refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fibre_iff _ _ _).2 ?_⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  · refine (homVertexEquiv _ _).symm.injective ?_
    rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hF.1]
  · refine (homVertexEquiv _ _).symm.injective ?_
    rw [HigherCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      hF.2.2]
  · rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]

/-- A functor that applies linear functors `F` to inert edges takes the values `F^⊛`. -/
theorem value_eq_tensored {hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q}
    {R : (operadicLinearFunctors q q' φ : SSet.{u}) ⟶ linearFunctors (operadicMonoidal q')
      (operadicTensored q ≫ operadicMonoidalMap φ hφ) (operadicTensored q')}
    (hR : uncurry (uncurry (R ≫ Subcomplex.ι _) ≫ inertArrow q') =
      (α_ _ _ _).inv ≫ uncurry (inertArrow q) ▷ _ ≫ uncurry (Subcomplex.ι _))
    (hF : IsOperadicLinearFunctor q q' φ F) : (homVertexEquiv _ _).symm
      (R.app _ ⟨homVertexEquiv M N F, vertex_mem_operadicLinearFunctors hF⟩).1 = hF.tensored :=
  inertArrow_hom_ext (((value_comp_inertArrow hR _).trans (congrArg (fun F =>
    inertArrow q ≫ (ihom _).map F) (Equiv.symm_apply_apply _ _))).trans
      hF.tensored_inertArrow.symm)
    ((comp_operadicTensoredBase
      ((vertex_mem_linearFunctors_iff _).1 (R.app _ _).2).1).trans hF.tensored_base.symm)

end LinearFunctors

/-- **Linear functors are the linear functors over `LM^⊗`**: a functor `M^⊛ ⟶ N^⊛` of tensored
infinity-categories over `N(Δᵒᵖ)` is linear exactly when it is equivalent over `D^⊛` to the functor
`F^⊛` of a linear functor `F : M^⊗ ⟶ N^⊗` over `LM^⊗`.  In the source `φ` identifies the monoidal
infinity-categories that act, so that it carries coCartesian edges to coCartesian edges. -/
theorem isLinearFunctor_iff_exists_isOperadicLinearFunctor {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}}
    {q' : N ⟶ lmNerve.{u}} (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e))
    (H : (lmNaturalInert q : SSet.{u}) ⟶ lmNaturalInert q') :
    IsLinearFunctor (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
        (operadicTensored q') H ↔
      ∃ (F : M ⟶ N) (hF : IsOperadicLinearFunctor q q' φ F),
        AreNaturallyEquivalentOver (operadicTensored q') hF.tensored H := by
  have hqc' : IsCoCartesianFibration q' := (ComplementaryLemmas.isCocartesianFibration_iff q').1 hq'.1
  have := (isIsofibration_operadicTensored hqc').2.2.1
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_linearFunctors hq hq' hφ hφ'
  have hp := isCoCartesianFibration_operadicTensored hqc'
  have := hp.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (operadicTensored q' ≫ operadicMonoidal q')
  constructor
  · intro h
    obtain ⟨v, j, hj⟩ := FoundationalLemmas.exists_isInvertibleEdge_to_app hRe
      ⟨homVertexEquiv _ _ H, (vertex_mem_linearFunctors_iff _).2
        ((Equiv.symm_apply_apply _ _).symm ▸ h)⟩
    obtain ⟨F, hF, rfl⟩ : ∃ (F : M ⟶ N) (hF : IsOperadicLinearFunctor q q' φ F),
        v = ⟨homVertexEquiv M N F, vertex_mem_operadicLinearFunctors hF⟩ :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 v.2.2,
        Subtype.ext (Equiv.apply_symm_apply _ _).symm⟩
    refine ⟨F, hF, LanglandsSpectral.areNaturallyEquivalentOver_symm ?_⟩
    have := FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge
      (q := operadicTensored q') (Subcomplex.ι _)
      (homVertexEquiv _ _ (operadicTensored q ≫ operadicMonoidalMap φ hφ)) ?_ hj
    · rw [← value_eq_tensored hR hF]
      exact (congrArg (AreNaturallyEquivalentOver _ · _) (Equiv.symm_apply_apply _ _)).mp this
    · rw [← Subcomplex.homOfLE_ι (show linearFunctors _ _ _ ≤ fibre ((ihom _).map _) _ from
        inf_le_left), Category.assoc, fibre_ι_comp, comp_const]
  · rintro ⟨F, hF, h⟩
    have hL := (vertex_mem_linearFunctors_iff _).1
      (R.app _ ⟨homVertexEquiv M N F, vertex_mem_operadicLinearFunctors hF⟩).2
    rw [value_eq_tensored hR hF] at hL
    obtain ⟨T, h₀, h₁, hT, hi⟩ := h.exists_invertibleTransformation
    have h' : AreNaturallyEquivalentOver (operadicTensored q' ≫ operadicMonoidal q') hF.tensored
        H := areNaturallyEquivalentOver_of_transformation T h₀ h₁ (by rw [reassoc_of% hT]) hi
    refine ⟨?_, fun e he => (h'.isCoCartesianEdge_app_iff hp e).1 (hL.2 e he)⟩
    rw [← h₁, Category.assoc, hT, ι₁_fst_assoc, hL.1]

end InfinityCat
