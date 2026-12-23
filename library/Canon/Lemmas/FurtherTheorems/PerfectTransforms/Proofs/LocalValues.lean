import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.NaturalityPostcomposition
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearDescent

/-!
# Local values of universal arrows

Let `v : C ⟶ C'` and `k : E ⟶ E'` be monoidal functors that commute with `hC : C ⟶ E` and
`hC' : C' ⟶ E'`.  If an arrow between linear functors into `E` becomes, after `k`, a universal
arrow to a functor whose composite with the right adjoint of `hC'` is an equivalence, its values
exhibit, after `v` and `k`, values of this right adjoint.

## Main results

* `FurtherTheorems.PerfectTransforms.isRightAdjointValue_of_restricted`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace FurtherTheorems.PerfectTransforms

variable {A C C' E E' M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {qE' : E' ⟶ NDelta.{u} 1} {g : A ⟶ C}
  {g' : A ⟶ C'} {hC : C ⟶ E} {hC' : C' ⟶ E'} {gE : A ⟶ E} {gE' : A ⟶ E'} {v : C ⟶ C'}
  {k : E ⟶ E'} {r : M ⟶ A}

/-- Maps to a tensored infinity-category agree when their families and their arrows do. -/
theorem hom_ext_module {K : SSet.{u}} {x y : K ⟶ leftModuleOfFunctor qC g}
    (h₁ : x ≫ toAlgebra qC g = y ≫ toAlgebra qC g) (h₂ : x ≫ arrow qC g = y ≫ arrow qC g) :
    x = y := by
  refine pullback.hom_ext h₁ ((cancel_mono (selfTensored qC).ι).1 ?_)
  rw [Category.assoc, Category.assoc]
  exact h₂

/-- A monoidal functor that preserves small colimits carries invertible morphisms of families of
linear functors to such of the families that commute with it. -/
theorem isInvertibleEdge_of_commutesWithPostcomposition (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqC' : IsDeltaMonoidal 1 qC') (hg : IsMonoidalFunctor p qC g)
    (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    (hvc : SSet.PreservesSmallColimits.{w} (fibreMap v hv.1 (NDelta.corolla 1)))
    {S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' g'}
    (hS : IsInducedModuleMap qC qC' g g' v S) {T T' : SSet.{u}} [Quasicategory T] {κ : T ⟶ T'}
    {Φ : T ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g) : SSet.{u})}
    {Φ' : T' ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC' g') : SSet.{u})}
    (h : CommutesWithPostcomposition S κ Φ Φ') {x y : T _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge (e.map Φ)) :
    InfinityCat.IsInvertibleEdge ((e.map κ).map Φ') := by
  have hg' : IsMonoidalFunctor p qC' g' := by
    subst hgv
    exact ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  obtain ⟨S', hS', hSl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hp.isCoCartesianFibration
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  obtain rfl : S = S' := hom_ext_module (hS.1.trans hS'.1.symm) (hS.2.trans hS'.2.symm)
  have := (hg.isLeftTensored_module hp hqC).isIsofibration.2.2.1
  have := (hg'.isLeftTensored_module hp hqC').isIsofibration.2.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_cocontinuousLinearFunctors
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r (toAlgebra qC' g') : SSet.{u}) :=
    quasicategory_cocontinuousLinearFunctors
  let V := cocontinuousPostcomposition.{w} (r := r) hSl
    (hS.preservesSmallColimits_underlying hp hqC hqC' hg hv hgv hSl hvc)
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := h
  obtain rfl : Ψ = Φ ≫ V := (cancel_mono (Subcomplex.ι _)).1
    (hΨ.trans (Category.assoc _ _ _).symm)
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hΨΦ e).1 (he.map V)

/-- The values of an edge of composites. -/
theorem valueAt_edge {L : ((ihom M).obj (leftModuleOfFunctor qE gE)).Subcomplex}
    {L' : ((ihom M).obj (leftModuleOfFunctor qE' gE')).Subcomplex}
    {S : leftModuleOfFunctor qE gE ⟶ leftModuleOfFunctor qE' gE'}
    (hS : S ≫ source qE' gE' = source qE gE ≫ k) {e : (L : SSet.{u}) _⦋1⦌}
    {e' : (L' : SSet.{u}) _⦋1⦌} (h : e'.1 = ((ihom M).map S).app _ e.1) (m : M _⦋0⦌) :
    (valueAt L' m).app _ e' = k.app _ ((valueAt L m).app _ e) := by
  have h₁ : SSet.yonedaEquiv.symm e' ≫ L'.ι =
      (SSet.yonedaEquiv.symm e ≫ L.ι) ≫ (ihom M).map S := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  have h₂ : SSet.yonedaEquiv.symm e' ≫ valueAt L' m =
      (SSet.yonedaEquiv.symm e ≫ valueAt L m) ≫ k := by
    rw [valueAt, ← Category.assoc, comp_objectAt, h₁, uncurry_natural_right, Category.assoc,
      Category.assoc, hS, valueAt, ← Category.assoc (SSet.yonedaEquiv.symm e), comp_objectAt]
    simp only [Category.assoc]
  have h₃ := congrArg SSet.yonedaEquiv h₂
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h₃

/-- **Local values of universal arrows.** An arrow that becomes universal exhibits values of the
right adjoint there. -/
theorem isRightAdjointValue_of_restricted (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hqC' : IsDeltaMonoidal 1 qC') (hqE' : IsDeltaMonoidal 1 qE') (hg : IsMonoidalFunctor p qC g)
    (hhC' : IsMonoidalFunctor qC' qE' hC') (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    (hgE' : g' ≫ hC' = gE') (hvk : hC ≫ k = v ≫ hC')
    (hvc : SSet.PreservesSmallColimits.{w} (fibreMap v hv.1 (NDelta.corolla 1)))
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE gE}
    (hφ : IsInducedModuleMap qC qE g gE hC φ)
    {S : leftModuleOfFunctor qE gE ⟶ leftModuleOfFunctor qE' gE'}
    (hS : IsInducedModuleMap qE qE' gE gE' k S)
    {φ' : leftModuleOfFunctor qC' g' ⟶ leftModuleOfFunctor qE' gE'}
    (hφ' : φ' ≫ arrow qE' gE' = arrow qC' g' ≫ (ihom (Δ[1] : SSet.{u})).map hC')
    {hM : Quasicategory (leftModuleOfFunctor qC' g')}
    {hN : Quasicategory (leftModuleOfFunctor qE' gE')}
    {R : leftModuleOfFunctor qE' gE' ⟶ leftModuleOfFunctor qC' g'}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ')
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC' g')
      (toAlgebra qE' gE') a)
    (hφc : SSet.PreservesSmallColimits.{w} ha.1.underlying)
    (hRc : SSet.PreservesSmallColimits.{w} ha.2.1.underlying) {B : SSet.{u}} [Quasicategory B]
    {J : B ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qE' gE') : SSet.{u})}
    (hJ : IsEquivalence (J ≫ cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc))
    {x : (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g) : SSet.{u}) _⦋0⦌}
    {y y' : (cocontinuousLinearFunctors.{w} p r (toAlgebra qE gE) : SSet.{u}) _⦋0⦌}
    (hy : y.1 = ((ihom M).map φ).app _ x.1) {θ : Edge y y'}
    {z : (cocontinuousLinearFunctors.{w} p r (toAlgebra qE' gE') : SSet.{u}) _⦋0⦌} {b : B _⦋0⦌}
    {θ' : Edge z (J.app _ b)} (hθ' : IsUniversalArrow J θ')
    (hθ : θ'.edge.1 = ((ihom M).map S).app _ θ.edge.1)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    IsRightAdjointValue hC' hhC'.1
      (v.app _ ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)) m.1).app _ x))
      (k.app _ ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qE gE)) m.1).app _
        θ.edge)) := by
  have hg' : IsMonoidalFunctor p qC' g' := by
    subst hgv
    exact ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  obtain ⟨V, hV, hVl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hp.isCoCartesianFibration
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  let L := cocontinuousLinearFunctors.{w} p r (toAlgebra qC g)
  let L' := cocontinuousLinearFunctors.{w} p r (toAlgebra qC' g')
  let W : (L : SSet.{u}) ⟶ L' := cocontinuousPostcomposition.{w} (r := r) hVl
    (hV.preservesSmallColimits_underlying hp hqC hqC' hg hv hgv hVl hvc)
  have hφ₁ : φ' ≫ toAlgebra qE' gE' = toAlgebra qC' g' := ha.1.1
  have hVφ : φ ≫ S = V ≫ φ' := by
    refine hom_ext_module ?_ ?_
    · rw [Category.assoc, hS.1, hφ.1, Category.assoc, hφ₁, hV.1]
    · rw [Category.assoc, hS.2, reassoc_of% hφ.2, Category.assoc, hφ', reassoc_of% hV.2,
        ← Functor.map_comp, ← Functor.map_comp, hvk]
  obtain rfl : z = (cocontinuousPostcomposition.{w} (r := r) ha.1 hφc).app _ (W.app _ x) := by
    refine Subtype.ext ?_
    have h₁ : ((ihom M).map φ').app _ (((ihom M).map V).app _ x.1) =
        ((ihom M).map S).app _ (((ihom M).map φ).app _ x.1) := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
        ← Functor.map_comp, hVφ]
    have h₂ := congrArg (((ihom M).obj (leftModuleOfFunctor qE' gE')).δ 1) hθ
    refine (congrArg Subtype.val θ'.src_eq).symm.trans (h₂.trans ?_)
    rw [← δ_naturality_apply]
    refine Eq.trans (congrArg (((ihom M).map S).app _) ?_) h₁.symm
    exact (congrArg Subtype.val θ.src_eq).trans hy
  have h := isRightAdjointValue_of_isUniversalArrow hp hqC' hqE' hg' hhC' hgE' hφ' ha hφc hRc hJ
    hθ' m
  refine (congrArg₂ (IsRightAdjointValue hC' hhC'.1) ?_ ?_).mp h
  · have h₁ := comp_valueAt (K := W) (L := L) (L' := L') rfl (IntegralKernel.source_of_arrow hV.2)
      m.1
    exact congrArg (fun t : (L : SSet.{u}) ⟶ C' => t.app _ x) h₁
  · exact valueAt_edge (IntegralKernel.source_of_arrow hS.2) hθ m.1

end FurtherTheorems.PerfectTransforms
