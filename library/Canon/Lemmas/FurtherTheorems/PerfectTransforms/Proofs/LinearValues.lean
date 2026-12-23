import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueOfAdjunction
import Canon.Lemmas.InfinityCat.LinearTransform.PostcompositionAdjunction
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TriangleValues
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UniversalEquivalence

/-!
# Values of linear functors

Let `C` be tensored over `A` through a monoidal functor.  A linear functor into `C` has a value in
`C` at every object over `[0]`, and a morphism of linear functors is invertible if its values are.
A linear right adjoint `R` of a monoidal functor acts on linear functors by composition, with
values of the counit that exhibit values of a right adjoint.

## Main definitions

* `FurtherTheorems.PerfectTransforms.valueAt`: the value in `C` of functors into `C` as tensored over
  `A`

## Main results

* `FurtherTheorems.PerfectTransforms.isInvertibleEdge_of_valueAt`
* `FurtherTheorems.PerfectTransforms.isRightAdjointValue_valueAt`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace FurtherTheorems.PerfectTransforms

variable {A C C' M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : C ⟶ NDelta.{u} 1}
  {q' : C' ⟶ NDelta.{u} 1} {g : A ⟶ C} {g' : A ⟶ C'} {r : M ⟶ A}

/-- The value at `m` of maps into an infinity-category. -/
noncomputable def objectAt {E : SSet.{u}} (L : ((ihom M).obj E).Subcomplex) (m : M _⦋0⦌) :
    (L : SSet.{u}) ⟶ E :=
  lift (SSet.const m) (𝟙 _) ≫ uncurry L.ι

/-- The value at `m` of a family of maps. -/
theorem comp_objectAt {E X : SSet.{u}} {L : ((ihom M).obj E).Subcomplex} (K : X ⟶ L) (m : M _⦋0⦌) :
    K ≫ objectAt L m = lift (SSet.const m) (𝟙 _) ≫ uncurry (K ≫ L.ι) := by
  rw [uncurry_natural_left, lift_whiskerLeft_assoc, objectAt, ← Category.assoc K, comp_lift,
    comp_const, Category.comp_id, Category.id_comp]

/-- The value in `C` at `m` of maps into `C` as tensored over `A`. -/
noncomputable def valueAt (L : ((ihom M).obj (leftModuleOfFunctor q g)).Subcomplex) (m : M _⦋0⦌) :
    (L : SSet.{u}) ⟶ C :=
  objectAt L m ≫ source q g

/-- Values of composites. -/
theorem comp_valueAt {L : ((ihom M).obj (leftModuleOfFunctor q g)).Subcomplex}
    {L' : ((ihom M).obj (leftModuleOfFunctor q' g')).Subcomplex} {K : (L : SSet.{u}) ⟶ L'}
    {S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g'} {v : C ⟶ C'}
    (hK : K ≫ L'.ι = L.ι ≫ (ihom M).map S) (hS : S ≫ source q' g' = source q g ≫ v) (m : M _⦋0⦌) :
    K ≫ valueAt L' m = valueAt L m ≫ v := by
  rw [valueAt, ← Category.assoc, comp_objectAt, hK, uncurry_natural_right, Category.assoc,
    Category.assoc, hS, valueAt, objectAt]
  simp only [Category.assoc]

/-- Values at objects over `[0]` are objects of the underlying infinity-category. -/
theorem valueAt_comp (hg : g ≫ q = p) {L : ((ihom M).obj (leftModuleOfFunctor q g)).Subcomplex}
    (hL : L ≤ sections (toAlgebra q g) r) (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    valueAt L m.1 ≫ q = SSet.const (NDelta.corolla 1) := by
  have hι : uncurry L.ι ≫ toAlgebra q g = fst _ _ ≫ r :=
    uncurry_sections_comp (Subcomplex.homOfLE hL)
  have hm : p.app _ (r.app _ m.1) = NDelta.pt fun _ => ⦋0⦌ :=
    (NatTrans.comp_app_apply r p _ m.1).symm.trans ((vertex_mem_fibre_iff _ _ _).1 m.2)
  rw [valueAt, objectAt, Category.assoc, Category.assoc, source_comp hg, Category.assoc,
    reassoc_of% hι, lift_fst_assoc, ← Category.assoc, const_comp, ← Category.assoc, const_comp,
    const_comp, hm]
  exact congrArg SSet.const (NDelta.addMarked_pt.{u} 0)

/-- **Values detect invertible morphisms** of linear functors. -/
theorem isInvertibleEdge_of_valueAt (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hg : IsMonoidalFunctor p q g) (hr : IsCoCartesianFibration (r ≫ p))
    {P : (M ⟶ leftModuleOfFunctor q g) → Prop}
    {x y : (linearFunctorsOn p r (toAlgebra q g) P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, InfinityCat.IsInvertibleEdge
      (e.map (valueAt (linearFunctorsOn p r (toAlgebra q g) P) m.1))) :
    InfinityCat.IsInvertibleEdge e := by
  have hE := hg.isLeftTensored_module hp hq
  have := hE.isIsofibration.2.2.1
  have := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration_nDelta q
  let L := linearFunctorsOn p r (toAlgebra q g) P
  refine isInvertibleEdge_linearFunctorsOn_of_underlying hE hr e fun m => ?_
  have hι : uncurry (SSet.yonedaEquiv.symm e.edge ≫ L.ι) ≫ toAlgebra q g = fst _ _ ≫ r :=
    uncurry_sections_comp (SSet.yonedaEquiv.symm e.edge ≫ Subcomplex.homOfLE
      (inf_le_left.trans inf_le_left : L ≤ sections (toAlgebra q g) r))
  refine isInvertibleEdge_of_source hq.isCoCartesianFibration _ (r.app _ m.1) ?_ ?_
  · rw [Category.assoc, hι, lift_fst_assoc, const_comp]
  · have e₁ : (lift (SSet.const m.1) (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm e.edge ≫ L.ι)) ≫
        source q g = SSet.yonedaEquiv.symm e.edge ≫ valueAt L m.1 := by
      rw [valueAt, ← Category.assoc (SSet.yonedaEquiv.symm e.edge), comp_objectAt]
    rw [e₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (isInvertibleEdge_iff_edge _).1 (h m)

/-- The colimit-preserving linear functors into a tensored infinity-category form one. -/
theorem quasicategory_cocontinuousLinearFunctors {E : SSet.{u}} {s : E ⟶ A} [InnerFibration s] :
    Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
  quasicategory_linearFunctorsOn (p := p) (r := r) (s := s) fun F =>
    ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying

/-- Values detect invertible morphisms of colimit-preserving linear functors. -/
theorem isInvertibleEdge_of_valueAt_cocontinuous (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hg : IsMonoidalFunctor p q g) (hr : IsCoCartesianFibration (r ≫ p))
    {x y : (cocontinuousLinearFunctors.{w} p r (toAlgebra q g) : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, InfinityCat.IsInvertibleEdge
      (e.map (valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra q g)) m.1))) :
    InfinityCat.IsInvertibleEdge e :=
  isInvertibleEdge_of_valueAt hp hq hg hr (P := fun F =>
    ∃ h : IsLinearFunctor p r (toAlgebra q g) F, SSet.PreservesSmallColimits.{w} h.underlying) e h

section Counit

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
  {φ : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
  {hM : Quasicategory (leftModuleOfFunctor q g)}
  {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
  {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor q g}
  {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
    (ObjectProperty.homMk R)}

/-- **The counit of composition with a linear right adjoint** has values of a right adjoint. -/
theorem isRightAdjointValue_valueAt (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p q g) (hhC : IsMonoidalFunctor q qE hC)
    (hφ : φ ≫ arrow qE (g ≫ hC) = arrow q g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra q g)
      (toAlgebra qE (g ≫ hC)) a)
    [InnerFibration (toAlgebra q g)] [InnerFibration (toAlgebra qE (g ≫ hC))]
    (hφc : SSet.PreservesSmallColimits.{w} ha.1.underlying)
    (hRc : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
    (y : (cocontinuousLinearFunctors.{w} p r (toAlgebra qE (g ≫ hC)) : SSet.{u}) _⦋0⦌)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    IsRightAdjointValue hC hhC.1
      ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra q g)) m.1).app _
        ((cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc).app _ y))
      ((valueAt (cocontinuousLinearFunctors.{w} p r (toAlgebra qE (g ≫ hC))) m.1).app _
        (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫
          (ha.cocontinuousPostcomposition (r := r) hφc hRc).counit))) := by
  let N := cocontinuousLinearFunctors.{w} p r (toAlgebra qE (g ≫ hC))
  let L := cocontinuousLinearFunctors.{w} p r (toAlgebra q g)
  let κ : (N : SSet.{u}) ⊗ Δ[1] ⟶ (N : SSet.{u}) :=
    (ha.cocontinuousPostcomposition (r := r) hφc hRc).counit
  let n := (objectAt N m.1).app _ y
  have hR : cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc ≫ objectAt L m.1 =
      objectAt N m.1 ≫ R := by
    rw [comp_objectAt, objectAt, Category.assoc]
    exact congrArg (lift _ _ ≫ ·) (uncurry_natural_right _ _)
  have hκι : κ ≫ N.ι = (N.ι ▷ Δ[1]) ≫ postcompTransformation M a.counit :=
    ha.cocontinuousPostcomposition_counit_ι hφc hRc
  have hκ : κ ≫ objectAt N m.1 = (objectAt N m.1 ▷ Δ[1]) ≫ a.counit := by
    have e : lift (SSet.const m.1) (𝟙 ((N : SSet.{u}) ⊗ Δ[1])) ≫ (α_ M (N : SSet.{u}) Δ[1]).inv =
        lift (SSet.const m.1) (𝟙 (N : SSet.{u})) ▷ Δ[1] := by
      ext d z <;> rfl
    refine (comp_objectAt κ m.1).trans ?_
    rw [hκι, uncurry_family_postcompTransformation, reassoc_of% e, ← comp_whiskerRight_assoc]
    rfl
  have hn : (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt fun _ => ⦋0⦌ := by
    have hι : uncurry N.ι ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ r :=
      uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
    have h : objectAt N m.1 ≫ toAlgebra qE (g ≫ hC) ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
      rw [objectAt, Category.assoc, reassoc_of% hι, lift_fst_assoc, ← Category.assoc, const_comp,
        const_comp]
      exact congrArg SSet.const ((NatTrans.comp_app_apply r p _ m.1).symm.trans
        ((vertex_mem_fibre_iff _ _ _).1 m.2))
    rw [← NatTrans.comp_app_apply (objectAt N m.1), h]
    exact SSet.const_app_vertex _ _
  have hv := IsLinearAdjunction.isRightAdjointValue hp hq hqE hg hhC hφ ha n hn
  have e₁ : (valueAt L m.1).app _ ((cocontinuousPostcomposition.{w} (r := r) ha.2.1 hRc).app _ y) =
      (source q g).app _ (R.app _ n) := by
    rw [valueAt, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply (cocontinuousPostcomposition _ _), hR, NatTrans.comp_app_apply]
  have e₂ : (valueAt N m.1).app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ κ)) =
      SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ a.counit ≫ source qE (g ≫ hC)) := by
    rw [← SSet.yonedaEquiv_comp, valueAt, Category.assoc, reassoc_of% hκ, lift_whiskerRight_assoc,
      const_comp]
  exact (congrArg₂ (IsRightAdjointValue hC hhC.1) e₁ e₂).mpr hv

end Counit

end FurtherTheorems.PerfectTransforms
