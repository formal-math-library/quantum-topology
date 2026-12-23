import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.CompactFreeFunctors
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.LinearVertex
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.RestrictedFunctors

/-!
# Free linear functors followed by functors on a part

A free linear functor on a compact value, followed by a linear functor that is defined on a full
part only and has compact values there, is the restriction of a compact free linear functor.

## Main results

* `FurtherTheorems.IntegralTransforms.restrictedFunctors_comp_linearVertex`
* `FurtherTheorems.IntegralTransforms.free_comp_mem_valuesOn`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open scoped Cardinal

namespace FurtherTheorems.IntegralTransforms

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A} {M₀ M : SSet.QCat.{u}}
  {r₀ : M₀.obj ⟶ A} {r : M.obj ⟶ A} {P₀ : Set (M₀.obj _⦋0⦌)} {P : Set (M.obj _⦋0⦌)}

/-- Following a free linear functor by a functor that is defined on a part only gives the
restriction of a free linear functor. -/
theorem exists_free_comp_iso [InnerFibration s] (hr₀ : IsCoCartesianFibration (r₀ ≫ p))
    (hr : IsCoCartesianFibration (r ≫ p))
    (hP₀ : IsPushforwardClosed (r₀ ≫ p) P₀) (hP : IsPushforwardClosed (r ≫ p) P)
    {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}
    {u₁ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) : SSet.{u}) _⦋0⦌}
    (hu : u₁.1.1 = u₀.1)
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hev' : IsEquivalence (linearFunctorsUnderlying p
      ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁))
    {G : M.obj ⟶ M₀.obj} (hG : IsLinearFunctor p r r₀ G) (hGP : ∀ y ∈ P, G.app _ y ∈ P₀)
    {x : M₀.obj ⟶ M.obj} (hx : IsLinearFunctor p r₀ r x) (hxP : ∀ a ∈ P₀, x.app _ a ∈ P)
    {F : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶ N}
    (hF : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s F)
    {H : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M.obj P : SSet.{u})}
    (hH : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
      ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) H)
    (hHι : H ≫ (InfinityCat.fullSubcomplex M.obj P).ι =
      (InfinityCat.fullSubcomplex M.obj P).ι ≫ G ≫ x) :
    ∃ (m : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u}) _⦋0⦌)
      (K : M₀.obj ⟶ N) (hK : IsLinearFunctor p r₀ s K),
      Nonempty (hoObj (hK.underlying.app _ u₀) ≅ hoObj (hF.underlying.app _ m)) ∧
      Nonempty (hoObj (linearVertex (R := fun _ => True)
          ((isLinearFunctor_fullSubcomplex_ι hr hP).comp (hG.comp hK)) trivial) ≅
        hoObj (linearVertex (R := fun _ => True) (hH.comp hF) trivial)) := by
  obtain ⟨G', hG', hGl⟩ := exists_restricted_linearFunctor hr hP hG hGP
  obtain ⟨x', hx', hxl⟩ := exists_restricted_linearFunctor hr₀ hP₀ hx hxP
  have hι₀ := isLinearFunctor_fullSubcomplex_ι hr₀ hP₀
  have hι := isLinearFunctor_fullSubcomplex_ι hr hP
  let i := (InfinityCat.fullSubcomplex M.obj P).ι
  have := hev.1
  have := hev.2.1
  obtain ⟨K₀, ⟨e⟩⟩ := exists_app_iso_of_isEquivalence hev
    (hF.underlying.app _ (hxl.underlying.app _ u₁))
  obtain ⟨K, hK, _, rfl⟩ := exists_linearVertex_eq K₀
  rw [evalAt_linearVertex] at e
  have hu' : hι₀.underlying.app _ u₁ = u₀ := Subtype.ext hu
  obtain ⟨j⟩ := nonempty_iso_of_isEquivalence hev'
    (x := linearVertex (R := fun _ => True) (hι₀.comp hK) trivial)
    (x' := linearVertex (R := fun _ => True) (hxl.comp hF) trivial) (by
      rw [evalAt_linearVertex, evalAt_linearVertex, hι₀.underlying_comp hK, hxl.underlying_comp hF]
      exact (congrArg (fun a => hoObj (hK.underlying.app _ a) ≅ _) hu').mpr e)
  let L := linearRestriction (s := s) (P := fun _ => True) (Q := fun _ => True) hGl
    fun _ _ _ => trivial
  have hGx : G' ≫ x' = H := by
    rw [← cancel_mono i, Category.assoc, hx', reassoc_of% hG', hHι]
  refine ⟨hxl.underlying.app _ u₁, K, hK, ⟨e⟩, ⟨?_⟩⟩
  have j' := (hoFunctor.map L).toFunctor.mapIso j
  have h₁ : linearVertex (R := fun _ => True) (hι.comp (hG.comp hK)) trivial =
      L.app _ (linearVertex (R := fun _ => True) (hι₀.comp hK) trivial) :=
    linearVertex_congr (by rw [reassoc_of% hG']) _ trivial (hGl.comp (hι₀.comp hK)) trivial
  have h₂ : linearVertex (R := fun _ => True) (hH.comp hF) trivial =
      L.app _ (linearVertex (R := fun _ => True) (hxl.comp hF) trivial) :=
    linearVertex_congr (by rw [← hGx, Category.assoc]) _ trivial (hGl.comp (hxl.comp hF)) trivial
  rw [h₁, h₂]
  exact j'

/-- Linear functors with a stronger property are a full part. -/
theorem isFullInclusion_linearFunctorsOn {K : SSet.{u}} {k : K ⟶ A} {R R' : (K ⟶ N) → Prop}
    (h : linearFunctorsOn p k s R ≤ linearFunctorsOn p k s R') :
    IsFullInclusion (Subcomplex.homOfLE h) where
  mono := inferInstance
  exists_lift {T} f hf := by
    refine ⟨Subcomplex.lift (f ≫ Subcomplex.ι _)
      (le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_)),
      (cancel_mono (linearFunctorsOn p k s R').ι).1 ?_⟩
    · rintro _ _ ⟨t, rfl⟩
      exact (f.app _ t).2.1
    · obtain ⟨v, hv⟩ := hf t
      have h₁ := (linearFunctorsOn_vertex v).2
      have h₂ : (f.app _ t).1 = v.1 := (congrArg Subtype.val hv).symm
      change R ((homVertexEquiv K N).symm (f.app _ t).1)
      rwa [h₂]
    · rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]

/-- The value of the restriction of families of linear functors at a functor. -/
theorem restrictedFunctors_linearVertex {M' : SSet.QCat.{u}} {r' : M'.obj ⟶ A}
    {P' : Set (M'.obj _⦋0⦌)} {R : (M.obj ⟶ M'.obj) → Prop}
    {T : (linearFunctorsOn p r r' R : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
        ((InfinityCat.fullSubcomplex M'.obj P').ι ≫ r') (fun _ => True) : SSet.{u})}
    (hT : T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex M'.obj P').ι =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app M'.obj)
    {K : M.obj ⟶ M'.obj} (hK : IsLinearFunctor p r r' K) (hR : R K)
    {H : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M'.obj P' : SSet.{u})}
    (hH : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
      ((InfinityCat.fullSubcomplex M'.obj P').ι ≫ r') H)
    (hHι : H ≫ (InfinityCat.fullSubcomplex M'.obj P').ι =
      (InfinityCat.fullSubcomplex M.obj P).ι ≫ K) :
    T.app _ (linearVertex hK hR) = linearVertex hH trivial :=
  Subtype.ext (((isFullInclusion_infinityCat_fullSubcomplex P').ihom
    (InfinityCat.fullSubcomplex M.obj P : SSet.{u})).app_injective
    ((congrArg (fun φ => φ.app _ (linearVertex hK hR)) hT).trans
      (congrArg (homVertexEquiv _ _) hHι.symm)))

/-- The value of the restriction of linear functors, followed by a functor that is defined on the
part. -/
theorem restrictedFunctors_comp_linearVertex {M' : SSet.QCat.{u}} {r' : M'.obj ⟶ A}
    {P' : Set (M'.obj _⦋0⦌)} {R : (M.obj ⟶ M'.obj) → Prop}
    {T : (linearFunctorsOn p r r' R : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
        ((InfinityCat.fullSubcomplex M'.obj P').ι ≫ r') (fun _ => True) : SSet.{u})}
    (hT : T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex M'.obj P').ι =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app M'.obj)
    {L : M.obj ⟶ M'.obj} (hL : IsLinearFunctor p r r' L) (hR : R L)
    {H : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M'.obj P' : SSet.{u})}
    (hH : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
      ((InfinityCat.fullSubcomplex M'.obj P').ι ≫ r') H)
    (hHι : H ≫ (InfinityCat.fullSubcomplex M'.obj P').ι =
      (InfinityCat.fullSubcomplex M.obj P).ι ≫ L)
    {K : (InfinityCat.fullSubcomplex M'.obj P' : SSet.{u}) ⟶ N}
    (hK : IsLinearFunctor p ((InfinityCat.fullSubcomplex M'.obj P').ι ≫ r') s K) :
    (T ≫ linearPostcomposition (P' := fun _ => True) hK fun _ _ _ => trivial).app _
      (linearVertex hL hR) = linearVertex (hH.comp hK) trivial := by
  change (linearPostcomposition (P' := fun _ => True) hK fun _ _ _ => trivial).app _
    (T.app _ (linearVertex hL hR)) = _
  rw [restrictedFunctors_linearVertex hT hL hR hH hHι]
  exact linearPostcomposition_linearVertex hK _ hH trivial

/-- Free linear functors on compact values, followed by a functor with compact values that is
defined on the part only, are restrictions of compact colimit-preserving functors. -/
theorem free_comp_mem_valuesOn {F : M₀ ⟶ M} {G : M ⟶ M₀} {adj : InfinityCat.Adjunction F G}
    (hadj : IsLinearAdjunction p r₀ r adj) (hr₀ : IsCoCartesianFibration (r₀ ≫ p))
    (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p s)
    (hP₀ : IsPushforwardClosed (r₀ ≫ p) P₀) (hP : IsPushforwardClosed (r ≫ p) P)
    (hG : ∀ y ∈ P, G.hom.app _ y ∈ P₀)
    {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}
    {u₁ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) : SSet.{u}) _⦋0⦌}
    (hu : u₁.1.1 = u₀.1)
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hev' : IsEquivalence (linearFunctorsUnderlying p
      ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁))
    (hlin : ∀ H : M₀.obj ⟶ N, IsLinearFunctor p r₀ s H →
      ∃ h : IsLinearFunctor p r s (G.hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying)
    {x : M₀.obj ⟶ M.obj} (hx : IsLinearFunctor p r₀ r x) (hxP : ∀ a ∈ P₀, x.app _ a ∈ P)
    {K : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶ N}
    (hK : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s K)
    (hKc : ∀ m, SSet.IsCardinalCompact.{w} ℵ₀ (hK.underlying.app _ m))
    {H : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M.obj P : SSet.{u})}
    (hH : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
      ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) H)
    (hHι : H ≫ (InfinityCat.fullSubcomplex M.obj P).ι =
      (InfinityCat.fullSubcomplex M.obj P).ι ≫ G.hom ≫ x) :
    linearVertex (R := fun _ => True) (hH.comp hK) trivial ∈
      valuesOn (partRestriction.{w} (s := s) hM.isCoCartesianFibration hP)
        {H | SSet.IsCardinalCompact.{w} ℵ₀ H} := by
  have := hN.1.innerFibration
  have := hev.2.1
  obtain ⟨m, K', hK', ⟨e⟩, ⟨j⟩⟩ := exists_free_comp_iso hr₀ hM.isCoCartesianFibration hP₀ hP hu hev
    hev' hadj.2.1 hG hx hxP hK hH hHι
  refine ⟨(freeFunctor.{w} hadj hlin).app _ (linearVertex hK' trivial), ?_, ⟨j⟩⟩
  refine isCardinalCompact_freeFunctor hadj hev hlin hM hN ?_
  rw [evalAt_linearVertex]
  exact isCardinalCompact_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ (hKc m)

end FurtherTheorems.IntegralTransforms
