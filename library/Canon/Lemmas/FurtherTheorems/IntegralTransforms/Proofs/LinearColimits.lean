import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Existence

/-!
# Colimits of linear functors of a given shape

Let `r' : N ⟶ A` be an infinity-category tensored over a monoidal infinity-category whose underlying
infinity-category has colimits of a shape, kept by tensoring with each object.  Linear functors
into `N` then have colimits of this shape, computed on the underlying infinity-categories.  Their
source may be any coCartesian fibration over `N(Δᵒᵖ)` with a map to `A` that preserves coCartesian
edges, such as a full part of a tensored infinity-category.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.5.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_isColimitCocone_linearFunctorsOn`: existence.
* `FurtherTheorems.IntegralTransforms.isColimitCocone_linearFunctorsOn_of_evalAt`: pointwise
  detection.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A M N L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}
  {P : (M ⟶ N) → Prop}

section

variable (hN : IsLeftTensored p r')
  (hL : HasColimitsOfShape L (tensoredUnderlying p r' : SSet.{u}))
  (hT : ∀ T, IsActionFunctor p r' T → ∀ a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
    PreservesColimitsOfShape L (lift (SSet.const a) (𝟙 (tensoredUnderlying p r' : SSet.{u})) ≫ T))

include hN hT in
open relativeCones in
/-- Transports of cones that are colimits at the marked entry are again of this kind. -/
theorem isUnderlyingColimit_of_isTransportEdge
    (z z' : (relativeCones r' L) _⦋0⦌) (e : Edge z z') (he : IsTransportEdge p e.edge)
    (hz : IsUnderlyingColimit p z) : IsUnderlyingColimit p z' := by
  intro m' F' hF' h' x' hh' hx'
  obtain ⟨m, F, h, x, hF, hh, hx, T, hTa, a, hTa'⟩ :=
    hN.exists_action_of_isTransportEdge z z' e he hF' hh' hx'
  have := hN.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  simpa using hTa' _ (𝟙 _) (by simpa using hT T hTa a _ _ (hz m F hF h x hh hx))

variable (hM : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))

include hM hN hL hT

open relativeCones in
/-- **Linear functors have colimits of a shape** when the underlying infinity-category of the
target has them and tensoring with each object keeps them; they are computed there. -/
theorem exists_isColimitCocone_linearFunctors
    (d : L ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) := by
  have := hN.innerFibration
  have := hN.quasicategory_base
  have : InnerFibration (r' ≫ p) := hN.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r' : SSet.{u}) := inferInstance
  have htr := isUnderlyingColimit_of_isTransportEdge hN hT
  let P' : Set (((ihom M).obj N) _⦋0⦌) :=
    {x | IsLinearFunctor p r r' ((homVertexEquiv M N).symm x)}
  have hle : linearFunctorsOn p r r' (fun _ => True) ≤ fullSections r' r P' := inf_le_left
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_fullSections_over
    (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) (u := r)
    (E := {e | IsCoCartesianEdge (r ≫ p) e}) (P := P')
    hN.isIsofibration hN.isDeltaMonoidal.isCoCartesianFibration hN.isCoCartesianFibration
    hN.isCoCartesianEdge_map (IsUnderlyingColimit p)
    (fun z hz => hN.isInitialOver_toDiagrams z fun z' e he => htr z z' e he hz) htr
    (fun w => hN.exists_isUnderlyingColimit_of_exists w fun _ F _ d' _ => hL (d' ≫ F)) hM
    (fun v hv => ⟨fun h e he => h.2 e he, fun h => ⟨by
      rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 hv,
        Equiv.symm_apply_apply], h⟩⟩)
    (d ≫ Subcomplex.homOfLE hle)
  let iso : (fullSections r' r P' : SSet.{u}) ≅ linearFunctorsOn p r r' (fun _ => True) :=
    { hom := Subcomplex.homOfLE (le_inf le_rfl fun _ _ _ => fun _ => trivial)
      inv := Subcomplex.homOfLE hle }
  refine ⟨h ≫ iso.hom, iso.hom.app _ x, ?_, hh.comp_iso iso, ?_⟩
  · rw [← cancel_mono iso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      hd]
  let G := linearFunctorsUnderlying p r r' fun _ => True
  have hx₁ := ι₁_comp_comp_eq_const G (ι₁_comp_comp_eq_const iso.hom hh.1)
  refine isColimitCocone_of_evalAt hx₁ fun m => ?_
  obtain ⟨F, hF, -⟩ := hN.segal 0
  obtain ⟨z, hz, hzc, hza⟩ := hk m.1
  have hF' := hN.isEquivalence_of_isAssociatedFunctor_zero hF
  refine (hF'.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const _ hx₁)).1
    (hz 0 F hF _ _ ?_ ?_)
  · refine (Category.assoc _ _ _).trans ?_
    rw [hzc, Category.assoc, ← Category.assoc G, restrictToFibre_evalAt, comp_lift_assoc,
      comp_const, Category.comp_id, MonoidalClosed.uncurry_natural_left,
      lift_whiskerLeft_assoc, Category.id_comp]
    rfl
  · refine (congrArg (fun φ : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) ⟶ N =>
      φ.app _ (iso.hom.app _ x)) (restrictToFibre_evalAt
        (hZ := uncurry_linearFunctorsOn_comp (p := p)) m)).trans ?_
    rw [hza]
    refine Eq.trans ?_ (congrArg (fun φ : M ⟶ N => φ.app _ m.1)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        (linearFunctorsOn p r r' (fun _ => True)).ι (iso.hom.app _ x))).symm
    exact congrArg ((MonoidalClosed.uncurry (linearFunctorsOn p r r' (fun _ => True)).ι).app _)
      (Prod.ext (SSet.const_app_vertex m.1 (iso.hom.app _ x))
        (SSet.const_app_vertex (iso.hom.app _ x) m.1).symm)

/-- Linear functors with a property that colimits of the shape keep have these colimits. -/
theorem exists_isColimitCocone_linearFunctorsOn
    (hP : ∀ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) →
        (∀ l : L _⦋0⦌, P ((homVertexEquiv M N).symm ((ι₀ ≫ h).app _ l).1)) →
          P ((homVertexEquiv M N).symm x.1))
    (d : L ⟶ (linearFunctorsOn p r r' P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' P : SSet.{u}))
      (x : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' P)
          ((linearFunctorsUnderlying p r r' P).app _ x) := by
  have hle : linearFunctorsOn p r r' P ≤ linearFunctorsOn p r r' (fun _ => True) :=
    le_inf inf_le_left fun _ _ _ => fun _ => trivial
  obtain ⟨h, x, hd, hh, hu⟩ :=
    exists_isColimitCocone_linearFunctors hN hL hT hM (d ≫ Subcomplex.homOfLE hle)
  have hx : x.1 ∈ {y | P ((homVertexEquiv M N).symm y)} := hP h x hu fun l =>
    (congrArg (fun φ : L ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) =>
      P ((homVertexEquiv M N).symm (φ.app _ l).1)) hd).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
  obtain ⟨h', x', hd', hcc, hxx, hh'⟩ := exists_isColimitCocone_of_le
    (C' := linearFunctorsOn p r r' P) (C := linearFunctorsOn p r r' (fun _ => True))
    (Q := {y | P ((homVertexEquiv M N).symm y)})
    (le_antisymm (le_inf hle inf_le_right)
      fun _ _ hy => ⟨hy.1.1, hy.2⟩) d
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Subcomplex.ι _) hd)) hh hx
  refine ⟨h', x', hd', hh', ?_⟩
  have e : linearFunctorsUnderlying p r r' P =
      Subcomplex.homOfLE hle ≫ linearFunctorsUnderlying p r r' fun _ => True :=
    MonoidalClosed.uncurry_injective rfl
  obtain rfl : h' ≫ Subcomplex.homOfLE hle = h := (cancel_mono (Subcomplex.ι _)).1 hcc
  obtain rfl : (Subcomplex.homOfLE hle).app _ x' = x := Subtype.ext hxx
  rw [e, ← Category.assoc]
  exact hu

/-- A cocone of linear functors with a property that colimits of the shape keep is a colimit
cocone when its values at the objects of the underlying infinity-category are. -/
theorem isColimitCocone_linearFunctorsOn_of_evalAt (hr : IsCoCartesianFibration (r ≫ p))
    (hP : ∀ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) →
        (∀ l : L _⦋0⦌, P ((homVertexEquiv M N).symm ((ι₀ ≫ h).app _ l).1)) →
          P ((homVertexEquiv M N).symm x.1))
    {c : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' P : SSet.{u})}
    {y : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      IsColimitCocone (c ≫ linearFunctorsUnderlying p r r' P ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m)
        ((linearFunctorsUnderlying p r r' P ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m).app _ y)) :
    IsColimitCocone c y := by
  have := hN.innerFibration
  have : InnerFibration (r' ≫ p) := hN.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r' : SSet.{u}) := inferInstance
  obtain ⟨h, x, hd, hh, hhu⟩ := exists_isColimitCocone_linearFunctorsOn hN hL hT hM hP (ι₀ ≫ c)
  refine hh.of_comp_of_reflects
    (fun e he => isInvertibleEdge_of_map_linearFunctorsUnderlying hN hr e he) hhu hd.symm hy ?_
  refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hy) fun m => ?_
  rw [Category.assoc]
  exact hc m

end

end FurtherTheorems.IntegralTransforms
