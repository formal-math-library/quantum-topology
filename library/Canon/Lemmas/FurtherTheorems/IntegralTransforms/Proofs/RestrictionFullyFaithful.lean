import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.FreeRestriction
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.LinearColimits

/-!
# Restriction of colimit-preserving linear functors to a full part

Linear functors that preserve small colimits are restricted to a full part of their source.  This
preserves small colimits, and is fully faithful when linear adjunctions that generate the source
restrict to the part.

## Main results

* `FurtherTheorems.IntegralTransforms.preservesSmallColimits_partRestriction`
* `FurtherTheorems.IntegralTransforms.isHomotopyEquivalence_mapSpaceMap_partRestriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A}
  {M : SSet.QCat.{u}} {r : M.obj ⟶ A} {P : Set (M.obj _⦋0⦌)}

/-- Linear functors that preserve small colimits, restricted to a full part. -/
noncomputable abbrev partRestriction (hr : IsCoCartesianFibration (r ≫ p))
    (hP : IsPushforwardClosed (r ≫ p) P) :
    (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
        (fun _ => True) : SSet.{u}) :=
  linearRestriction (s := s) (P := fun _ => True)
    (Q := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying)
    (isLinearFunctor_fullSubcomplex_ι hr hP) fun _ _ _ => trivial

/-- A cocone of linear functors out of a full part is a colimit cocone when its values are. -/
theorem isColimitCocone_restriction_of_evalAt (hN : IsPresentablyLeftTensored.{w} p s)
    (hM : IsLeftTensored p r) (hP : IsPushforwardClosed (r ≫ p) P) {K : SSet.{u}}
    (hK : ∀ n, Small.{w} (K.obj n))
    {c : K ⊗ Δ[1] ⟶ (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
      (fun _ => True) : SSet.{u})}
    {y : (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
      (fun _ => True) : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ m : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u}) _⦋0⦌,
      IsColimitCocone (c ≫ linearFunctorsUnderlying p _ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m)
        ((linearFunctorsUnderlying p _ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m).app _ y)) : IsColimitCocone c y := by
  obtain ⟨hqN, hpres⟩ := hN.2.1
  have := quasicategory_nDelta_one.{u}
  have hr : IsCoCartesianFibration (((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) ≫ p) := by
    rw [Category.assoc]
    exact isCoCartesianFibration_fullSubfamily hM.isCoCartesianFibration hP
  exact isColimitCocone_linearFunctorsOn_of_evalAt (p := p) (r' := s) (P := fun _ => True)
    (r := (InfinityCat.fullSubcomplex M.obj P).ι ≫ r) hN.1 (hpres.hasColimitsOfShape hK)
    (fun T hT a => (preservesSmallColimits_iff _).1 ((hN.2.2 T hT).2 a) K hK)
    (fun e he => hM.isCoCartesianEdge_map _
      ((isLinearFunctor_fullSubcomplex_ι hM.isCoCartesianFibration hP).2 e he))
    hr (fun _ _ _ _ => trivial) hy hc

/-- **Restriction to a full part preserves small colimits.** -/
theorem preservesSmallColimits_partRestriction (hM : IsLeftTensored p r)
    (hN : IsPresentablyLeftTensored.{w} p s)
    (hP : IsPushforwardClosed (r ≫ p) P) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) :
    PreservesColimitsOfShape K (partRestriction.{w} (s := s) hM.isCoCartesianFibration hP) := by
  obtain ⟨hqN, hpres⟩ := hN.2.1
  intro h x hh
  refine isColimitCocone_restriction_of_evalAt hN hM hP hK
    (ι₁_comp_comp_eq_const _ hh.1) fun m => ?_
  have h₁ := linearRestriction_evalAt (s := s) (P := fun _ => True)
    (Q := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying)
    (isLinearFunctor_fullSubcomplex_ι hM.isCoCartesianFibration hP) (fun _ _ _ => trivial) m
  have h₂ := (preservesSmallColimits_iff _).1 (preservesSmallColimits_evalAt hpres.1
    ((isLinearFunctor_fullSubcomplex_ι hM.isCoCartesianFibration hP).underlying.app _ m)) _ hK _ _
    (preservesColimitsOfShape_cocontinuousLinearFunctorsUnderlying hM hN hK h x hh)
  rw [Category.assoc] at h₂
  rw [Category.assoc]
  exact (congrArg (fun φ => IsColimitCocone (h ≫ φ) (φ.app _ x)) h₁).mpr h₂

variable {M₀ : SSet.QCat.{u}} {r₀ : M₀.obj ⟶ A} {P₀ : Set (M₀.obj _⦋0⦌)} {ι : Type*}
  {F : ι → (M₀ ⟶ M)} {G : ι → (M ⟶ M₀)} {adj : ∀ i, InfinityCat.Adjunction (F i) (G i)}
  {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}
  {u₁ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) : SSet.{u}) _⦋0⦌}

/-- **Restriction to a full part is fully faithful** on the linear functors that preserve small
colimits, when linear adjunctions with generating values restrict to the part. -/
theorem isHomotopyEquivalence_mapSpaceMap_partRestriction
    (hadj : ∀ i, IsLinearAdjunction p r₀ r (adj i)) (hr₀ : IsCoCartesianFibration (r₀ ≫ p))
    (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p s)
    (hP₀ : IsPushforwardClosed (r₀ ≫ p) P₀) (hP : IsPushforwardClosed (r ≫ p) P)
    (hF : ∀ i, ∀ x ∈ P₀, (F i).hom.app _ x ∈ P) (hG : ∀ i, ∀ y ∈ P, (G i).hom.app _ y ∈ P₀)
    (hlin : ∀ i (H : M₀.obj ⟶ N), IsLinearFunctor p r₀ s H →
      ∃ h : IsLinearFunctor p r s ((G i).hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying)
    (hu : u₁.1.1 = u₀.1)
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hev' : IsEquivalence (linearFunctorsUnderlying p
      ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁))
    {κ : Type w} [Small.{u} κ] (e : κ → ι)
    (hcons : ∀ {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b),
      (∀ k, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u})
          ((hadj (e k)).1.underlying.app _ u₀)))) → IsInvertibleEdge f)
    (x y : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (partRestriction.{w} (s := s) hM.isCoCartesianFibration hP) x y) := by
  have := hN.1.innerFibration
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := s) fun H =>
      ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying
  refine Generation.forall_smallColimitClosure
    (P := {x | ∀ y, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (partRestriction.{w} (s := s) hM.isCoCartesianFibration hP) x y)}) ?_ ?_ ?_
    (mem_smallColimitClosure_freeLinearFunctors hadj hev hlin hM hN e hcons x) y
  · rintro _ ⟨i, z, rfl⟩ y
    exact isHomotopyEquivalence_mapSpaceMap_free (Q := fun F =>
      ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying) hN.1 hr₀
      hM.isCoCartesianFibration hP₀ hP (hadj i) (hF i) (hG i) (hlin i) hu hev hev' z y
  · exact fun e he ha y => isHomotopyEquivalence_mapSpaceMap_of_isInvertibleEdge _ he y (ha y)
  · intro K hK q c hq hc y
    refine isHomotopyEquivalence_mapSpaceMap_of_isColimitCocone _ (isColimitCocone_of_sset hc)
      (preservesSmallColimits_partRestriction hM hN hP hK _ _ (isColimitCocone_of_sset hc)) y
      fun k => ?_
    rw [ι₀_coconeCylinder]
    exact hq k y

end FurtherTheorems.IntegralTransforms
