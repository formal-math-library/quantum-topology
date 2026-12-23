import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.FurtherTheory.InfinityCat.CompactThickClosure
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.RestrictionFullyFaithful

/-!
# Compact colimit-preserving linear functors

Evaluation at generators has free linear functors as left adjoint values.  These are compact on
compact values, and they generate the compact linear functors under finite colimits and retracts.

## Main results

* `FurtherTheorems.IntegralTransforms.isCardinalCompact_freeFunctor`
* `FurtherTheorems.IntegralTransforms.mem_of_isCardinalCompact_linearFunctors`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open scoped Cardinal

namespace FurtherTheorems.IntegralTransforms

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A} {M₀ M : SSet.QCat.{u}}
  {r₀ : M₀.obj ⟶ A} {r : M.obj ⟶ A}

/-- Evaluation of colimit-preserving linear functors at an object preserves small colimits. -/
theorem preservesSmallColimits_underlying_evalAt (hM : IsLeftTensored p r)
    (hN : IsPresentablyLeftTensored.{w} p s) (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
    [Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u})]
    [Quasicategory (tensoredUnderlying p s : SSet.{u})] :
    SSet.PreservesSmallColimits.{w} (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m) := by
  obtain ⟨_, hpres⟩ := hN.2.1
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh => ?_
  have := (preservesSmallColimits_iff _).1 (preservesSmallColimits_evalAt hpres.1 m) _ hK _ _
    (preservesColimitsOfShape_cocontinuousLinearFunctorsUnderlying hM hN hK h x hh)
  rwa [Category.assoc] at this

variable {ι : Type*} {F : ι → (M₀ ⟶ M)} {G : ι → (M ⟶ M₀)}
  {adj : ∀ i, InfinityCat.Adjunction (F i) (G i)}
  {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}

/-- The free colimit-preserving linear functor `G ≫ x` on a linear functor `x`. -/
noncomputable abbrev freeFunctor {F : M₀ ⟶ M} {G : M ⟶ M₀} {adj : InfinityCat.Adjunction F G}
    (hadj : IsLinearAdjunction p r₀ r adj)
    (hlin : ∀ H : M₀.obj ⟶ N, IsLinearFunctor p r₀ s H →
      ∃ h : IsLinearFunctor p r s (G.hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying) :
    (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
  linearRestriction (P := fun H => ∃ h : IsLinearFunctor p r s H,
    SSet.PreservesSmallColimits.{w} h.underlying) (Q := fun _ => True) hadj.2.1
    fun H hH _ => hlin H hH

/-- **Free linear functors on compact values are compact.** -/
theorem isCardinalCompact_freeFunctor {F : M₀ ⟶ M} {G : M ⟶ M₀}
    {adj : InfinityCat.Adjunction F G} (hadj : IsLinearAdjunction p r₀ r adj)
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hlin : ∀ H : M₀.obj ⟶ N, IsLinearFunctor p r₀ s H →
      ∃ h : IsLinearFunctor p r s (G.hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying)
    (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p s)
    {x : (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ ((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀).app _ x)) :
    SSet.IsCardinalCompact.{w} ℵ₀ ((freeFunctor.{w} hadj hlin).app _ x) := by
  have := hN.1.innerFibration
  have := quasicategory_nDelta_one.{u}
  obtain ⟨_, hpres⟩ := hN.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := s) fun H =>
      ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying
  let aR := hadj.restriction (s := s) (P := fun _ => True) (Q := fun H =>
    ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying)
    (fun _ _ _ => trivial) fun H hH _ => hlin H hH
  have hq : linearRestriction (s := s) (P := fun _ => True) (Q := fun H =>
      ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying) hadj.1
      (fun _ _ _ => trivial) ≫ linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀ =
      cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (hadj.1.underlying.app _ u₀) :=
    linearRestriction_evalAt _ _ u₀
  have hR := preservesSmallColimits_of_comp_isEquivalence hev
    (hq ▸ preservesSmallColimits_underlying_evalAt hM hN (hadj.1.underlying.app _ u₀))
  exact aR.isCardinalCompact_app (fun K hK q c _ hc => hR K hK q c hc)
    ((hev.isCardinalCompact_iff ℵ₀ x).1 hx)

/-- **Compact colimit-preserving linear functors** lie in each class that contains the free ones on
compact values and is closed under finite colimits and retracts. -/
theorem mem_of_isCardinalCompact_linearFunctors {κ : Type w} [Small.{u} κ] {F : κ → (M₀ ⟶ M)}
    {G : κ → (M ⟶ M₀)} {adj : ∀ i, InfinityCat.Adjunction (F i) (G i)}
    (hadj : ∀ i, IsLinearAdjunction p r₀ r (adj i))
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hlin : ∀ i (H : M₀.obj ⟶ N), IsLinearFunctor p r₀ s H →
      ∃ h : IsLinearFunctor p r s ((G i).hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying)
    (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p s)
    (hcons : ∀ {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b),
      (∀ k, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u})
          ((hadj k).1.underlying.app _ u₀)))) → IsInvertibleEdge f)
    (hNgen : InfinityCat.IsCompactlyGenerated.{w} (tensoredUnderlying p s : SSet.{u}))
    (hX : SSet.IsPresentable.{w} (cocontinuousLinearFunctors.{w} p r s : SSet.{u}))
    {Q : Set ((cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌)}
    (hfree : ∀ i (x : (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) _⦋0⦌),
      SSet.IsCardinalCompact.{w} ℵ₀ ((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀).app _ x) →
      (freeFunctor.{w} (hadj i) (hlin i)).app _ x ∈ Q)
    (hfin : ∀ (L : SSet.{u}) [L.Finite]
      (h : L ⊗ Δ[1] ⟶ (cocontinuousLinearFunctors.{w} p r s : SSet.{u}))
      (x : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ k, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q)
    (hret : ∀ {x y : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌},
      Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q)
    {H : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌}
    (hH : SSet.IsCardinalCompact.{w} ℵ₀ H) : H ∈ Q := by
  have := hX.1
  have := hN.1.innerFibration
  have hL₀ : InfinityCat.IsCompactlyGenerated.{w}
      (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) :=
    ⟨hev.1, (hev.isPresentableRelativeTo_iff _).2 hNgen.2⟩
  have := hL₀.1
  have := hev.2.1
  obtain ⟨S₀, _, hS₀, hgen⟩ := hL₀.exists_generators
  let S : Set ((cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌) :=
    Set.range fun q : κ × S₀ => (freeFunctor.{w} (hadj q.1) (hlin q.1)).app _ q.2.1
  have hc : ∀ x ∈ S₀, SSet.IsCardinalCompact.{w} ℵ₀ ((linearFunctorsUnderlying p r₀ s
      (fun _ => True) ≫ SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀).app _ x) :=
    fun x hx => (hev.isCardinalCompact_iff ℵ₀ x).2 (hS₀ x hx)
  have hSgen : ∀ y, y ∈ Generation.smallColimitClosure.{w} _ S := fun y => by
    refine Generation.forall_smallColimitClosure ?_ Generation.isReplete_smallColimitClosure
      Generation.isClosedUnderSmallColimits_smallColimitClosure
      (mem_smallColimitClosure_freeLinearFunctors hadj hev hlin hM hN id hcons y)
    rintro _ ⟨i, x, rfl⟩
    have hf : SSet.PreservesSmallColimits.{w} (freeFunctor.{w} (hadj i) (hlin i)) :=
      (preservesSmallColimits_iff _).2 fun _ _ _ _ hc => ((hadj i).restriction (s := s)
        (P := fun _ => True) (Q := fun H => ∃ h : IsLinearFunctor p r s H,
          SSet.PreservesSmallColimits.{w} h.underlying)
        (fun _ _ _ => trivial) fun H hH _ => hlin i H hH).isColimitCocone_comp hc
    exact Generation.app_mem_smallColimitClosure (G' := S) hf (fun g hg =>
      Generation.subset_smallColimitClosure ⟨(i, ⟨g, hg⟩), rfl⟩) (hgen x)
  refine FurtherTheory.mem_of_isCardinalCompact_of_finiteColimits.{w} hX.2.1 hX.2.2.1 S ?_
    (DetectsInvertible.of_smallColimitClosure hSgen) ?_ hfin hret hH
  · rintro _ ⟨⟨i, x⟩, rfl⟩
    exact isCardinalCompact_freeFunctor (hadj i) hev (hlin i) hM hN (hc x.1 x.2)
  · rintro _ ⟨⟨i, x⟩, rfl⟩
    exact hfree i x.1 (hc x.1 x.2)

end FurtherTheorems.IntegralTransforms
