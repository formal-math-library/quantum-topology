import Canon.Lemmas.FurtherTheory.RelativeTensor.FunctorTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.StableExchange

/-!
# Relative tensor products with left modules of functors

Let `M ⊗ N₀ ≃ T` be a relative tensor product of presentable stable infinity-categories and let `J`
be a small category whose objects are all isomorphic.  If `N` is the left module of functors
`J ⟶ N₀`, then `M ⊗ N` is the infinity-category of functors `J ⟶ T`.

## Main results

* `FurtherTheory.isStableRelativeTensor_curry_left`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

section Reversal

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The reverse of the base has the same underlying infinity-categories of modules. -/
theorem tensoredUnderlying_reversedMonoidal (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    tensoredUnderlying (reversedMonoidal p) r = tensoredUnderlying p r := by
  have key (p : A ⟶ NDelta.{u} 1) :
      tensoredUnderlying (reversedMonoidal p) r ≤ tensoredUnderlying p r := by
    refine (Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ ?_)
    have h := fibre_ι_comp (r ≫ reversedMonoidal p) (NDelta.pt fun _ => ⦋0⦌)
    have h' := congrArg (· ≫ NDelta.reverse 1) h
    simp only [reversedMonoidal, Category.assoc, NDelta.reverse_reverse, Category.comp_id,
      const_comp, NDelta.reverse_app_pt] at h'
    exact h'
  refine (key p).antisymm ?_
  have h := key (reversedMonoidal p)
  rwa [RightTensored.reversedMonoidal_reversedMonoidal] at h

/-- Linear functors are linear over the reverse of the base. -/
theorem IsLinearFunctor.reversedMonoidal {l : N ⟶ A} {F : M ⟶ N} (h : IsLinearFunctor p r l F) :
    IsLinearFunctor (reversedMonoidal p) r l F := by
  have e {X : SSet.{u}} (r : X ⟶ A) : r ≫ InfinityCat.reversedMonoidal p =
    InfinityCat.reversedMonoidal (r ≫ p) := (Category.assoc _ _ _).symm
  refine ⟨h.1, fun x hx => ?_⟩
  rw [e, ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff] at hx ⊢
  exact h.2 x hx

/-- The functor of underlying infinity-categories does not see the reversal. -/
theorem preservesSmallColimits_underlying_reversedMonoidal {l : N ⟶ A} {F : M ⟶ N}
    (h : IsLinearFunctor p r l F) (hc : SSet.PreservesSmallColimits.{w} h.underlying) :
    SSet.PreservesSmallColimits.{w} (IsLinearFunctor.reversedMonoidal h).underlying := by
  have key {S S' : M.Subcomplex} {T T' : N.Subcomplex} (hS : S = S') (hT : T = T')
      {f : (S : SSet.{u}) ⟶ T} {f' : (S' : SSet.{u}) ⟶ T'} (hf : f ≫ T.ι = S.ι ≫ F)
      (hf' : f' ≫ T'.ι = S'.ι ≫ F) (hfc : SSet.PreservesSmallColimits.{w} f) :
      SSet.PreservesSmallColimits.{w} f' := by
    subst hS hT
    obtain rfl : f = f' := by rw [← cancel_mono T.ι, hf, hf']
    exact hfc
  have hι {p : A ⟶ NDelta.{u} 1} (h : IsLinearFunctor p r l F) :
      h.underlying ≫ (tensoredUnderlying p l).ι = (tensoredUnderlying p r).ι ≫ F :=
    rfl
  exact key (tensoredUnderlying_reversedMonoidal p r).symm
    (tensoredUnderlying_reversedMonoidal p l).symm (hι h) (hι _) hc

end Reversal

section Left

variable {A M : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {N N₀ : SSet.QCat.{w + 1}}
  {l : N.obj ⟶ A} {l₀ : N₀.obj ⟶ A} {J : Type (w + 1)} [SmallCategory J] [Small.{w} J]
  [LocallySmall.{w} J] {a : J} {S : N.obj ⊗ nerve J ⟶ N₀.obj} {F : N₀ ⟶ N} {U : N ⟶ N₀}
  {adj : InfinityCat.Adjunction F U} {T : SSet.{w + 1}} {P₀ : pullback r l₀ ⟶ T}

/-- **The tensor product with an infinity-category of functors**, for modules of functors on the
left. -/
theorem isStableRelativeTensor_curry_left (ha : ∀ b : J, Nonempty (a ≅ b))
    (hS : S ≫ l₀ = fst _ _ ≫ l)
    (hU : lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve J) _⦋0⦌)) ≫ S = U.hom)
    (h : IsLinearAdjunction p l₀ l adj) (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsPresentablyLeftTensored.{w} p l) (hl₀ : IsPresentablyLeftTensored.{w} p l₀)
    (hSl : ∀ j, IsLinearFunctor p l l₀ (lift (𝟙 _) (SSet.const j) ≫ S))
    (hSc : ∀ j, SSet.PreservesSmallColimits.{w} (hSl j).underlying)
    (hN : SSet.IsStableCategory (tensoredUnderlying p l : SSet.{w + 1}))
    (hN₀ : SSet.IsStableCategory (tensoredUnderlying p l₀ : SSet.{w + 1}))
    {S₀ : (tensoredUnderlying p l : SSet.{w + 1}) ⊗ nerve J ⟶ tensoredUnderlying p l₀}
    (hS₀ : S₀ ≫ (tensoredUnderlying p l₀).ι = (tensoredUnderlying p l).ι ▷ nerve J ≫ S)
    (hc : InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)))
    {R : pullback r l ⊗ nerve J ⟶ pullback r l₀}
    (hR : R ≫ pullback.fst _ _ = fst _ _ ≫ pullback.fst _ _)
    (hR' : R ≫ pullback.snd _ _ = pullback.snd _ _ ▷ nerve J ≫ S)
    (hP₀ : IsStableRelativeTensor.{w} p r l₀ P₀) :
    IsStableRelativeTensor.{w} p r l (MonoidalClosed.curry ((β_ _ _).hom ≫ R ≫ P₀)) := by
  have hpp := RightTensored.reversedMonoidal_reversedMonoidal p
  have e {X : SSet.{w + 1}} (l : X ⟶ A) : l ≫ InfinityCat.reversedMonoidal p =
    InfinityCat.reversedMonoidal (l ≫ p) := (Category.assoc _ _ _).symm
  have hcf {X : SSet.{w + 1}} {l : X ⟶ A} (hl : IsLeftTensored p l) :
      IsCoCartesianFibration (l ≫ InfinityCat.reversedMonoidal p) :=
    e l ▸ ModuleReversal.isCoCartesianFibration_reversedMonoidal hl.isCoCartesianFibration
  have hce {X : SSet.{w + 1}} {l : X ⟶ A} (hl : IsLeftTensored p l) (x : X _⦋1⦌)
      (hx : IsCoCartesianEdge (l ≫ InfinityCat.reversedMonoidal p) x) :
      IsCoCartesianEdge (InfinityCat.reversedMonoidal p) (l.app _ x) := by
    rw [e, ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff] at hx
    exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff _ _).2
      (hl.isCoCartesianEdge_map x hx)
  have hP₁ : IsStableRelativeTensor.{w} (reversedMonoidal p) l₀ r
      ((pullbackSymmetry l₀ r).hom ≫ P₀) := IsStableRelativeTensor.exchange (hpp.symm ▸ hP₀)
  obtain ⟨S₀, hS₀, hc⟩ : ∃ S₀ : (tensoredUnderlying (reversedMonoidal p) l : SSet.{w + 1}) ⊗
      nerve J ⟶ tensoredUnderlying (reversedMonoidal p) l₀,
      S₀ ≫ (tensoredUnderlying (reversedMonoidal p) l₀).ι =
        (tensoredUnderlying (reversedMonoidal p) l).ι ▷ nerve J ≫ S ∧
      InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)) := by
    rw [tensoredUnderlying_reversedMonoidal, tensoredUnderlying_reversedMonoidal]
    exact ⟨S₀, hS₀, hc⟩
  have key := isStableRelativeTensor_barValues (p := reversedMonoidal p) ha hS hU h.isOver
    (hcf hl.1) (hce hl.1) (hcf hl₀.1) (hce hl₀.1) hr
    (fun j => IsLinearFunctor.reversedMonoidal (hSl j))
    (fun j => preservesSmallColimits_underlying_reversedMonoidal _ (hSc j))
    (IsLinearFunctor.reversedMonoidal h.1) (tensoredUnderlying_reversedMonoidal p l ▸ hN)
    (tensoredUnderlying_reversedMonoidal p l ▸ hl.2.1.choose_spec.1)
    (tensoredUnderlying_reversedMonoidal p l₀ ▸ hN₀)
    (tensoredUnderlying_reversedMonoidal p l₀ ▸ hl₀.2.1) hS₀ hc hP₁
  have hR₀ : R = (pullbackSymmetry r l).hom ▷ _ ≫ barFamily r hS ≫ (pullbackSymmetry l₀ r).hom := by
    refine pullback.hom_ext ?_ ?_
    · simp [hR, barFamily, pullback.lift_snd]
    · simp [hR', barFamily, pullback.lift_fst, ← comp_whiskerRight_assoc]
  have h₂ := key.exchange
  rwa [barValues, ← MonoidalClosed.curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (barFamily r hS),
    ← Category.assoc (_ ▷ _), ← hR₀] at h₂

end Left

end FurtherTheory
