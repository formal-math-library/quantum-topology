import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.FreeComposites

/-!
# Endofunctors whose composites come from compact functors

Fix a linear functor `K` that is defined on a full part `P` of compact objects only, and preserves
finite colimits.  The colimit-preserving linear endofunctors `H` that carry `P` into itself and for
which `H` followed by `K` is the restriction of a compact colimit-preserving linear functor are
closed under finite colimits and retracts.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_mem_valuesOn_of_isColimitCocone`
* `FurtherTheorems.IntegralTransforms.exists_mem_valuesOn_of_retract`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open scoped Cardinal

namespace FurtherTheorems.IntegralTransforms

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A} {M₀ M : SSet.QCat.{u}}
  {r₀ : M₀.obj ⟶ A} {r : M.obj ⟶ A} {P₀ : Set (M₀.obj _⦋0⦌)} {P : Set (M.obj _⦋0⦌)}

/-- Linear functors out of a full part have small colimits. -/
theorem hasColimitsOfShape_linearFunctors_part (hN : IsPresentablyLeftTensored.{w} p s)
    (hM : IsLeftTensored p r) (hP : IsPushforwardClosed (r ≫ p) P) {L : SSet.{u}}
    (hL : ∀ n, Small.{w} (L.obj n)) :
    HasColimitsOfShape L (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
      (fun _ => True) : SSet.{u}) := fun d => by
  obtain ⟨_, hpres⟩ := hN.2.1
  have := quasicategory_nDelta_one.{u}
  obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_linearFunctors (p := p) (r' := s)
    (r := (InfinityCat.fullSubcomplex M.obj P).ι ≫ r) hN.1 (hpres.hasColimitsOfShape hL)
    (fun T hT a => (preservesSmallColimits_iff _).1 ((hN.2.2 T hT).2 a) L hL)
    (fun e he => hM.isCoCartesianEdge_map _
      ((isLinearFunctor_fullSubcomplex_ι hM.isCoCartesianFibration hP).2 e he)) d
  exact ⟨h, x, h₀, hh⟩

/-- The colimit-preserving linear endofunctors that carry a full part into itself. -/
def keepsPart (p : A ⟶ NDelta.{u} 1) (r : M.obj ⟶ A) (P : Set (M.obj _⦋0⦌)) (H : M.obj ⟶ M.obj) :
    Prop :=
  (∃ h : IsLinearFunctor p r r H, SSet.PreservesSmallColimits.{w} h.underlying) ∧
    ∀ a ∈ P, H.app _ a ∈ P

variable (p r P) in
/-- These functors, as a full part of the colimit-preserving linear endofunctors. -/
noncomputable def keepsPartInclusion :
    (linearFunctorsOn p r r (keepsPart.{w} p r P) : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) :=
  Subcomplex.homOfLE (inf_le_inf_left _ fun _ _ h f => (h f).1)

/-- The inclusion is full. -/
theorem isFullInclusion_keepsPartInclusion : IsFullInclusion (keepsPartInclusion.{w} p r P) :=
  isFullInclusion_linearFunctorsOn (R' := fun H =>
    ∃ h : IsLinearFunctor p r r H, SSet.PreservesSmallColimits.{w} h.underlying)
    (inf_le_inf_left _ fun _ _ h f => (h f).1)

/-- The linear functors out of a part that are restrictions of compact colimit-preserving ones. -/
def compactRestrictions (s : N ⟶ A) (hr : IsCoCartesianFibration (r ≫ p))
    (hP : IsPushforwardClosed (r ≫ p) P) :
    Set ((linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
      (fun _ => True) : SSet.{u}) _⦋0⦌) :=
  valuesOn (partRestriction.{w} (s := s) hr hP) {H | SSet.IsCardinalCompact.{w} ℵ₀ H}

/-- The linear endofunctors whose restriction, followed by a functor that is defined on the part
only, comes from a compact functor, are closed under finite colimits. -/
theorem exists_mem_valuesOn_of_isColimitCocone
    (hM : IsPresentablyLeftTensored.{w} p r) (hN : IsPresentablyLeftTensored.{w} p s)
    (hP : IsPushforwardClosed (r ≫ p) P)
    (hPc : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      m.1 ∈ P ↔ SSet.IsCardinalCompact.{w} ℵ₀ m)
    (hPH : ∀ {H : M.obj ⟶ M.obj} (hH : IsLinearFunctor p r r H),
      (∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, m.1 ∈ P → (hH.underlying.app _ m).1 ∈ P) →
        ∀ a ∈ P, H.app _ a ∈ P)
    {T : (linearFunctorsOn p r r (keepsPart.{w} p r P) : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
        ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) (fun _ => True) : SSet.{u})}
    (hT : T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex M.obj P).ι =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app M.obj)
    [Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u})]
    (hρ : InfinityCat.IsFullyFaithful
      (partRestriction.{w} (s := s) hM.1.isCoCartesianFibration hP))
    {K : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶ N}
    (hK : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s K)
    {L : SSet.{u}} [L.Finite] (hKL : PreservesColimitsOfShape L hK.underlying)
    {h : L ⊗ Δ[1] ⟶ (cocontinuousLinearFunctors.{w} p r r : SSet.{u})}
    {x : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) _⦋0⦌} (hx : IsColimitCocone h x)
    {T' : (linearFunctorsOn p r r (keepsPart.{w} p r P) : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
        (fun _ => True) : SSet.{u})}
    (hT' : T' = T ≫ linearPostcomposition hK fun _ _ _ => trivial)
    (hQ : ∀ k, ∃ H', (keepsPartInclusion.{w} p r P).app _ H' = (ι₀ ≫ h).app _ k ∧
      T'.app _ H' ∈ compactRestrictions.{w} s hM.1.isCoCartesianFibration hP) :
    ∃ H', (keepsPartInclusion.{w} p r P).app _ H' = x ∧
      T'.app _ H' ∈ compactRestrictions.{w} s hM.1.isCoCartesianFibration hP := by
  have := hM.1.innerFibration
  have := hN.1.innerFibration
  have hM₀ := hM.1.isCoCartesianFibration
  have hL : ∀ n, Small.{w} (L.obj n) := fun n => inferInstance
  have hκ := Cardinal.isRegular_aleph0.{w}
  have hLc := hasCardinalLT_nonDegenerate_of_finite (X := L) hκ
  have hJ := isFullInclusion_keepsPartInclusion.{w} (p := p) (r := r) (P := P)
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := r) fun H =>
      ∃ h : IsLinearFunctor p r r H, SSet.PreservesSmallColimits.{w} h.underlying
  obtain ⟨_, -⟩ := hM.2.1
  have hval := fun m => (preservesSmallColimits_iff _).1
    (preservesSmallColimits_underlying_evalAt hM.1 hM m) L hL h x hx
  choose H' hH' hIm using hQ
  obtain ⟨K₁, hK₁, hK₁c, rfl⟩ := exists_cocontinuousVertex_eq x
  have hKP : ∀ a ∈ P, K₁.app _ a ∈ P := hPH hK₁ fun m hm => by
    refine (hPc _).2 ?_
    have h₁ := (hval m).isCardinalCompact hκ hLc fun j => ?_
    · rwa [evalAt_cocontinuousVertex] at h₁
    · obtain ⟨F, hF, ⟨⟨_, hFc⟩, hFP⟩, hFj⟩ := exists_linearVertex_eq (H' j)
      have h₂ : (ι₀ ≫ h).app _ j = cocontinuousVertex hF hFc := by
        rw [← hH' j, hFj]
        rfl
      have h₃ : (ι₀ ≫ h ≫ cocontinuousLinearFunctorsUnderlying.{w} p r r ≫
          SSet.evalAt (tensoredUnderlying p r : SSet.{u}) m).app _ j = hF.underlying.app _ m :=
        (congrArg ((cocontinuousLinearFunctorsUnderlying.{w} p r r ≫
          SSet.evalAt (tensoredUnderlying p r : SSet.{u}) m).app _) h₂).trans
            (evalAt_cocontinuousVertex hF hFc m)
      rw [h₃]
      exact (hPc _).1 (hFP _ hm)
  let x' : (linearFunctorsOn p r r (keepsPart.{w} p r P) : SSet.{u}) _⦋0⦌ :=
    linearVertex hK₁ ⟨⟨hK₁, hK₁c⟩, hKP⟩
  have hx' : (keepsPartInclusion.{w} p r P).app _ x' = cocontinuousVertex hK₁ hK₁c := rfl
  refine ⟨x', hx', ?_⟩
  obtain ⟨h', hh'⟩ := hJ.exists_lift h fun z => by
    obtain ⟨k, t⟩ := z
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match b with
    | 0 => exact ⟨H' k, hH' k⟩
    | 1 =>
      refine ⟨x', hx'.trans ?_⟩
      exact ((congrArg (fun φ : L ⟶ _ => φ.app _ k) hx.1).trans (SSet.const_app_vertex _ k)).symm
  have hx₁ : ι₁ ≫ h' = SSet.const x' := by
    have := hJ.mono
    rw [← cancel_mono (keepsPartInclusion.{w} p r P), Category.assoc, hh', hx.1, SSet.const_comp]
    rfl
  have e : linearFunctorsUnderlying p r r (keepsPart.{w} p r P) =
      keepsPartInclusion.{w} p r P ≫ cocontinuousLinearFunctorsUnderlying.{w} p r r :=
    MonoidalClosed.uncurry_injective rfl
  have hcol : IsColimitCocone (h' ≫ T') (T'.app _ x') := by
    subst hT'
    refine isColimitCocone_restrictedFunctors_comp hN hM.1 hM₀ hP hP hT hK hL hKL hx₁ fun m => ?_
    rw [e, Category.assoc, reassoc_of% hh']
    exact hval m
  have hXL : HasColimitsOfShape L (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) := fun d => by
    obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_cocontinuousLinearFunctors hM.1 hN hL d
    exact ⟨h, x, h₀, hh⟩
  refine mem_valuesOn_of_isColimitCocone hρ hXL
    (preservesSmallColimits_partRestriction hM.1 hN hP hL)
    (hasColimitsOfShape_linearFunctors_part hN hM.1 hP hL)
    (fun h x hh hk => hh.isCardinalCompact hκ hLc hk) hcol fun k => ?_
  have hk : (ι₀ ≫ h').app _ k = H' k := hJ.app_injective
    ((congrArg (fun φ => (ι₀ ≫ φ).app _ k) hh').trans (hH' k).symm)
  have hk' : (ι₀ ≫ h' ≫ T').app _ k = T'.app _ (H' k) := congrArg (T'.app _) hk
  rw [hk']
  exact hIm k

/-- The linear endofunctors whose restriction, followed by a functor that is defined on the part
only, comes from a compact functor, are closed under retracts. -/
theorem exists_mem_valuesOn_of_retract
    (hM : IsPresentablyLeftTensored.{w} p r) [InnerFibration s]
    (hP : IsPushforwardClosed (r ≫ p) P)
    (hPc : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      m.1 ∈ P ↔ SSet.IsCardinalCompact.{w} ℵ₀ m)
    (hPH : ∀ {H : M.obj ⟶ M.obj} (hH : IsLinearFunctor p r r H),
      (∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, m.1 ∈ P → (hH.underlying.app _ m).1 ∈ P) →
        ∀ a ∈ P, H.app _ a ∈ P)
    [Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u})]
    (hρ : InfinityCat.IsFullyFaithful
      (partRestriction.{w} (s := s) hM.1.isCoCartesianFibration hP))
    [IsIdempotentComplete (hoFunctor.obj (cocontinuousLinearFunctors.{w} p r s : SSet.{u}))]
    {T' : (linearFunctorsOn p r r (keepsPart.{w} p r P) : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) s
        (fun _ => True) : SSet.{u})}
    {x y : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) _⦋0⦌}
    (ret : Retract (hoObj y) (hoObj x))
    (hx : ∃ H', (keepsPartInclusion.{w} p r P).app _ H' = x ∧
      T'.app _ H' ∈ compactRestrictions.{w} s hM.1.isCoCartesianFibration hP) :
    ∃ H', (keepsPartInclusion.{w} p r P).app _ H' = y ∧
      T'.app _ H' ∈ compactRestrictions.{w} s hM.1.isCoCartesianFibration hP := by
  have := hM.1.innerFibration
  have hM₀ := hM.1.isCoCartesianFibration
  have hJ := isFullInclusion_keepsPartInclusion.{w} (p := p) (r := r) (P := P)
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := r) fun H =>
      ∃ h : IsLinearFunctor p r r H, SSet.PreservesSmallColimits.{w} h.underlying
  obtain ⟨_, -⟩ := hM.2.1
  obtain ⟨x', rfl, hIm⟩ := hx
  obtain ⟨F, hF, ⟨⟨_, hFc⟩, hFP⟩, rfl⟩ := exists_linearVertex_eq x'
  obtain ⟨K₁, hK₁, hK₁c, rfl⟩ := exists_cocontinuousVertex_eq y
  have hKP : ∀ a ∈ P, K₁.app _ a ∈ P := hPH hK₁ fun m hm => by
    let E := cocontinuousLinearFunctorsUnderlying.{w} p r r ≫
      SSet.evalAt (tensoredUnderlying p r : SSet.{u}) m
    have hE₁ : E.app _ (cocontinuousVertex hK₁ hK₁c) = hK₁.underlying.app _ m :=
      evalAt_cocontinuousVertex hK₁ hK₁c m
    have hE₂ : E.app _ (cocontinuousVertex hF hFc) = hF.underlying.app _ m :=
      evalAt_cocontinuousVertex hF hFc m
    have h₁ : SSet.IsCardinalCompact.{w} ℵ₀ (E.app _ (cocontinuousVertex hF hFc)) := by
      rw [hE₂]
      exact (hPc _).1 (hFP _ hm)
    have r₁ : Retract (hoObj (E.app _ (cocontinuousVertex hK₁ hK₁c)))
      (hoObj (E.app _ (cocontinuousVertex hF hFc))) := ret.map (hoFunctor.map E).toFunctor
    refine (hPc _).2 ?_
    rw [← hE₁]
    exact isCardinalCompact_of_retract r₁ h₁
  refine ⟨linearVertex hK₁ ⟨⟨hK₁, hK₁c⟩, hKP⟩, rfl, ?_⟩
  obtain ⟨ret'⟩ := nonempty_retract_of_isFullyFaithful
    (isFullyFaithful_iff_isHomEquivalence.2 hJ.isHomEquivalence)
    (x' := linearVertex hK₁ ⟨⟨hK₁, hK₁c⟩, hKP⟩) ret
  exact mem_valuesOn_of_retract hρ (fun r hx => isCardinalCompact_of_retract r hx)
    (ret'.map (hoFunctor.map T').toFunctor) hIm

end FurtherTheorems.IntegralTransforms
