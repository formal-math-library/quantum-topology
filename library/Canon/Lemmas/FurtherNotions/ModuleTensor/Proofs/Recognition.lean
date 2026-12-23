import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.PartialEvaluation
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.FurtherNotions.ModuleTensor.Mate
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.FunctorRestriction

/-!
# Relative tensor products recognised by adjunctions

Let `L ⊣ L'` be an adjunction of left tensored infinity-categories, so of bar constructions with a
fixed first factor, and `F ⊣ U` one of infinity-categories, all four preserving small colimits, the
images of `L` and `F` generating their targets.  If balanced functors `Q₀` and
`Q` are compared by a natural equivalence from `Q₀` followed by `F` to `L` followed by `Q`, with
invertible mate, and `Q₀` is universal among the balanced functors to `E`, then so is `Q`.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16 and Section 4.4.2.

## Main results

* `FurtherNotions.isEquivalence_balancedRestriction_of_mate`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- Generation under the colimits of fewer shapes. -/
theorem generatesUnderColimits_of_imp {D : SSet.{u}} {W W' : SSet.{u} → Prop} {S : Set (D _⦋0⦌)}
    (h : GeneratesUnderColimits W S) (hW : ∀ K, W K → W' K) : GeneratesUnderColimits W' S :=
  fun P hP hcol hinv => h P hP (fun K g x hK => hcol K g x (hW K hK)) hinv

variable {A M E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {N₀ N : SSet.{u}} {l₀ : N₀ ⟶ A}
  {l : N ⟶ A} [Quasicategory E]

/-- **Restriction of balanced functors along a linear functor whose images generate is
conservative.** -/
theorem isConservative_balancedFunctors_barMap (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl₀ : IsLeftTensored p l₀) (hl : IsLeftTensored p l) {L : N₀ ⟶ N}
    (hL : IsLinearFunctor p l₀ l L)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range (hL.underlying.app (op ⦋0⦌))))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {R : (balancedFunctors.{w} p r l E : SSet.{u}) ⟶ (balancedFunctors.{w} p r l₀ E : SSet.{u})}
    (hRι : R ≫ (balancedFunctors.{w} p r l₀ E).ι =
      (balancedFunctors.{w} p r l E).ι ≫ (MonoidalClosed.pre (barMap r L hL.1)).app E) :
    IsConservative R := by
  have := hR.1
  have := hl₀.isCoCartesianFibration.1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l₀ : SSet.{u}) := quasicategory_fibre (l₀ ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre (l ≫ p) _
  have hbar := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration hR hl.isCoCartesianFibration hr
    hl.isCoCartesianEdge_map hl.isIsofibration).1
  obtain ⟨-, -, i, -, hi⟩ := FurtherTheory.isEquivalence_barEnds_of_isLeftTensored hR hl₀
  intro x y e he
  choose n₀ hn₀ using fun n : Set.range (hL.underlying.app (op ⦋0⦌)) => n.2
  refine isInvertibleEdge_balancedFunctors_of_pre hbar
    (FurtherTheory.isEquivalence_barEnds_of_isLeftTensored hR hl) hE hgen
    (s := fun n => (lift (𝟙 _) (SSet.const (n₀ n)) ≫ i) ≫
      fibreMap (barMap r L hL.1) (barMap_barToBase L hL.1) _) (fun n => ?_) e fun n => ?_
  · have h := (hi.comp_left (lift (𝟙 _) (SSet.const (n₀ n)))).comp_right
      (𝟙 (tensoredUnderlying p r : SSet.{u}) ⊗ₘ hL.underlying)
    rw [Category.comp_id, lift_map, const_comp, hn₀, Category.id_comp] at h
    simpa only [Category.assoc, fibreMap_barMap_barEnds hL] using h
  · let ψ : (balancedFunctors.{w} p r l₀ E : SSet.{u}) ⟶ _ :=
      (balancedFunctors.{w} p r l₀ E).ι ≫ (MonoidalClosed.pre
        ((lift (𝟙 _) (SSet.const (n₀ n)) ≫ i) ≫ (fibre _ _).ι)).app E
    have key : (balancedFunctors.{w} p r l E).ι ≫ (MonoidalClosed.pre
        (((lift (𝟙 _) (SSet.const (n₀ n)) ≫ i) ≫ fibreMap (barMap r L hL.1)
          (barMap_barToBase L hL.1) _) ≫ (fibre _ _).ι)).app E = R ≫ ψ := by
      rw [reassoc_of% hRι, Category.assoc, Straightening.fibreMap_ι, ← Category.assoc,
        MonoidalClosed.pre_map, NatTrans.comp_app]
    rw [key]
    exact he.map ψ

/-- The functors that preserve small colimits. -/
theorem functorsWith_preservesSmallColimits (X E : SSet.{u}) :
    functorsWith (fun G : X ⟶ E => SSet.PreservesSmallColimits.{w} G) =
      cocontinuousFunctors.{w} X E :=
  congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun x =>
    ((mem_cocontinuousFunctors_iff x).symm.trans (vertex_mem_fullSubcomplex_iff x)))

variable {T₀ T : SSet.QCat.{u}} {F : T₀ ⟶ T} {U : T ⟶ T₀} (adj : InfinityCat.Adjunction F U)
  [hD₀ : Quasicategory (pullback r l₀)] [hD : Quasicategory (pullback r l)]

/-- **Relative tensor products recognised by adjunctions**: a balanced functor is universal if it is
so after restriction along a linear left adjoint, up to a left adjoint on the values. -/
theorem isEquivalence_balancedRestriction_of_mate (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl₀ : IsLeftTensored p l₀) (hl : IsLeftTensored p l) {L : N₀ ⟶ N} {L' : N ⟶ N₀}
    (hL : IsLinearFunctor p l₀ l L) (hL' : IsLinearFunctor p l l₀ L')
    (hLc : SSet.PreservesSmallColimits.{w} hL.underlying)
    (hLc' : SSet.PreservesSmallColimits.{w} hL'.underlying)
    (hLgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range (hL.underlying.app (op ⦋0⦌))))
    (adjJ : InfinityCat.Adjunction (C := ⟨pullback r l₀, hD₀⟩) (D := ⟨pullback r l, hD⟩)
      (ObjectProperty.homMk (barMap r L hL.1)) (ObjectProperty.homMk (barMap r L' hL'.1)))
    (hFc : SSet.PreservesSmallColimits.{w} F.hom) (hUc : SSet.PreservesSmallColimits.{w} U.hom)
    (hFgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range (F.hom.app (op ⦋0⦌))))
    {Q₀ : pullback r l₀ ⟶ T₀.obj} (hQ₀ : IsBalancedCocontinuous.{w} p r l₀ Q₀)
    {Q : pullback r l ⟶ T.obj} (hQ : IsBalancedCocontinuous.{w} p r l Q)
    {ν : pullback r l₀ ⊗ Δ[1] ⟶ T.obj} (h₀ : ι₀ ≫ ν = Q₀ ≫ F.hom)
    (h₁ : ι₁ ≫ ν = barMap r L hL.1 ≫ Q) (hν : IsInvertibleTransformation ν)
    (hmate : ∀ x, IsIso (mateAt adj adjJ h₀ h₁ x))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (h : InfinityCat.IsEquivalence (balancedRestriction hQ₀ E)) :
    InfinityCat.IsEquivalence (balancedRestriction hQ E) := by
  have := T₀.property
  have := T.property
  have := hR.1
  have := hl₀.isCoCartesianFibration.1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l₀ : SSet.{u}) := quasicategory_fibre (l₀ ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre (l ≫ p) _
  have hbar₀ := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
    hl₀.isDeltaMonoidal.isCoCartesianFibration hR hl₀.isCoCartesianFibration hr
    hl₀.isCoCartesianEdge_map hl₀.isIsofibration).1
  have hbar := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration hR hl.isCoCartesianFibration hr
    hl.isCoCartesianEdge_map hl.isIsofibration).1
  have hends₀ := FurtherTheory.isEquivalence_barEnds_of_isLeftTensored hR hl₀
  have hends := FurtherTheory.isEquivalence_barEnds_of_isLeftTensored hR hl
  have hpush (n) : Small.{w} ((Λ[2, 0] : SSet.{u}).obj n) := inferInstance
  -- restriction along the two left adjoints
  have hJ : ∀ H : pullback r l ⟶ E, IsBalancedCocontinuous.{w} p r l H →
      IsBalancedCocontinuous.{w} p r l₀ (barMap r L hL.1 ≫ H) := fun H hH =>
    hH.comp_barMap hR hr hl₀ hl hL hLc
  have hF : ∀ H : T.obj ⟶ E, SSet.PreservesSmallColimits.{w} H →
      SSet.PreservesSmallColimits.{w} (F.hom ≫ H) := fun H hH =>
    PresentableObj.preservesSmallColimits_comp hFc hH
  let EE : SSet.QCat.{u} := ⟨E, inferInstance⟩
  let J : (⟨pullback r l₀, hD₀⟩ : SSet.QCat.{u}) ⟶ ⟨pullback r l, hD⟩ :=
    ObjectProperty.homMk (barMap r L hL.1)
  have hJS : ∀ g ∈ {g | IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv (pullback r l) E).symm g)},
      (funQCatPre EE J).hom.app _ g ∈
        {g | IsBalancedCocontinuous.{w} p r l₀ ((homVertexEquiv (pullback r l₀) E).symm g)} :=
    fun g hg => by
      have h := hJ _ hg
      rwa [← homVertexEquiv_symm_pre] at h
  obtain ⟨RF, hRF⟩ := exists_restriction (functorsWith_preservesSmallColimits.{w} T₀.obj E)
    (functorsWith_preservesSmallColimits T.obj E) hF
  have hCT : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      HasColimitsOfShape K (cocontinuousFunctors.{w} T.obj E : SSet.{u}) := fun K hK q => by
    revert q
    rw [cocontinuousFunctors_eq_colimitPreserving]
    intro q
    obtain ⟨h, x, hq, hh, -⟩ := exists_isColimitCocone_colimitPreserving (hE K hK) q
    exact ⟨h, x, hq, hh⟩
  have hR' := (preservesSmallColimits_iff _).1
    (preservesSmallColimits_balancedRestriction hbar hE hQ)
  refine isEquivalence_restriction_of_mate (adj := adj) (adjJ := adjJ) (P := Q) (act := Q₀)
    (PM := SSet.PreservesSmallColimits.{w}) (PT := SSet.PreservesSmallColimits.{w})
    (PZ := IsBalancedCocontinuous.{w} p r l₀) (PL := IsBalancedCocontinuous.{w} p r l)
    (CZ := balancedFunctors.{w} p r l₀ E) (CL := balancedFunctors.{w} p r l E)
    (functorsWith_preservesSmallColimits _ _) (functorsWith_preservesSmallColimits _ _) rfl rfl
    hF (fun H hH => PresentableObj.preservesSmallColimits_comp hUc hH) hJ
    (fun H hH => hH.comp_barMap hR hr hl hl₀ hL' hLc')
    (fun H hH => hQ₀.comp hH) (fun H hH => hQ.comp hH) h₀ h₁ hν hmate
    (balancedRestriction_ι hQ₀ E) h
    hRF ?_ (RJ := (fullQCatMap (funQCatPre EE J) hJS).hom)
    (fullQCatMap_ι _ _) ?_ (balancedRestriction_ι hQ E) (hCT _ hpush) (hCT _ small_natNerve)
    (fun d => ?_) (fun d => ?_) (fun d => ?_) (hR' _ hpush) (hR' _ small_natNerve) ?_
  · intro x y e he
    refine hFgen.isConservative_cocontinuous_pre F.hom ?_ e
      (hRF ▸ he.map (cocontinuousFunctors.{w} T₀.obj E).ι)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, Edge.id _, isInvertibleEdge_id _⟩
  · exact isConservative_balancedFunctors_barMap hR hr hl₀ hl hL hLgen hE (fullQCatMap_ι _ _)
  · obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_balancedFunctors hbar hends hE hpush d
    exact ⟨h, x, hd, hh⟩
  · obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_balancedFunctors hbar hends hE
      small_natNerve d
    exact ⟨h, x, hd, hh⟩
  · obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_balancedFunctors hbar₀ hends₀ hE
      small_natNerve d
    exact ⟨h, x, hd, hh⟩
  · exact (@preservesSmallColimits_iff _ _ (fullQCat (funQCat _ EE) _).property
      (fullQCat (funQCat _ EE) _).property _).1
        (preservesSmallColimits_fullQCatMap_balanced (E := EE) hbar hends hE J hJS) _ small_natNerve

end FurtherNotions
