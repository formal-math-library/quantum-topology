import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Equivalence

/-!
# Retracting triples to one operation

Over one operation a triple of a point, an arrow and an incidence over the tuples of the operations
gives one over the tuples of this operation: the arrow with the same algebras, and the same point of
the curve over its end.  This retracts the triples over the operation, and put back it is the triple
clamped at `0`.

## Main definitions and results

* `FurtherNotions.TuplesAt`: a prestack that presents the tuples over one operation.
* `FurtherNotions.TuplesAt.retractTriples`, with `fixedTriplesMap_retractTriples`,
  `retractTriples_fixedTriplesMap` and `retractTriples_natural`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory.RanTuples
open scoped MonoidalCategory

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- An animated algebra with a fixed operation. -/
abbrev atOperation (ρ : FactorisationOperation.{u + 1}) :
    animatedAlgebras k ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  CartesianMonoidalCategory.lift (SSet.const (ComposableArrows.mk₀ ρ)) (𝟙 _)

/-- A prestack with incidences over it that presents the tuples over one operation. -/
structure TuplesAt (ρ : FactorisationOperation.{u + 1}) where
  /-- The prestack of tuples. -/
  tuples : Prestack k
  /-- The incidences. -/
  incidence : Over tuples.points
  /-- Its tuples as tuples over the operations. -/
  toTuples : tuples.points ⟶ (operationTuples X).left
  /-- Its incidences as incidences over the operations. -/
  toIncidence : incidence.left ⟶ (operationIncidence X).left
  isPullback_toTuples : IsPullback toTuples tuples.proj (operationTuples X).hom (atOperation ρ)
  isPullback_toIncidence :
    IsPullback toIncidence incidence.hom (operationIncidence X).hom toTuples

namespace TuplesAt

variable {X} {ρ : FactorisationOperation.{u + 1}} (T : TuplesAt X ρ)

/-- The tuples over one operation are a discrete left fibration over the animated algebras. -/
theorem isDiscreteLeftFibration_proj : IsDiscreteLeftFibration T.tuples.proj :=
  (isDiscreteLeftFibration_operationTuples X).of_isPullback T.isPullback_toTuples

/-- The tuples keep the algebra. -/
theorem toTuples_toAlgebras :
    T.toTuples ≫ operationTuples.toAlgebras X = T.tuples.proj := by
  rw [← Category.assoc, T.isPullback_toTuples.w, Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- The operation of the tuples is constant. -/
theorem toTuples_fst :
    T.toTuples ≫ (operationTuples X).hom ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (ComposableArrows.mk₀ ρ) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _) T.isPullback_toTuples.w).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))

/-- The incidences as a map over the tuples of the operations. -/
def incidenceMap : (Over.map T.toTuples).obj T.incidence ⟶ operationIncidence X :=
  Over.homMk T.toIncidence T.isPullback_toIncidence.w

variable {K K' : SSet.{u + 1}} (σ : K ⟶ T.tuples.points)

/-- The triples over the tuples of the operation. -/
abbrev FixedTriples : SSet.{u + 1} :=
  pullback (pullback.snd σ (arrowSource T.tuples.points) ≫ arrowTarget T.tuples.points)
    T.incidence.hom

/-- They are triples over the operations. -/
abbrev fixedTriplesMap : T.FixedTriples σ ⟶ Triples X (σ ≫ T.toTuples) :=
  mappingFibration.triplesAlong T.toTuples T.incidenceMap σ _ rfl

/-- The arrow over the tuples of the operation with the algebras of an arrow. -/
def retractArrow :
    Triples X (σ ≫ T.toTuples) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj T.tuples.points :=
  pullback.lift (triplePoint X _ ≫ σ)
      (tripleArrow X _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X))
      (by
        simp only [Category.assoc]
        rw [mappingFibration.map_arrowSource, ← pullback.condition_assoc, Category.assoc,
          T.toTuples_toAlgebras]) ≫
    T.isDiscreteLeftFibration_proj.arrowsLift

/-- The retracted arrow starts at the point of the triple. -/
theorem retractArrow_source :
    T.retractArrow σ ≫ arrowSource _ = triplePoint X _ ≫ σ := by
  rw [retractArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_source, pullback.lift_fst]

/-- The retracted arrow has the same algebras as the arrow of the triple. -/
theorem retractArrow_proj :
    T.retractArrow σ ≫ (ihom (Δ[1] : SSet.{u + 1})).map T.tuples.proj =
      tripleArrow X (σ ≫ T.toTuples) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X) := by
  rw [retractArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_map, pullback.lift_snd]

/-- The operation at the start of the arrow of a triple is the fixed one. -/
theorem tripleBaseArrow_toTuples_fst :
    tripleBaseArrow X (σ ≫ T.toTuples) ≫ arrowSource _ ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (ComposableArrows.mk₀ ρ) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (tripleBaseArrow_source X _)).trans ?_)
  simp only [Category.assoc]
  rw [T.toTuples_fst]
  rfl

/-- It is the arrow clamped at `0`. -/
theorem retractArrow_toTuples :
    T.retractArrow σ ≫ (ihom (Δ[1] : SSet.{u + 1})).map T.toTuples =
      clampedArrow X (σ ≫ T.toTuples) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine (isDiscreteLeftFibration_operationTuples X).arrows_hom_ext ?_ ?_
  · rw [Category.assoc, mappingFibration.map_arrowSource, reassoc_of% T.retractArrow_source σ,
      clampedArrow_source]
    rfl
  refine arrows_prod_ext ?_ ?_
  · simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, T.toTuples_fst]
    refine (map_const_eq _ _).trans ?_
    rw [Functor.map_comp, reassoc_of% clampedArrow_map X (σ ≫ T.toTuples)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))]
    simp only [SSet.comp_const]
    rw [clampArrow_zero_fst]
    exact (congrArg (· ≫ constantArrows _) (T.tripleBaseArrow_toTuples_fst σ).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  · simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, T.toTuples_toAlgebras, T.retractArrow_proj,
      clampedArrow_toAlgebras]

/-- The incidence over the end of the retracted arrow. -/
def retractEnd : Triples X (σ ≫ T.toTuples) ⟶ T.incidence.left :=
  T.isPullback_toIncidence.lift
    (clampedEnd X (σ ≫ T.toTuples) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (T.retractArrow σ ≫ arrowTarget _)
    (by
      rw [clampedEnd_hom, Category.assoc, ← retractArrow_toTuples, Category.assoc,
        mappingFibration.map_arrowTarget])

/-- The triples over the operations out of a tuple of the operation as triples over the latter. -/
def retractTriples : Triples X (σ ≫ T.toTuples) ⟶ T.FixedTriples σ :=
  pullback.lift
    (pullback.lift (triplePoint X _) (T.retractArrow σ) (T.retractArrow_source σ).symm)
    (T.retractEnd σ)
    (by rw [pullback.lift_snd_assoc, retractEnd, IsPullback.lift_snd])

/-- A triple over the operation keeps its point as a triple over the operations. -/
theorem fixedTriplesMap_point :
    T.fixedTriplesMap σ ≫ triplePoint X (σ ≫ T.toTuples) =
      pullback.fst _ _ ≫ pullback.fst σ _ := by
  simp only [mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_fst]

/-- The arrow of a triple over the operation is carried to the tuples over the operations. -/
theorem fixedTriplesMap_arrow :
    T.fixedTriplesMap σ ≫ tripleArrow X (σ ≫ T.toTuples) =
      pullback.fst _ _ ≫ pullback.snd σ _ ≫
        (ihom (Δ[1] : SSet.{u + 1})).map T.toTuples := by
  simp only [mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_snd]

/-- The incidence of a triple over the operation is carried to the incidences over the operations.
-/
theorem fixedTriplesMap_end :
    T.fixedTriplesMap σ ≫ tripleEnd X (σ ≫ T.toTuples) = pullback.snd _ _ ≫ T.toIncidence :=
  pullback.lift_snd _ _ _

/-- The incidence of a retracted triple is the one over the end of the retracted arrow. -/
theorem retractTriples_end :
    T.retractTriples σ ≫ pullback.snd _ _ = T.retractEnd σ :=
  pullback.lift_snd _ _ _

/-- Retracted and put back a triple is clamped at `0`. -/
theorem retractTriples_fixedTriplesMap :
    T.retractTriples σ ≫ T.fixedTriplesMap σ =
      clampTriples X (σ ≫ T.toTuples) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine triples_hom_ext X _ ?_ ?_ ?_
  · rw [clampTriples_point, Category.assoc, fixedTriplesMap_point, retractTriples,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [clampTriples_arrow, ← retractArrow_toTuples, Category.assoc, fixedTriplesMap_arrow,
      retractTriples, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  · conv_rhs => rw [clampTriples_end,
      ← clampedEnd_point X _ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))]
    rw [Category.assoc, ← Category.assoc (T.fixedTriplesMap σ), fixedTriplesMap_end,
      Category.assoc, ← Category.assoc, retractTriples_end, retractEnd,
      IsPullback.lift_fst_assoc]

/-- A triple over the operation is retracted to itself. -/
theorem fixedTriplesMap_retractTriples :
    T.fixedTriplesMap σ ≫ T.retractTriples σ = 𝟙 _ := by
  have hp := T.fixedTriplesMap_point σ
  have ha := T.fixedTriplesMap_arrow σ
  have hz := T.fixedTriplesMap_end σ
  have hr : T.fixedTriplesMap σ ≫ T.retractArrow σ = pullback.fst _ _ ≫ pullback.snd σ _ := by
    refine T.isDiscreteLeftFibration_proj.arrows_hom_ext ?_ ?_
    · rw [Category.assoc, retractArrow_source, ← Category.assoc, hp, Category.assoc,
        pullback.condition, Category.assoc]
    · rw [Category.assoc, retractArrow_proj, ← Category.assoc, ha]
      simp only [Category.assoc]
      rw [← Functor.map_comp, T.toTuples_toAlgebras]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [retractTriples, Category.assoc, pullback.lift_fst, Category.id_comp]
    exact hp
  · simp only [retractTriples, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
      Category.id_comp]
    exact hr
  · rw [Category.assoc, retractTriples, pullback.lift_snd, Category.id_comp]
    have h₂ : (T.fixedTriplesMap σ ≫ T.retractEnd σ) ≫ T.incidence.hom =
        pullback.snd _ _ ≫ T.incidence.hom := by
      rw [Category.assoc, retractEnd, IsPullback.lift_snd, reassoc_of% hr]
      rw [← pullback.condition]
    refine T.isPullback_toIncidence.hom_ext (incidences_hom_ext ?_ ?_) h₂
    · simp only [Category.assoc]
      rw [T.isPullback_toIncidence.w]
      simpa only [Category.assoc] using h₂ =≫ T.toTuples
    · rw [Category.assoc, Category.assoc, retractEnd, IsPullback.lift_fst_assoc, clampedEnd_point,
        ← Category.assoc, hz, Category.assoc]

/-- Retraction is natural. -/
theorem retractTriples_natural (t : K' ⟶ K) :
    triplesMap (operationIncidence X) t (σ ≫ T.toTuples) ≫ T.retractTriples σ =
      T.retractTriples (t ≫ σ) ≫ triplesMap T.incidence t σ := by
  have : Mono (T.fixedTriplesMap σ) :=
    mono_of_mono_fac (T.fixedTriplesMap_retractTriples σ)
  refine (cancel_mono (T.fixedTriplesMap σ)).1 ?_
  have e₁ := T.retractTriples_fixedTriplesMap σ
  have e₂ := T.retractTriples_fixedTriplesMap (t ≫ σ)
  have e₃ := clampTriples_natural X (σ ≫ T.toTuples)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) t
  have e₄ := mappingFibration.triplesAlong_natural T.toTuples T.incidenceMap t σ
    (σ ≫ T.toTuples) rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (e₃.trans ?_))
  refine (congrArg (· ≫ _) e₂.symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₄.symm).trans (Category.assoc _ _ _).symm)

end TuplesAt

end FurtherNotions

end
