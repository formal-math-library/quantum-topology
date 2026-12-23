import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Triples

/-!
# Retracting triples to the power

Over the identity operation of a whole colour a triple of a point, an arrow and an incidence over
the tuples of the operations gives one over `(X^I)_dR`: the arrow with the same algebras and the
same point of the curve over its end.  This retracts the triples over the power, and put back it is
the triple clamped at `0`.

## Main results

* `LanglandsTheory.RanTuples.retractTriples`, with `powerTriplesMap_retractTriples`,
  `retractTriples_powerTriplesMap` and `retractTriples_natural`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- A constant map on arrows. -/
theorem map_const_eq {Z S S' : SSet.{u}} (f : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (x : S' _⦋0⦌) :
    f ≫ (ihom (Δ[1] : SSet.{u})).map (SSet.const x : S ⟶ S') =
      (SSet.const x : Z ⟶ S') ≫ constantArrows S' := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, constantArrows, ← MonoidalClosed.curry_natural_left,
    MonoidalClosed.uncurry_curry, SSet.comp_const]
  simp

/-- Arrows of a product with the same parts are equal. -/
theorem arrows_prod_ext {Z P Q : SSet.{u}} {f g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)}
    (h₁ : f ≫ (ihom (Δ[1] : SSet.{u})).map (CartesianMonoidalCategory.fst P Q) =
      g ≫ (ihom (Δ[1] : SSet.{u})).map (CartesianMonoidalCategory.fst P Q))
    (h₂ : f ≫ (ihom (Δ[1] : SSet.{u})).map (CartesianMonoidalCategory.snd P Q) =
      g ≫ (ihom (Δ[1] : SSet.{u})).map (CartesianMonoidalCategory.snd P Q)) : f = g := by
  refine MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [MonoidalClosed.uncurry_natural_right] using congrArg MonoidalClosed.uncurry h₁
  · simpa only [MonoidalClosed.uncurry_natural_right] using congrArg MonoidalClosed.uncurry h₂

theorem isDiscreteLeftFibration_tuplesDeRham :
    IsDiscreteLeftFibration (tuplesDeRham X (Labels n)).proj :=
  isDiscreteLeftFibration_nerveElements _ _

/-- The incidences over the power as a map over the tuples of the operations. -/
def powerIncidenceMap :
    (Over.map (powerSection X n)).obj (incidenceDeRham X (Labels n)) ⟶ operationIncidence X :=
  Over.homMk (powerIncidenceSection X n) (powerIncidenceSection_comm X n)

variable {K K' : SSet.{u + 1}} (σ : K ⟶ (tuplesDeRham X (Labels n)).points)

/-- The triples over the power. -/
abbrev PowerTriples : SSet.{u + 1} :=
  pullback (pullback.snd σ (arrowSource (tuplesDeRham X (Labels n)).points) ≫
    arrowTarget (tuplesDeRham X (Labels n)).points) (incidenceDeRham X (Labels n)).hom

/-- The triples over the power among those over the operations. -/
abbrev powerTriplesMap : PowerTriples X n σ ⟶ Triples X (σ ≫ powerSection X n) :=
  mappingFibration.triplesAlong (powerSection X n) (powerIncidenceMap X n) σ _ rfl

/-- The operation of a tuple of the power is the identity of the whole colour. -/
theorem powerSection_fst :
    powerSection X n ≫ (operationTuples X).hom ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (ComposableArrows.mk₀ (wholeOperation n)) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (isPullback_powerSection X n).w).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))

/-- The arrow in the power with the algebras of an arrow. -/
def retractArrow : Triples X (σ ≫ powerSection X n) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (tuplesDeRham X (Labels n)).points :=
  pullback.lift (triplePoint X _ ≫ σ)
      (tripleArrow X _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X))
      (by
        simp only [Category.assoc]
        rw [mappingFibration.map_arrowSource, ← pullback.condition_assoc, Category.assoc,
          powerSection_toAlgebras]) ≫
    (isDiscreteLeftFibration_tuplesDeRham X n).arrowsLift

theorem retractArrow_source :
    retractArrow X n σ ≫ arrowSource _ = triplePoint X _ ≫ σ := by
  rw [retractArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_source, pullback.lift_fst]

theorem retractArrow_proj :
    retractArrow X n σ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (tuplesDeRham X (Labels n)).proj =
      tripleArrow X (σ ≫ powerSection X n) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X) := by
  rw [retractArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_map, pullback.lift_snd]

theorem tripleBaseArrow_powerSection_fst :
    tripleBaseArrow X (σ ≫ powerSection X n) ≫ arrowSource _ ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (ComposableArrows.mk₀ (wholeOperation n)) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (tripleBaseArrow_source X _)).trans ?_)
  simp only [Category.assoc]
  rw [powerSection_fst]
  rfl

/-- It is the arrow clamped at `0`. -/
theorem retractArrow_section :
    retractArrow X n σ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (powerSection X n) =
      clampedArrow X (σ ≫ powerSection X n) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine (isDiscreteLeftFibration_operationTuples X).arrows_hom_ext ?_ ?_
  · rw [Category.assoc, mappingFibration.map_arrowSource, reassoc_of% retractArrow_source X n σ,
      clampedArrow_source]
    rfl
  refine arrows_prod_ext ?_ ?_
  · simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, powerSection_fst]
    refine (map_const_eq _ _).trans ?_
    rw [Functor.map_comp, reassoc_of% clampedArrow_map X (σ ≫ powerSection X n)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))]
    simp only [SSet.comp_const]
    rw [clampArrow_zero_fst]
    exact (congrArg (· ≫ constantArrows _) (tripleBaseArrow_powerSection_fst X n σ).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  · simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, powerSection_toAlgebras, retractArrow_proj,
      clampedArrow_toAlgebras]

/-- The incidence over the end of the retracted arrow. -/
def retractEnd : Triples X (σ ≫ powerSection X n) ⟶ (incidenceDeRham X (Labels n)).left :=
  (isPullback_powerIncidenceSection X n).lift
    (clampedEnd X (σ ≫ powerSection X n) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (retractArrow X n σ ≫ arrowTarget _)
    (by
      rw [clampedEnd_hom, Category.assoc, ← retractArrow_section, Category.assoc,
        mappingFibration.map_arrowTarget])

/-- The triples over the operations out of a point of the power as triples over the power. -/
def retractTriples : Triples X (σ ≫ powerSection X n) ⟶ PowerTriples X n σ :=
  pullback.lift
    (pullback.lift (triplePoint X _) (retractArrow X n σ) (retractArrow_source X n σ).symm)
    (retractEnd X n σ)
    (by rw [pullback.lift_snd_assoc, retractEnd, IsPullback.lift_snd])

theorem powerTriplesMap_point :
    powerTriplesMap X n σ ≫ triplePoint X (σ ≫ powerSection X n) =
      pullback.fst _ _ ≫ pullback.fst σ _ := by
  simp only [mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_fst]

theorem powerTriplesMap_arrow :
    powerTriplesMap X n σ ≫ tripleArrow X (σ ≫ powerSection X n) =
      pullback.fst _ _ ≫ pullback.snd σ _ ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (powerSection X n) := by
  simp only [mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_snd]

theorem powerTriplesMap_end :
    powerTriplesMap X n σ ≫ tripleEnd X (σ ≫ powerSection X n) =
      pullback.snd _ _ ≫ powerIncidenceSection X n :=
  pullback.lift_snd _ _ _

theorem retractTriples_end :
    retractTriples X n σ ≫ pullback.snd _ _ = retractEnd X n σ :=
  pullback.lift_snd _ _ _

/-- Retracted and put back a triple is clamped at `0`. -/
theorem retractTriples_powerTriplesMap :
    retractTriples X n σ ≫ powerTriplesMap X n σ =
      clampTriples X (σ ≫ powerSection X n) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine triples_hom_ext X _ ?_ ?_ ?_
  · rw [clampTriples_point, Category.assoc, powerTriplesMap_point, retractTriples,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [clampTriples_arrow, ← retractArrow_section, Category.assoc, powerTriplesMap_arrow,
      retractTriples, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  · conv_rhs => rw [clampTriples_end,
      ← clampedEnd_point X _ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))]
    rw [Category.assoc, ← Category.assoc (powerTriplesMap X n σ), powerTriplesMap_end,
      Category.assoc, ← Category.assoc, retractTriples_end, retractEnd,
      IsPullback.lift_fst_assoc]

/-- A triple over the power is retracted to itself. -/
theorem powerTriplesMap_retractTriples :
    powerTriplesMap X n σ ≫ retractTriples X n σ = 𝟙 _ := by
  have hp := powerTriplesMap_point X n σ
  have ha := powerTriplesMap_arrow X n σ
  have hz := powerTriplesMap_end X n σ
  have hr : powerTriplesMap X n σ ≫ retractArrow X n σ =
      pullback.fst _ _ ≫ pullback.snd σ _ := by
    refine (isDiscreteLeftFibration_tuplesDeRham X n).arrows_hom_ext ?_ ?_
    · rw [Category.assoc, retractArrow_source, ← Category.assoc, hp, Category.assoc,
        pullback.condition, Category.assoc]
    · rw [Category.assoc, retractArrow_proj, ← Category.assoc, ha]
      simp only [Category.assoc]
      rw [← Functor.map_comp, powerSection_toAlgebras]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [retractTriples, Category.assoc, pullback.lift_fst, Category.id_comp]
    exact hp
  · simp only [retractTriples, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
      Category.id_comp]
    exact hr
  · rw [Category.assoc, retractTriples, pullback.lift_snd, Category.id_comp]
    have h₂ : (powerTriplesMap X n σ ≫ retractEnd X n σ) ≫ (incidenceDeRham X (Labels n)).hom =
        pullback.snd _ _ ≫ (incidenceDeRham X (Labels n)).hom := by
      rw [Category.assoc, retractEnd, IsPullback.lift_snd, reassoc_of% hr]
      rw [← pullback.condition]
    refine (isPullback_powerIncidenceSection X n).hom_ext (incidences_hom_ext ?_ ?_) h₂
    · simp only [Category.assoc]
      rw [powerIncidenceSection_comm]
      simpa only [Category.assoc] using h₂ =≫ powerSection X n
    · rw [Category.assoc, Category.assoc, retractEnd, IsPullback.lift_fst_assoc, clampedEnd_point,
        ← Category.assoc, hz, Category.assoc]

/-- Retraction is natural. -/
theorem retractTriples_natural (t : K' ⟶ K) :
    triplesMap (operationIncidence X) t (σ ≫ powerSection X n) ≫ retractTriples X n σ =
      retractTriples X n (t ≫ σ) ≫ triplesMap (incidenceDeRham X (Labels n)) t σ := by
  have : Mono (powerTriplesMap X n σ) :=
    mono_of_mono_fac (powerTriplesMap_retractTriples X n σ)
  refine (cancel_mono (powerTriplesMap X n σ)).1 ?_
  have e₁ := retractTriples_powerTriplesMap X n σ
  have e₂ := retractTriples_powerTriplesMap X n (t ≫ σ)
  have e₃ := clampTriples_natural X (σ ≫ powerSection X n)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) t
  have e₄ := mappingFibration.triplesAlong_natural (powerSection X n) (powerIncidenceMap X n) t σ
    (σ ≫ powerSection X n) rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (e₃.trans ?_))
  refine (congrArg (· ≫ _) e₂.symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₄.symm).trans (Category.assoc _ _ _).symm)

end LanglandsTheory.RanTuples

end
