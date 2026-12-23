import Canon.Lemmas.InfinityCat.MappingBaseChange
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Clamp
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Pairs

/-!
# Clamping the triples of a point, an arrow and an incidence

A point of a family of tuples over the operations, an arrow out of it and an incidence over the end
give, for a point `e` of the interval, the arrow with the same algebras whose operation runs only
up to `e`, and the same point of the curve over its end.  This is again an incidence, as an
operation sees all the labels that a part of it sees.

## Main results

* `LanglandsTheory.RanTuples.clampedArrow`, `LanglandsTheory.RanTuples.clampTriples`: the operation,
  with `clampTriples_one` and `clampTriples_natural`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K K' : SSet.{u + 1}}
  (τ : K ⟶ (operationTuples X).left)

/-- The triples of a point of `K`, an arrow of tuples out of its image and an incidence over the
end. -/
abbrev Triples : SSet.{u + 1} :=
  pullback (pullback.snd τ (arrowSource (operationTuples X).left) ≫
    arrowTarget (operationTuples X).left) (operationIncidence X).hom

/-- The point of a triple. -/
abbrev triplePoint : Triples X τ ⟶ K :=
  pullback.fst _ _ ≫ pullback.fst τ (arrowSource (operationTuples X).left)

/-- The arrow of a triple. -/
abbrev tripleArrow : Triples X τ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left :=
  pullback.fst _ _ ≫ pullback.snd τ (arrowSource (operationTuples X).left)

/-- The incidence of a triple. -/
abbrev tripleEnd : Triples X τ ⟶ (operationIncidence X).left :=
  pullback.snd _ _

/-- The operations and algebras along the arrow of a triple. -/
abbrev tripleBaseArrow : Triples X τ ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
  tripleArrow X τ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples X).hom

theorem tripleBaseArrow_source :
    tripleBaseArrow X τ ≫ arrowSource _ = triplePoint X τ ≫ τ ≫ (operationTuples X).hom := by
  rw [Category.assoc, mappingFibration.map_arrowSource]
  simp only [Category.assoc]
  rw [← pullback.condition_assoc]

theorem isDiscreteLeftFibration_operationTuples :
    IsDiscreteLeftFibration (operationTuples X).hom :=
  isDiscreteLeftFibration_nerveElements _ _

variable (e : K ⟶ (Δ[1] : SSet.{u + 1}))

/-- The arrow of a triple with its operation run only up to `e`. -/
def clampedArrow :
    Triples X τ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left :=
  pullback.lift (triplePoint X τ ≫ τ)
      (clampArrow (triplePoint X τ ≫ e) (tripleBaseArrow X τ))
      (by rw [clampArrow_source, tripleBaseArrow_source, Category.assoc]) ≫
    (isDiscreteLeftFibration_operationTuples X).arrowsLift

theorem clampedArrow_source :
    clampedArrow X τ e ≫ arrowSource _ = triplePoint X τ ≫ τ := by
  rw [clampedArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_source, pullback.lift_fst]

theorem clampedArrow_map :
    clampedArrow X τ e ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples X).hom =
      clampArrow (triplePoint X τ ≫ e) (tripleBaseArrow X τ) := by
  rw [clampedArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_map, pullback.lift_snd]

/-- The clamped arrow has the algebras of the arrow. -/
theorem clampedArrow_toAlgebras :
    clampedArrow X τ e ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X) =
      tripleArrow X τ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples.toAlgebras X) := by
  rw [Functor.map_comp, reassoc_of% clampedArrow_map X τ e, clampArrow_snd]
  simp only [Category.assoc]

/-- The clamped end keeps the algebra. -/
theorem clampedArrow_target_toAlgebras :
    (clampedArrow X τ e ≫ arrowTarget _) ≫ operationTuples.toAlgebras X =
      tripleEnd X τ ≫ (operationIncidence X).hom ≫ operationTuples.toAlgebras X := by
  rw [Category.assoc, ← mappingFibration.map_arrowTarget (operationTuples.toAlgebras X),
    reassoc_of% clampedArrow_toAlgebras X τ e, mappingFibration.map_arrowTarget]
  rw [← pullback.condition_assoc]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

/-- The clamped end with the point of the incidence, as a pair. -/
def clampedPair : Triples X τ ⟶ (pairElements X).left :=
  haveI := isIso_pairToProduct X
  pullback.lift (clampedArrow X τ e ≫ arrowTarget _) (tripleEnd X τ ≫ operationIncidencePoint X)
      (by rw [clampedArrow_target_toAlgebras, Category.assoc, operationIncidencePoint_proj]) ≫
    inv (pairToProduct X)

theorem clampedPair_pairTuple :
    clampedPair X τ e ≫ pairTuple X = clampedArrow X τ e ≫ arrowTarget _ := by
  have := isIso_pairToProduct X
  rw [← show pairToProduct X ≫ pullback.fst _ _ = pairTuple X from pullback.lift_fst _ _ _,
    clampedPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

theorem clampedPair_pairPoint :
    clampedPair X τ e ≫ pairPoint X = tripleEnd X τ ≫ operationIncidencePoint X := by
  have := isIso_pairToProduct X
  rw [← show pairToProduct X ≫ pullback.snd _ _ = pairPoint X from pullback.lift_snd _ _ _,
    clampedPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]

variable {X} in
/-- Maps to pairs with the same tuple and point are equal. -/
theorem pairs_hom_ext {T : SSet.{u + 1}} {f g : T ⟶ (pairElements X).left}
    (h₁ : f ≫ pairTuple X = g ≫ pairTuple X) (h₂ : f ≫ pairPoint X = g ≫ pairPoint X) : f = g := by
  have := isIso_pairToProduct X
  refine (cancel_mono (pairToProduct X)).1 (pullback.hom_ext ?_ ?_)
  · rwa [Category.assoc, Category.assoc, pairToProduct, pullback.lift_fst]
  · rwa [Category.assoc, Category.assoc, pairToProduct, pullback.lift_snd]

/-- The edge of an arrow. -/
abbrev arrowEdge {S : SSet.{u}} (a : SSet.stdSimplex.obj ⦋0⦌ ⟶ (ihom (Δ[1] : SSet.{u})).obj S) :
    SSet.stdSimplex.obj ⦋1⦌ ⟶ S :=
  CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ MonoidalClosed.uncurry a

theorem arrowEdge_natural {S S' : SSet.{u}} (f : S ⟶ S')
    (a : SSet.stdSimplex.obj ⦋0⦌ ⟶ (ihom (Δ[1] : SSet.{u})).obj S) :
    arrowEdge (a ≫ (ihom (Δ[1] : SSet.{u})).map f) = arrowEdge a ≫ f := by
  rw [arrowEdge, MonoidalClosed.uncurry_natural_right, Category.assoc]

theorem vertexOf_arrowEdge {S : SSet.{u}}
    (a : SSet.stdSimplex.obj ⦋0⦌ ⟶ (ihom (Δ[1] : SSet.{u})).obj S) (i : Fin 2) :
    vertexOf (SSet.yonedaEquiv (arrowEdge a)) i =
      SSet.yonedaEquiv (a ≫ SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  refine (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) _).trans
    (congrArg SSet.yonedaEquiv ?_)
  rw [← IsDiscreteLeftFibration.lift_const_uncurry, ← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry a) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact SSet.yonedaEquiv.injective
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- Every vertex of the clamped pairs is incident. -/
theorem incident_clampedPair (v : (Triples X τ) _⦋0⦌) :
    Incident X ((clampedPair X τ e).app _ v) := by
  let v' := SSet.yonedaEquiv.symm v
  have hv : ∀ {Z : SSet.{u + 1}} (f : Triples X τ ⟶ Z), f.app _ v = SSet.yonedaEquiv (v' ≫ f) :=
    fun f => by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hi := incident_incidenceInclusion X ((tripleEnd X τ).app _ v)
  rw [← NatTrans.comp_app_apply] at hi
  obtain ⟨i, hv₁⟩ : ∃ i : Fin 2, v' ≫ triplePoint X τ ≫ e =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :=
    ⟨SSet.stdSimplex.obj₀Equiv ((triplePoint X τ ≫ e).app _ v), SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const,
        Equiv.symm_apply_apply])⟩
  have hm : (v' ≫ clampedArrow X τ e) ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples X).hom =
      clampArrow (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (v' ≫ tripleBaseArrow X τ) := by
    rw [Category.assoc, clampedArrow_map, clampArrow_natural, hv₁]
  have hs : (v' ≫ clampedArrow X τ e) ≫ arrowSource _ = (v' ≫ tripleArrow X τ) ≫ arrowSource _ := by
    simp only [Category.assoc, clampedArrow_source]
    rw [pullback.condition]
  fin_cases i
  · let ε := SSet.yonedaEquiv (arrowEdge (v' ≫ tripleArrow X τ))
    let ε' := SSet.yonedaEquiv (arrowEdge (v' ≫ clampedArrow X τ e))
    refine incident_of_edges X ε ε' ((tripleEnd X τ ≫ incidenceInclusion X).app _ v) _ ?_ ?_ ?_ ?_
      (SSet.yonedaEquiv (v' ≫ triplePoint X τ ≫ τ ≫ (operationTuples X).hom ≫
        CartesianMonoidalCategory.fst _ _)) ?_ ?_ hi
    · rw [vertexOf_arrowEdge, vertexOf_arrowEdge]
      exact congrArg SSet.yonedaEquiv hs
    · rw [vertexOf_arrowEdge, ← NatTrans.comp_app_apply, hv]
      refine congrArg SSet.yonedaEquiv ?_
      rw [Category.assoc, incidenceInclusion_pairTuple, ← pullback.condition]
      simp only [Category.assoc, arrowTarget_eq]
      rfl
    · rw [vertexOf_arrowEdge, ← NatTrans.comp_app_apply, hv, clampedPair_pairTuple]
      exact congrArg SSet.yonedaEquiv (by rw [Category.assoc]; rfl)
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← arrowEdge_natural,
        ← arrowEdge_natural, Category.assoc, clampedArrow_toAlgebras, ← Category.assoc]
    · have h : SSet.yonedaEquiv (arrowEdge (v' ≫ clampedArrow X τ e) ≫ (operationTuples X).hom ≫
          CartesianMonoidalCategory.fst _ _) =
          SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ v' ≫
            triplePoint X τ ≫ τ ≫ (operationTuples X).hom ≫ CartesianMonoidalCategory.fst _ _) := by
        rw [← arrowEdge_natural, Functor.map_comp, ← Category.assoc (v' ≫ clampedArrow X τ e), hm]
        erw [clampArrow_zero_fst]
        rw [arrowEdge, constantArrows, ← MonoidalClosed.curry_natural_left,
          ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          MonoidalClosed.uncurry_curry]
        congr 1
        simp only [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd]
        simp only [Category.assoc]
        rw [reassoc_of% tripleBaseArrow_source X τ]
        refine congrArg (· ≫ _) (SSet.yonedaEquiv.injective
          (SSet.stdSimplex.ext _ _ fun j => Subsingleton.elim (α := Fin 1) _ _))
      exact h.trans (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _).symm
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, clampedPair_pairPoint,
        Category.assoc, incidenceInclusion_pairPoint]
  · have ha : v' ≫ clampedArrow X τ e = v' ≫ tripleArrow X τ :=
      (isDiscreteLeftFibration_operationTuples X).arrows_hom_ext hs
        (hm.trans ((clampArrow_one _).trans (Category.assoc _ _ _).symm))
    have : v' ≫ clampedPair X τ e = v' ≫ tripleEnd X τ ≫ incidenceInclusion X := by
      refine pairs_hom_ext ?_ ?_
      · simp only [Category.assoc]
        rw [clampedPair_pairTuple, reassoc_of% ha, incidenceInclusion_pairTuple,
          ← pullback.condition]
      · simp only [Category.assoc]
        rw [clampedPair_pairPoint, incidenceInclusion_pairPoint]
    rw [hv, this, ← hv]
    exact hi

/-- The incidence of the clamped triples. -/
def clampedEnd : Triples X τ ⟶ (operationIncidence X).left :=
  (exists_incidenceLift (clampedPair X τ e) (incident_clampedPair X τ e)).choose

theorem clampedEnd_inclusion :
    clampedEnd X τ e ≫ incidenceInclusion X = clampedPair X τ e :=
  (exists_incidenceLift (clampedPair X τ e) (incident_clampedPair X τ e)).choose_spec

theorem clampedEnd_hom :
    clampedEnd X τ e ≫ (operationIncidence X).hom = clampedArrow X τ e ≫ arrowTarget _ := by
  rw [← incidenceInclusion_pairTuple, reassoc_of% clampedEnd_inclusion X τ e,
    clampedPair_pairTuple]

theorem clampedEnd_point :
    clampedEnd X τ e ≫ operationIncidencePoint X = tripleEnd X τ ≫ operationIncidencePoint X := by
  rw [← incidenceInclusion_pairPoint, reassoc_of% clampedEnd_inclusion X τ e,
    clampedPair_pairPoint, incidenceInclusion_pairPoint]

variable {X} in
/-- Maps to incidences with the same tuple and point are equal. -/
theorem incidences_hom_ext {T : SSet.{u + 1}} {f g : T ⟶ (operationIncidence X).left}
    (h₁ : f ≫ (operationIncidence X).hom = g ≫ (operationIncidence X).hom)
    (h₂ : f ≫ operationIncidencePoint X = g ≫ operationIncidencePoint X) : f = g := by
  refine (cancel_mono (incidenceInclusion X)).1 (pairs_hom_ext ?_ ?_)
  · rwa [Category.assoc, Category.assoc, incidenceInclusion_pairTuple]
  · rwa [Category.assoc, Category.assoc, incidenceInclusion_pairPoint]

/-- A triple with its arrow run only up to `e`. -/
def clampTriples : Triples X τ ⟶ Triples X τ :=
  pullback.lift
    (pullback.lift (triplePoint X τ) (clampedArrow X τ e) (clampedArrow_source X τ e).symm)
    (clampedEnd X τ e)
    (by rw [pullback.lift_snd_assoc, clampedEnd_hom])

theorem triples_hom_ext {T : SSet.{u + 1}} {f g : T ⟶ Triples X τ}
    (h₁ : f ≫ triplePoint X τ = g ≫ triplePoint X τ)
    (h₂ : f ≫ tripleArrow X τ = g ≫ tripleArrow X τ)
    (h₃ : f ≫ tripleEnd X τ ≫ operationIncidencePoint X =
      g ≫ tripleEnd X τ ≫ operationIncidencePoint X) : f = g := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (incidences_hom_ext ?_ ?_)
  · simpa only [Category.assoc] using h₁
  · simpa only [Category.assoc] using h₂
  · simp only [Category.assoc]
    rw [← pullback.condition]
    have := h₂ =≫ arrowTarget _
    simpa only [Category.assoc] using this
  · simpa only [Category.assoc] using h₃

theorem clampTriples_point : clampTriples X τ e ≫ triplePoint X τ = triplePoint X τ := by
  rw [clampTriples, pullback.lift_fst_assoc, pullback.lift_fst]

theorem clampTriples_arrow : clampTriples X τ e ≫ tripleArrow X τ = clampedArrow X τ e := by
  rw [clampTriples, pullback.lift_fst_assoc, pullback.lift_snd]

theorem clampTriples_end :
    clampTriples X τ e ≫ tripleEnd X τ ≫ operationIncidencePoint X =
      tripleEnd X τ ≫ operationIncidencePoint X := by
  rw [clampTriples, pullback.lift_snd_assoc, clampedEnd_point]

/-- Run up to the end, a triple is itself. -/
theorem clampTriples_one :
    clampTriples X τ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = 𝟙 _ := by
  refine triples_hom_ext X τ (by rw [clampTriples_point, Category.id_comp]) ?_
    (by rw [clampTriples_end, Category.id_comp])
  rw [clampTriples_arrow, Category.id_comp]
  refine (isDiscreteLeftFibration_operationTuples X).arrows_hom_ext ?_ ?_
  · rw [clampedArrow_source]
    simp only [Category.assoc]
    rw [pullback.condition]
  · rw [clampedArrow_map, SSet.comp_const, clampArrow_one]

/-- Clamping is natural in the family of tuples. -/
theorem clampTriples_natural (t : K' ⟶ K) :
    triplesMap (operationIncidence X) t τ ≫ clampTriples X τ e =
      clampTriples X (t ≫ τ) (t ≫ e) ≫
        triplesMap (operationIncidence X) t τ := by
  have hp : triplesMap (operationIncidence X) t τ ≫ triplePoint X τ =
      triplePoint X (t ≫ τ) ≫ t := by
    simp only [triplesMap, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_fst]
  have ha : triplesMap (operationIncidence X) t τ ≫ tripleArrow X τ =
      tripleArrow X (t ≫ τ) := by
    simp only [triplesMap, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd]
  have hz : triplesMap (operationIncidence X) t τ ≫ tripleEnd X τ =
      tripleEnd X (t ≫ τ) :=
    pullback.lift_snd _ _ _
  refine triples_hom_ext X τ ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, clampTriples_point, hp,
      ← Category.assoc (clampTriples _ _ _),
      clampTriples_point]
  · rw [Category.assoc, Category.assoc, clampTriples_arrow, ha, clampTriples_arrow]
    refine (isDiscreteLeftFibration_operationTuples X).arrows_hom_ext ?_ ?_
    · rw [Category.assoc, clampedArrow_source, clampedArrow_source, ← Category.assoc, hp,
        Category.assoc]
    · rw [Category.assoc, clampedArrow_map, clampedArrow_map, clampArrow_natural,
        ← Category.assoc _ (triplePoint X τ), hp, Category.assoc, tripleBaseArrow, tripleBaseArrow,
        ← Category.assoc _ (tripleArrow X τ), ha]
  · rw [Category.assoc, Category.assoc, clampTriples_end, ← Category.assoc, hz,
      clampTriples_end]

end LanglandsTheory.RanTuples

end
