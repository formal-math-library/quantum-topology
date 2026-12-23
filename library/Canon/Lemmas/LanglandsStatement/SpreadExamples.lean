import Canon.LanglandsStatement.RanEvaluation
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.QCohPullback

/-!
# Spread prestacks of the empty prestack and of the point

If `W` has no points and the set of labels is not empty then `W_{X^ι}` has no points, as every
tuple has an incidence at each of its entries; hence neither has `Maps(X_dR, W) × (X^ι)_dR`.  A
prestack without points has at most one quasi-coherent sheaf.  Over the curve `X = Spec k` the
prestack `Maps(X_dR, pt) × (X^ι)_dR` has a point over every animated algebra.

## Main results

* `LanglandsStatement.isEmpty_spreadPrestack_points`
* `LanglandsStatement.isEmpty_localSystemsWithTuples_points`
* `DerivedGeometry.Prestack.subsingleton_QCoh_of_isEmpty`
* `LanglandsStatement.exists_point_localSystemsWithTuples`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u}

/-- A tuple with one of its entries. -/
def tupleEntry (i : ι) : tupleFunctor X ι ⟶ incidenceFunctor X ι where
  app R := ↾fun t => ULift.up ⟨(t.down, t.down i), fun _ => ⟨i, rfl⟩⟩
  naturality R R' f := by
    ext t
    rfl

/-- If the target has no simplices of degree `n` and there is a label, neither has the spread
prestack. -/
theorem isEmpty_spreadPrestack_points (W : Prestack k) {n : SimplexCategoryᵒᵖ}
    (hW : IsEmpty (W.points.obj n)) (i : ι) :
    IsEmpty ((spreadPrestack X W ι).points.obj n) := by
  refine ⟨fun x => hW.false ?_⟩
  let p : MappingSimplex (incidenceDeRham X ι) (targetOverTuples X W ι) n := x
  exact (pullback.fst W.proj (tuplesDeRham X ι).proj).app n
    (mappingFibration.evalSimplex p
      (p.base ≫ (elementsOverMap (animatedAlgebras.reducedPiZero k) (tupleEntry X i)).left) (by
        refine (Category.assoc _ _ _).trans ((congrArg (p.base ≫ ·) ?_).trans (Category.comp_id _))
        exact (congrArg CommaMorphism.left (elementsOverMap_comp _ (tupleEntry X i)
          (incidenceTuple X ι)).symm).trans (congrArg CommaMorphism.left
            (show elementsOverMap (animatedAlgebras.reducedPiZero k)
                (tupleEntry X i ≫ incidenceTuple X ι) = 𝟙 _ from
              (congrArg (elementsOverMap _) (by ext R t; rfl)).trans (elementsOverMap_id _ _)))))

/-- If the target has no simplices of degree `n` and there is a label, neither have the local
systems with tuples. -/
theorem isEmpty_localSystemsWithTuples_points (W : Prestack k) {n : SimplexCategoryᵒᵖ}
    (hW : IsEmpty (W.points.obj n)) (i : ι) :
    IsEmpty ((localSystemsWithTuples X W ι).points.obj n) :=
  ⟨fun x => (isEmpty_spreadPrestack_points X W hW i).false
    ((Prestack.Hom.points (restrictToTuple X W ι)).app n x)⟩

/-- There is a prestack without points. -/
theorem exists_prestack_isEmpty : ∃ W : Prestack k, ∀ d, IsEmpty (W.points.obj d) := by
  refine ⟨⟨Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι, ?_⟩, fun d => ⟨fun x => x.2.elim⟩⟩
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f g} sq => ?_⟩
  have v : (Λ[_, i] : SSet.{u + 1}).obj (op ⦋0⦌) :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, by
      rw [SSet.mem_horn_iff]
      intro h
      obtain ⟨j, hj⟩ := exists_ne i
      have := Set.eq_univ_iff_forall.1 h j
      simp [hj] at this
      exact hj this.symm⟩
  exact (f.app _ v).2.elim

/-- A simplex of a mapping object lies over its base. -/
theorem yonedaEquiv_symm_mappingFibration_hom {S : SSet.{u}} {N W : Over S} {n : SimplexCategory}
    (x : (mappingFibration N W).left.obj (op n)) :
    SSet.yonedaEquiv.symm x ≫ (mappingFibration N W).hom =
      MappingSimplex.base (N := N) (W := W) x :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg ((mappingFibration N W).hom.app (op n)) (SSet.yonedaEquiv.apply_symm_apply x)))

/-- Over the curve `Spec k` the local systems of the point with tuples have a point over every
animated algebra. -/
theorem exists_point_localSystemsWithTuples (ι : Type u) (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ x, (localSystemsWithTuples (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (Prestack.point k) ι).proj.app
      _ x = A := by
  let X₀ := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let a : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm A
  let R : CommAlgCat.{u} k := ComposableArrows.left ((animatedAlgebras.reducedPiZero k).app _ A)
  let t : (tupleFunctor X₀ ι).obj R := ULift.up fun _ => Over.homMk _ (Category.comp_id _)
  let e : (tupleFunctor X₀ ι).Elements := ⟨R, t⟩
  let τ : (Δ[0] : SSet.{u + 1}) ⟶ (tuplesDeRham X₀ ι).points :=
    pullback.lift a (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ e)) (SSet.yonedaEquiv.injective (by
      refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
      refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply A)).trans ?_
      refine Eq.trans ?_ (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).symm
      exact ComposableArrows.ext₀ rfl))
  let m : MappingSimplex (schemeDeRham X₀).obj (Prestack.point k).obj (op ⦋0⦌) :=
    MappingSimplex.mk a (Over.homMk _ (Category.comp_id _))
  let σ : (Δ[0] : SSet.{u + 1}) ⟶ (localSystems X₀ (Prestack.point k)).points :=
    SSet.yonedaEquiv.symm m
  have hσ : σ ≫ (localSystems X₀ (Prestack.point k)).proj = τ ≫ (tuplesDeRham X₀ ι).proj :=
    (yonedaEquiv_symm_mappingFibration_hom m).trans (pullback.lift_fst _ _ _).symm
  refine ⟨SSet.yonedaEquiv (pullback.lift σ τ hσ), ?_⟩
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv ((pullback.lift_snd_assoc σ τ hσ _).trans
    (pullback.lift_fst _ _ _))).trans ?_
  exact SSet.yonedaEquiv.apply_symm_apply A

end LanglandsStatement

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A prestack without points has at most one sheaf. -/
theorem subsingleton_QCoh_of_isEmpty (Y : Prestack k) (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    Subsingleton ((QCoh Y : SSet.{u + 1}) _⦋0⦌) := by
  have hK : ∀ d, IsEmpty ((dgPoints Y : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hY d).false x.1.1⟩
  refine ⟨fun x y => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · refine (homVertexEquiv _ _).symm.injective (SSet.hom_ext fun d => ?_)
    exact ConcreteCategory.hom_ext _ _ fun z => (hK d).elim z
  · exact ((vertex_mem_fibre_iff _ _ _).1 x.2).trans ((vertex_mem_fibre_iff _ _ _).1 y.2).symm

end DerivedGeometry.Prestack
