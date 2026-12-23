import Canon.Lemmas.LanglandsTheory.PerverseShift
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.OriginCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RationalPoints

/-!
# Delta crystals of affine spaces

A crystal on affine space that vanishes where the coordinates generate the unit ideal and has the
values of the structure crystal where they are zero is the delta crystal at the origin.

## Main results

* `LanglandsStatement.isDeltaCrystal_of_values`
* `LanglandsStatement.finite_points_of_coordinates`: charts are quasi-finite in the coordinates.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry Prestack ClassicalPrestack

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- Where the value of a crystal is that of the structure crystal it is a line. -/
theorem valueIsLine_of_iso {X : ClassicalPrestack k} {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    {d : ℕ} {y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y)
    (e : hoObj ((underlyingEvaluation _ y).app _ F) ≅
      hoObj ((underlyingEvaluation _ y).app _ (structureSheaf _))) : ValueIsLine X F y := by
  have := hy.1.isDomain
  have hO := tupleOf_sectionValue_structureSheaf X.deRham y
  rw [sectionValue_eq_underlyingEvaluation] at hO
  unfold ValueIsLine ValueVanishes
  rw [sectionValue_eq_underlyingEvaluation]
  refine ⟨fun m hm => homologyVanishes_of_evaluation_iso e ?_, exists_generator_of_unit_iso e hO⟩
  rw [show valueTuple X.deRham (structureSheaf X.deRham) y = _ from hO]
  have := hy.1.discrete m hm
  exact fun _ => unit_homologyVanishes _

variable {n : ℕ} {F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
  (h₁ : ∀ y, Ideal.span (Set.range fun i => affineSpaceCoordinate i (classicalPointAt y)) = ⊤ →
    ∀ m a, ((tupleOf (sectionValue _ F y)).obj a).toDGModule.HomologyVanishes m)
  (h₂ : ∀ y, (∀ i, affineSpaceCoordinate i (classicalPointAt y) = 0) →
    Nonempty (hoObj ((underlyingEvaluation _ y).app _ F) ≅
      hoObj ((underlyingEvaluation _ y).app _ (structureSheaf _))))

include h₁ h₂ in
/-- A crystal that vanishes off the origin of affine space and has the values of the structure
crystal there is the delta crystal at the origin. -/
theorem isDeltaCrystal_of_values :
    IsDeltaCrystal (affineSpacePrestack k n) (affineSpaceRationalPoint k n 0) F := by
  refine ⟨⟨Iso.refl _⟩, fun d y hy ha m => ?_, fun y hy ⟨j⟩ => ?_⟩
  · have := hy.1.isDomain
    have := hy.1.smooth
    have : Algebra.FiniteType k ((affineSpacePrestack k n).p.obj (classicalPointAt y)) :=
      .equiv inferInstance (pointAlgebraEquiv _ y)
    exact h₁ y (span_coordinates_eq_top (ha _ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩)) m
  · obtain ⟨e⟩ := h₂ y fun i => (map_affineSpaceCoordinate i j.inv).symm.trans
      ((congrArg _ (affineSpaceCoordinate_rationalPoint 0 i)).trans (map_zero _))
    exact valueIsLine_of_iso hy e

/-- A chart of affine space has finitely many rational points with given coordinates. -/
theorem finite_points_of_coordinates {d : ℕ}
    {y : (dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k n) d y) (v : Fin n → k) :
    Finite {g : (affineSpacePrestack k n).p.obj (classicalPointAt y) →ₐ[k] k //
      ∀ i, g (affineSpaceCoordinate i (classicalPointAt y)) = v i} := by
  have := hy.2 (affineSpaceRationalPoint k n v) ⟨Iso.refl _⟩
  exact Finite.of_injective (fun g =>
    (⟨CommAlgCat.ofHom g.1, CategoryOfElements.homMk _ _ (CommAlgCat.ofHom g.1)
      (affineSpaceRing_hom_ext fun i => (g.2 i).trans
        (affineSpaceCoordinate_rationalPoint (k := k) v i).symm), rfl⟩ :
      {f // ∃ φ : deRhamPointObject _ y ⟶ affineSpaceRationalPoint k n v,
        (affineSpacePrestack k n).p.map φ = f}))
    fun g g' h => Subtype.ext (congrArg (fun f => f.1.hom) h)

end LanglandsStatement

end
