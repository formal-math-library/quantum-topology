import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Coaction
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.GroupPoints

/-!
# The translates of an affine chart as one family

The multiplicative group moves a point of a scheme with values in an algebra. The translates by the
non-zero numbers are the values of one point with values in the Laurent polynomials.

## Main result

* `FurtherTheory.EquivariantSheaf.exists_laurentEval_comp_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LaurentPolynomial LaurentCoaction
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A number as a point of the multiplicative group with values in an algebra. -/
theorem numberPoint_specOver (t : ℂˣ) :
    numberPoint ((Spec (.of A)).asOver (Spec (.of ℂ))) t =
      specOver (unitPoint (Units.map (algebraMap ℂ A).toMonoidHom t)) := by
  have h : (Algebra.ofId ℂ A).comp (numberValue t) =
      unitPoint (Units.map (algebraMap ℂ A).toMonoidHom t) := eq_unitPoint fun n => by
    rw [AlgHom.comp_apply, numberValue_T, ← map_zpow]
    rfl
  exact (SpecAction.constantPoint_specOver (numberValue t)).trans (congrArg specOver h)

variable {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y]

/-- **The translates of a chart by numbers** are the values of one family over the multiplicative
group. -/
theorem exists_laurentEval_comp_eq (u : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) :
    ∃ α : Spec (.of A[T;T⁻¹]) ⟶ Y.left, ∀ t : ℂˣ,
      Spec.map (CommRingCat.ofHom
        (eval₂ (RingHom.id A) (Units.map (algebraMap ℂ A).toMonoidHom t))) ≫ α =
          u.left ≫ (numberPoint Y t • 𝟙 Y).left := by
  refine ⟨(specOver (unitPoint (unitT A)) • (specOver (constantHom A) ≫ u)).left, fun t => ?_⟩
  have h : specOver (laurentValue (AlgHom.id ℂ A) (Units.map (algebraMap ℂ A).toMonoidHom t)) ≫
      (specOver (unitPoint (unitT A)) • (specOver (constantHom A) ≫ u)) =
        u ≫ (numberPoint Y t • 𝟙 Y) := by
    rw [ModObj.comp_smul, ModObj.comp_smul, ← specOver_comp, ← Category.assoc, ← specOver_comp,
      laurentValue_comp_constantHom, comp_unitPoint, map_laurentValue_unitT, specOver_id,
      Category.id_comp, Category.comp_id, ← numberPoint_specOver]
    exact congrArg (· • u) (SpecAction.comp_constantPoint u (numberValue t)).symm
  exact congrArg (fun f => f.left) h

end FurtherTheory.EquivariantSheaf
