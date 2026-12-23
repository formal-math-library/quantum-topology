import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Lemmas.SharedLemmasB.ConjugateLinearDaggers
import Canon.Published.DaggerCategory.AdjointDuality

/-!
# The second pairing of a unitary dual, defined twice

A unitary dual of a simple object `a` of a C*-fusion category gives a duality of `a` with `a*`.
`Anyon.UnitaryDual.dualPairing` is the duality of `a*` with `a` formed by the adjoints, and
`Published.DaggerCategory.adjointDuality` forms it for any duality in a dagger monoidal category.
The conjugate-linear dagger of a unitary fusion category makes the underlying monoidal category a
dagger monoidal category, in which the two agree.

## Main results

* `Published.Links.UnitaryDualPairing.isDaggerMonoidal`: the dagger monoidal category underlying a
  unitary fusion category.
* `Published.Links.UnitaryDualPairing.dualPairing_eq`: the two pairings are equal.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.UnitaryDualPairing

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [D : TensorCat.DaggerCategory C]

/-- A unitary fusion category is a dagger monoidal category. -/
theorem isDaggerMonoidal [IsUnitaryFusion C] :
    @IsDaggerMonoidal C _ (SharedLemmasB.daggerEquiv C D).1 _ := by
  let _ := (SharedLemmasB.daggerEquiv C D).1
  have h {X Y : C} (e : X ≅ Y) (he : D.dagger e.hom = e.inv) : IsUnitary e.hom :=
    ⟨(congrArg _ he).trans e.hom_inv_id, (congrArg (· ≫ _) he).trans e.inv_hom_id⟩
  exact ⟨IsUnitaryFusion.dagger_tensorHom,
    fun X Y Z => h _ (IsUnitaryFusion.dagger_associator X Y Z),
    fun X => h _ (IsUnitaryFusion.dagger_leftUnitor X),
    fun X => h _ (IsUnitaryFusion.dagger_rightUnitor X)⟩

variable {C} in
/-- **The second pairing of a unitary dual** is the same in `Anyon.UnitaryDual.dualPairing` and in
`Published.DaggerCategory.adjointDuality`. -/
theorem dualPairing_eq [IsCStarFusion C] {a : C} [Simple a] (p : Anyon.UnitaryDual a) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    haveI := isDaggerMonoidal C
    p.dualPairing = Published.DaggerCategory.adjointDuality p.exactPairing :=
  rfl

end Published.Links.UnitaryDualPairing
