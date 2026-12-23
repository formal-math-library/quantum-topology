import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Which tuples of modules are modules over a point

A tuple of semifree modules is a module over a dg point exactly when it has one member and its
algebra is that of the point.  At the identity point of `Spec k` the ground ring is a module over
the point; tuples of copies of it of another length and the polynomials in one variable, as a module
over themselves, are none.

## Main results

* `FurtherNotions.PointModules.mem_modulesOverPoints_iff`
* `FurtherNotions.PointModules.ground_members`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry InfinityCat

namespace FurtherNotions.PointModules

variable {k : Type u} [CommRing k]

/-- The vertex of a tuple lies over the vertex of its algebra. -/
theorem toAlgebra_tupleVertex (X : SemifreeTuple k) :
    (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) = algebraVertex X.alg :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => (Category.comp_id _).trans rfl

/-- The vertex of a tuple lies over the number of its members. -/
theorem toNFin_tupleVertex (X : SemifreeTuple k) :
    (moduleFamilyToNFin k).app (op ⦋0⦌) (tupleVertex X) = NFin.pt.{u + 1} X.index.card :=
  (CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).trans (ComposableArrows.ext₀ rfl)

/-- A tuple of modules is a module over a point exactly when it has one member, over the algebra of
the point. -/
theorem mem_modulesOverPoints_iff (Y : Prestack k) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (X : SemifreeTuple k) :
    (y, tupleVertex X) ∈ (Prestack.modulesOverPoints Y).obj (op ⦋0⦌) ↔
      X.alg = algebraOf ((Prestack.dgPoints.algebra Y).app _ y) ∧ X.index.card = 1 := by
  have h₁ : (Prestack.dgPoints.algebra Y).app _ y =
      (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) ↔
        X.alg = algebraOf ((Prestack.dgPoints.algebra Y).app _ y) := by
    rw [toAlgebra_tupleVertex]
    exact ⟨fun h => (congrArg algebraOf h).symm,
      fun h => (CoherentNerve.eq_vertexOf_obj _).trans (congrArg algebraVertex h.symm)⟩
  have h₂ : tupleVertex X ∈ (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋0⦌) ↔
      X.index.card = 1 := by
    rw [vertex_mem_fibre_iff, toNFin_tupleVertex]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg FinPtd.card (nerveEquiv.symm.injective h)
    exact this
  exact and_congr h₁ h₂

/-- The polynomials in one variable are not the ground ring: the variable is no scalar. -/
theorem polynomialDGAlgebra_ne_ground [Nontrivial k] :
    polynomialDGAlgebra k 1 ≠ groundSemifree k := fun h => by
  have hs : ∀ R, R = groundSemifree k → Function.Surjective (algebraMap k R.1.obj.carrier) := by
    rintro R rfl x
    exact ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := hs _ h (MvPolynomial.X (0 : Fin 1))
  have h₁ := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1))
    (show (MvPolynomial.C c : MvPolynomial (Fin 1) k) = MvPolynomial.X 0 from hc)
  rw [MvPolynomial.coeff_C, if_neg (by simp [eq_comm]), MvPolynomial.coeff_X] at h₁
  exact zero_ne_one (h₁.trans (if_pos rfl))

/-- **Modules over the identity point of `Spec k`.**  The ground ring is one.  A tuple of copies of
it of another length than one is none, nor is the polynomial ring `k[x]`, a module over another
algebra. -/
theorem ground_members [Nontrivial k] :
    let y := Prestack.Spec.dgIdentityPoint (algebraVertex (groundSemifree k))
    (y, tupleVertex (unitTuple (groundSemifree k))) ∈
        (Prestack.modulesOverPoints _).obj (op ⦋0⦌) ∧
      (∀ n ≠ 1, (y, tupleVertex ⟨groundSemifree k, FinPtd.of n, fun _ => SemifreeModule.unit _⟩) ∉
        (Prestack.modulesOverPoints _).obj (op ⦋0⦌)) ∧
      (y, tupleVertex (unitTuple (polynomialDGAlgebra k 1))) ∉
        (Prestack.modulesOverPoints _).obj (op ⦋0⦌) :=
  ⟨(mem_modulesOverPoints_iff _ _ _).2 ⟨rfl, rfl⟩,
    fun _ hn h => hn ((mem_modulesOverPoints_iff _ _ _).1 h).2,
    fun h => polynomialDGAlgebra_ne_ground ((mem_modulesOverPoints_iff _ _ _).1 h).1⟩

end FurtherNotions.PointModules
