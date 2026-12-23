import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# The last corner of a loop square

In a quasicategory with a zero object and fibre products every vertex is the last corner of a loop
square, so evaluation of loop squares at this corner is a trivial fibration (Groth, *A short course
on ∞-categories*, Proposition 5.6).  For suspension squares and their first corner this is
`InfinityCat.hasLiftingProperty_suspensionFirstCorner`.

## Main results

* `InfinityCat.hasLiftingProperty_loopLastCorner_of_hasColimitsOfShape`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- **Evaluation of loop squares at the last corner is a trivial fibration** in a quasicategory with
a zero object and fibre products, the colimits of spans in its opposite. -/
theorem hasLiftingProperty_loopLastCorner_of_hasColimitsOfShape [Quasicategory C]
    (hz : ∃ z, IsZeroVertex C z) (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C.op) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨v, hv⟩ := hz
  refine hasLiftingProperty_loopLastCorner (fun c => ?_) n
  obtain ⟨s, hs⟩ := exists_suspensionSquare (T := C.op)
    ⟨opObjEquiv.symm v, (isZeroVertex_op_iff _).2 hv⟩ hp (opObjEquiv.symm c)
  let w := homOfVertex s.1
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := opSquare w ≫ opFunctorCompOpFunctorIso.hom.app C
  have hw : opSquare z = w := by
    ext d ⟨a, b⟩
    refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
  refine ⟨z, (mem_suspensionDiagrams_opSquare_iff z).1 ?_, opObjEquiv.symm.injective ?_⟩
  · rw [hw, diagramVertex_homOfVertex_eq]
    exact s.2
  · exact (opSquare_app_vertex z 0 0).symm.trans ((congrArg (fun φ : _ ⟶ C.op =>
      φ.app _ (unitSquareVertex 0 0)) hw).trans ((evalAt_app_eq_homOfVertex_app _ _).symm.trans hs))

end InfinityCat
