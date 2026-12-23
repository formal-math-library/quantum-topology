/-
Pointed functors are functors with a path at the base point.
-/
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Pointed functors

A pointed functor from `A`, with an object `a`, to `C`, with an object `x`, is a functor together
with a path from its value at `a` to `x`.  The space of pointed maps, which is defined by a
restriction to the base of the source, is therefore the homotopy fibre over `x` of the evaluation
at `a` as soon as the base is a point up to weak equivalence.

## Main results

* `HigherCat.exists_pointedMapSpace_hoFiber`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {N : ℕ} {A₀ A C : NUpleSimplicialSpace.{u} N}

/-- Evaluation at an object is a weak equivalence on the maps out of a source with weakly
contractible levels. -/
theorem isWeakEquivalence_evalAt_of_toUnit (hA₀ : ∀ K, IsWeakEquivalence (toUnit (A₀.obj K)))
    (hC : ∀ K, SSet.KanComplex (C.obj K)) (a : A₀.Obj) :
    IsWeakEquivalence (coherentNat.evalAt (op (zeroIndex N)) a :
      coherentNat A₀ C ⟶ C.obj (op (zeroIndex N))) := by
  let w : UniversalElement (representablePresheaf.{u} (zeroIndex N)) (op (zeroIndex N)) :=
    { elt := ULift.up (𝟙 _)
      arrow := fun p => p.down.op
      map_arrow := fun p => ULift.ext _ _ (Category.comp_id p.down)
      arrow_map := fun f => congrArg Quiver.Hom.op (Category.comp_id f.unop) }
  have h1 : ∀ K, IsWeakEquivalence ((representable.desc.{u} a).app K) := fun K => by
    have : IsIso (toUnit ((representable.{u} (zeroIndex N)).obj K)) := by
      refine ⟨SSet.const (ULift.up (toZero K.unop)), ?_, toUnit_unique _ _⟩
      ext l x
      exact ULift.ext _ _ (funext fun i => (SimplexCategory.eq_const_to_zero _).symm)
    refine (hA₀ K).of_comp_right ?_
    rw [toUnit_unique (_ ≫ toUnit (A₀.obj K)) (toUnit _)]
    exact isWeakEquivalence_of_isIso _
  let v : (representable.{u} (zeroIndex N)).obj (op (zeroIndex N)) _⦋0⦌ := ULift.up (𝟙 _)
  have h2 : IsWeakEquivalence (coherentNat.precomp (representable.desc.{u} a) C ≫
      coherentNat.evalAt (op (zeroIndex N)) v) :=
    (HigherFusion.coherentNat.isWeakEquivalence_precomp _ h1 hC).comp (w.isWeakEquivalence_evalAt C)
  have e : ((representable.desc.{u} a).app (op (zeroIndex N))).app (op ⦋0⦌) v = a := by
    change (A₀.obj (op (zeroIndex N))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      ((A₀.map (𝟙 (zeroIndex N)).op).app (op ⦋0⦌) a) = a
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
    simp
  rwa [coherentNat.precomp_evalAt, e] at h2

/-- **Pointed functors.**  Let the levels of the base `A₀` of `A` be weakly contractible and those
of `C` Kan complexes, and let `a` be an object of the base.  The space of pointed maps from `A` to
`C` is the homotopy fibre over `x` of the evaluation at `a`: a pointed functor is a functor together
with a path from its value at the base point to the chosen object of the target. -/
theorem exists_pointedMapSpace_hoFiber (j : A₀ ⟶ A)
    (hA₀ : ∀ K, IsWeakEquivalence (toUnit (A₀.obj K))) (hC : ∀ K, SSet.KanComplex (C.obj K))
    (a : A₀.Obj) (x : C.Obj) :
    ∃ e : pointedMapSpace j C x ⟶ hoFiber (coherentNat.evalAt (op (zeroIndex N))
        ((j.app (op (zeroIndex N))).app (op ⦋0⦌) a) : coherentNat A C ⟶ C.obj (op (zeroIndex N))) x,
      IsWeakEquivalence e ∧ e ≫ hoPullback.fst _ _ = pointedMapSpace.forget j C x := by
  have : ∀ E : NUpleSimplicialSpace.{u} N, SSet.KanComplex (coherentNat E C) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hC
  have := kanComplex_stdSimplex_zero.{u}
  have := hC (op (zeroIndex N))
  refine ⟨hoPullback.map (𝟙 _) (𝟙 _) (coherentNat.evalAt (op (zeroIndex N)) a) ?_ ?_,
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_evalAt_of_toUnit hA₀ hC a) _ _, ?_⟩
  · rw [coherentNat.precomp_evalAt, Category.id_comp]
  · rw [SSet.const_comp, coherentNat.evalAt_ofNatTrans, Category.id_comp]
    refine congrArg SSet.const ?_
    change (SSet.const ((C.map (toZero (zeroIndex N)).op).app (op ⦋0⦌) x) :
      A₀.obj (op (zeroIndex N)) ⟶ C.obj (op (zeroIndex N))).app (op ⦋0⦌) a = x
    have h : toZero (zeroIndex N) = 𝟙 (zeroIndex N) :=
      funext fun _ => (SimplexCategory.eq_const_to_zero _).symm
    rw [h, op_id, C.map_id]
    change (C.obj (op (zeroIndex N))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
    exact (C.obj (op (zeroIndex N))).map_id_apply _ x
  · exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

end HigherCat
