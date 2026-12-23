import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Pointed functors are functors with a path at the base object

The space of maps from `A` to `C` that are constant at `x` on a base `j : A₀ ⟶ A` is a homotopy
fibre of the restriction to `A₀`. When the base is a point, or has weakly contractible levels, a
homotopy coherent transformation out of it is the same as an object of `C`. The space of pointed
maps is then the space of maps `F : A ⟶ C` together with a path from `F a` to `x`, where `a` is
the object of the base.

## Main statements

* `HigherCat.coherentNat.isWeakEquivalence_evalAt_of_toUnit`: maps out of a diagram with weakly
  contractible levels are classified by their value at an object.
* `HigherCat.pointedMapSpace.exists_isWeakEquivalence_hoFiber_evalAt`: pointed maps are maps with
  a path from the value at the base object to `x`.
-/

universe u

open CategoryTheory Simplicial CartesianMonoidalCategory Opposite

namespace HigherCat

variable {N : ℕ} {A₀ A C : NUpleSimplicialSpace.{u} N}

/-- The constant map at an object `a`, evaluated at the zero multi-index, has the value `a`. -/
theorem NUpleSimplicialSpace.constAt_app_zeroIndex (A : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    (A.constAt x).app (op (zeroIndex N)) = SSet.const x := by
  have h : toZero (zeroIndex N) = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  simp only [constAt, h, op_id, C.map_id]
  rfl

/-- Homotopy coherent transformations out of a diagram with weakly contractible levels, into a
diagram of Kan complexes, are classified by their value at an object of the source. -/
theorem coherentNat.isWeakEquivalence_evalAt_of_toUnit
    (hA₀ : ∀ d, IsWeakEquivalence (toUnit (A₀.obj d))) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (a : A₀.Obj) :
    IsWeakEquivalence (coherentNat.evalAt (F := A₀) (G := C) (op (zeroIndex N)) a) := by
  let P : NUpleSimplicialSpace.{u} N := PointPair.one _ ⋙ discrete
  let w : UniversalElement (PointPair.one.{u} (Fin N → SimplexCategory)ᵒᵖ) (op (zeroIndex N)) :=
    { elt := ULift.up PUnit.unit
      arrow := fun {d} _ => (toZero d.unop).op
      map_arrow := fun _ => rfl
      arrow_map := fun f => Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _) }
  have hα : ∀ d, IsWeakEquivalence ((P.constAt a).app d) := fun d => by
    refine IsWeakEquivalence.of_comp_right (hA₀ d) ?_
    rw [toUnit_unique ((P.constAt a).app d ≫ toUnit _) (toUnit (P.obj d))]
    exact (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨inferInstanceAs (Unique (ULift.{u} PUnit.{1}))⟩
  have h := (HigherFusion.coherentNat.isWeakEquivalence_precomp (P.constAt a) hα hC).comp
    (w.isWeakEquivalence_evalAt C)
  rwa [precomp_evalAt, NUpleSimplicialSpace.constAt_app_zeroIndex, const_app_vertex] at h

/-- **Pointed functors are functors with a path at the base object**: if the base `j : A₀ ⟶ A` has
weakly contractible levels, for instance if it is a point, and `a` is an object of `A₀`, then the
space of maps from `A` to `C` that are constant at `x` on `A₀` is the homotopy fibre over `x` of
the evaluation at `j a`: a pointed map is a homotopy coherent transformation `F` from `A` to `C`
together with a path in the space of objects of `C` from `F (j a)` to `x`. The equivalence keeps
the underlying map. The levels of `C` are Kan complexes. -/
theorem pointedMapSpace.exists_isWeakEquivalence_hoFiber_evalAt (j : A₀ ⟶ A)
    (hA₀ : ∀ d, IsWeakEquivalence (toUnit (A₀.obj d))) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (a : A₀.Obj) (x : C.Obj) :
    ∃ m : pointedMapSpace j C x ⟶
        hoFiber (coherentNat.evalAt (op (zeroIndex N)) ((j.app _).app _ a)) x,
      IsWeakEquivalence m ∧ m ≫ hoPullback.fst _ _ = pointedMapSpace.forget j C x := by
  have := coherentNat.kanComplex_of_kanComplex (F := A₀) hC
  have := coherentNat.kanComplex_of_kanComplex (F := A) hC
  have : SSet.KanComplex (C.obj (op (zeroIndex N))) := hC _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  refine ⟨hoPullback.map (𝟙 _) (𝟙 _) (coherentNat.evalAt (op (zeroIndex N)) a) ?_ ?_,
    isWeakEquivalence_hoPullback_map_base
      (coherentNat.isWeakEquivalence_evalAt_of_toUnit hA₀ hC a) _ _, ?_⟩
  · rw [coherentNat.precomp_evalAt, Category.id_comp]
  · rw [SSet.const_comp, coherentNat.evalAt_ofNatTrans, Category.id_comp,
      NUpleSimplicialSpace.constAt_app_zeroIndex, const_app_vertex]
  · exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

end HigherCat
