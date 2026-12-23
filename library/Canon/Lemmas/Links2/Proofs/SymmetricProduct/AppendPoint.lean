/-
Whitney discs with a constant point added.
-/
import Canon.Lemmas.FloerAnalysis.BP.AppendClass
import Canon.Published2.WhitneyClass

/-!
# Classes of Whitney discs with a constant point added

The proofs about base points add a point to every tuple of a class of Whitney discs.  This is the
official map `φ ↦ φ × {c}`, for any two pairs of families of curves between whose tori the point may
be added.

## Main results

* `Published2.Links.SymmetricProduct.appendPoint_eq_addPoint`: the two ways to add a point agree.
* `Published2.Links.SymmetricProduct.appendClass_eq_timesPoint`: so do the two maps of classes.
-/

open HeegaardFloer

namespace Published2.Links.SymmetricProduct

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Adding a point to an unordered tuple in the proofs is the official way to add a point. -/
theorem appendPoint_eq_addPoint (e : S) (t : SymmetricProductSpace S d) :
    FloerAnalysis.appendPoint (t, e) = Published2.WhitneyClass.addPoint e t :=
  SymmetricProductSpace.ext (FloerAnalysis.points_appendPoint (t, e))

/-- A class of Whitney discs, read between other names of its two ends. -/
theorem cast_mk {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y x' y' : X} (hx : x = x')
    (hy : y = y') {u v : C(Metric.closedBall (0 : ℂ) 1, X)} (huv : u = v)
    (hu : IsWhitneyDisk Tα Tβ x y u) (hv : IsWhitneyDisk Tα Tβ x' y' v) :
    cast (congrArg₂ (WhitneyClass Tα Tβ) hx hy) (Quot.mk _ ⟨u, hu⟩) = Quot.mk _ ⟨v, hv⟩ := by
  subst hx hy huv
  rfl

/-- The class with the constant point `e` added, as the proofs have it, is the official class
`φ × {e}`.  The two ends of the class are the same tuples by `appendPoint_eq_addPoint`. -/
theorem appendClass_eq_timesPoint {a b : Fin d → Set S} {a' b' : Fin (d + 1) → Set S} {e : S}
    {x y : SymmetricProductSpace S d}
    (ha : ∀ t ∈ torus a, FloerAnalysis.appendPoint (t, e) ∈ torus a')
    (hb : ∀ t ∈ torus b, FloerAnalysis.appendPoint (t, e) ∈ torus b')
    (φ : WhitneyClass (torus a) (torus b) x y) :
    cast (congrArg₂ (WhitneyClass (torus a') (torus b')) (appendPoint_eq_addPoint e x)
        (appendPoint_eq_addPoint e y)) (FloerAnalysis.BP.appendClass ha hb φ) =
      Published2.WhitneyClass.timesPoint e (fun t ht => appendPoint_eq_addPoint e t ▸ ha t ht)
        (fun t ht => appendPoint_eq_addPoint e t ▸ hb t ht) φ := by
  obtain ⟨u, hu⟩ := φ
  exact cast_mk (appendPoint_eq_addPoint e x) (appendPoint_eq_addPoint e y)
    (ContinuousMap.ext fun z => appendPoint_eq_addPoint e (u z)) _ _

end Published2.Links.SymmetricProduct
