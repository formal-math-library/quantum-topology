import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# An axis of an `E_n`-monoidal infinity-category

In the proofs an `E_n`-monoidal infinity-category is a diagram on the opposite of `Δⁿ`, and
`Canon.EnMonoidalQuasicategory.lineMonoidal` restricts it to one axis.  The relative nerve of the
restriction is an official underlying monoidal infinity-category of the relative nerve of the
diagram.

## Main results

* `Published2.Links.InfinityCat.isUnderlyingMonoidal_lineMonoidal`
-/

universe u

open HigherCat.Bridge (diagramBase)

namespace Published2.Links.InfinityCat

/-- **An axis of an `E_n`-monoidal infinity-category.** The restriction to the axis `k` in the sense
of the proofs is an underlying monoidal infinity-category for the tensor product `k`. -/
theorem isUnderlyingMonoidal_lineMonoidal {n : ℕ} (C : Canon.EnMonoidalQuasicategory.{u} n)
    (k : Fin n) : _root_.InfinityCat.IsUnderlyingMonoidal (diagramBase C.diagram) k
      (diagramBase (C.lineMonoidal k).diagram) :=
  ⟨_root_.InfinityCat.isDeltaMonoidal_diagramBase C, _, _root_.InfinityCat.isPullback_lineNerve _ k⟩

end Published2.Links.InfinityCat
