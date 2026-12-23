import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary

/-!
# The `n`-box space of a subfactor planar algebra in two versions

For a planar algebra with operations `O` the `n`-box space is `P (+, n)`, an algebra under
`ShadedPlanar.Operations.mul` and `ShadedPlanar.Operations.unit`, with the adjoint `O.star` and the
trace `ShadedPlanar.Operations.rightTrace`. In a calculus of cups, caps and insertions it is the star
algebra `PlanarEmbedding.SubfactorCalculus.EndBox` with the trace
`PlanarEmbedding.SubfactorCalculus.EndBox.closure`.

Every calculus gives a subfactor planar algebra and every subfactor planar algebra gives a calculus.
In both directions the two `n`-box spaces are isomorphic, with their products, units, adjoints and
traces.

## Main results

* `Published.Links.BoxAlgebra.exists_equiv_endBox`, `Published.Links.BoxAlgebra.closure_eq`: from a
  calculus to a subfactor planar algebra.
* `Published.Links.BoxAlgebra.exists_equiv_of_isSubfactor`,
  `Published.Links.BoxAlgebra.closure_boxEquiv`: from a subfactor planar algebra to a calculus.
-/

universe u

namespace Published.Links.BoxAlgebra

open SharedLemmas.PresentedBoxes PlanarEmbedding ShadedPlanar

section Calculus

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W)

/-- **The trace.** The closure `PlanarEmbedding.SubfactorCalculus.EndBox.closure` of a calculus is
the trace `ShadedPlanar.Operations.rightTrace` of its planar algebra. -/
theorem closure_eq {n : ℕ} (x : K.gr false (2 * n)) :
    SubfactorCalculus.EndBox.closure K n (boxesEquiv K n x) =
      (operations K).rightTrace (s := false) x :=
  (K.rightTrace_eq (operations K) (fun c => (K.gr c.1 (2 * c.2)).subtype)
    (fun _ => Subtype.val_injective) (fun _ z => z.2) (fun _ _ => rfl) (s := false) x).symm

/-- **The `n`-box space of a calculus.** The operations of shaded tangles on the boxes of a calculus
`K` form a subfactor planar algebra, and its `n`-box space `P (+, n)` with the product
`ShadedPlanar.Operations.mul`, the unit `ShadedPlanar.Operations.unit`, the adjoint and the trace is
the star algebra `PlanarEmbedding.SubfactorCalculus.EndBox` with its closure. -/
theorem exists_equiv_endBox (n : ℕ) :
    IsSubfactor (operations K) K.δ ∧
      ∃ e : K.gr false (2 * n) ≃ₗ[ℂ] K.EndBox n,
        (∀ x y, e ((operations K).mul (s := false) x y) = e x * e y) ∧
        e ((operations K).unit false n) = 1 ∧
        (∀ x, e ((operations K).star (c := (false, n)) x) = star (e x)) ∧
        ∀ x, SubfactorCalculus.EndBox.closure K n (e x) =
          (operations K).rightTrace (s := false) x :=
  ⟨isSubfactor_operations K, boxesEquiv K n, boxesEquiv_mul K, boxesEquiv_unit K n,
    boxesEquiv_star K, closure_eq K⟩

end Calculus

section PlanarAlgebra

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

/-- The trace `ShadedPlanar.Operations.rightTrace` of a subfactor planar algebra is the closure
`PlanarEmbedding.SubfactorCalculus.EndBox.closure` in its calculus. -/
theorem closure_boxEquiv {n : ℕ} (x : P (false, n)) :
    SubfactorCalculus.EndBox.closure (subfactorCalculus h) n (boxEquiv h n x) = O.rightTrace x :=
  (trace_eq_closure h x).symm

/-- **The `n`-box space of a subfactor planar algebra.** It is the star algebra
`PlanarEmbedding.SubfactorCalculus.EndBox` of a calculus with the same loop parameter: the product
`ShadedPlanar.Operations.mul`, the unit `ShadedPlanar.Operations.unit`, the adjoint and the trace
correspond. -/
theorem exists_equiv_of_isSubfactor (n : ℕ) :
    (subfactorCalculus h).δ = δ ∧
      ∃ e : P (false, n) ≃ₗ[ℂ] (subfactorCalculus h).EndBox n,
        (∀ x y, e (O.mul x y) = e x * e y) ∧
        e (O.unit false n) = 1 ∧
        (∀ x, e (O.star x) = star (e x)) ∧
        ∀ x, SubfactorCalculus.EndBox.closure (subfactorCalculus h) n (e x) = O.rightTrace x :=
  ⟨rfl, boxEquiv h n, boxEquiv_mul h, boxEquiv_unit h n, boxEquiv_star h, closure_boxEquiv h⟩

end PlanarAlgebra

end Published.Links.BoxAlgebra
