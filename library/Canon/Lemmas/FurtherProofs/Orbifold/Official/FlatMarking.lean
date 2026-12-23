/-
The curve of a marking is flat off the link.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatCurve

/-!
# The curve of a marking

The curve which marks a bundle over a three-manifold with a link is flat at its points off the link.

## Main result

* `FurtherProofs.Orbifold.Official.isFlatAt_of_isLinkLocus`
-/

namespace FurtherProofs.Orbifold.Official

/-- Off the link the curve of a marking is flat. -/
theorem isFlatAt_of_isLinkLocus {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K w : Set Y} (h : InstantonFloer.IsLinkLocus K w)
    {m : Y} (hm : m ∈ w \ K) : IsFlatAt w m := by
  obtain ⟨φ, -, hφ, hw⟩ := h.2.1 m hm
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × EuclideanSpace ℝ (Fin 1) :=
    { toFun v := (⟨v 1, v 2⟩, !₂[v 0])
      invFun p := !₂[p.2 0, p.1.re, p.1.im]
      left_inv v := by
        ext k
        fin_cases k <;> rfl
      right_inv p := by
        refine Prod.ext rfl (PiLp.ext fun k => ?_)
        fin_cases k
        rfl
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 1, v 2)) (by fun_prop)).prodMk (by fun_prop)
      continuous_invFun := by fun_prop }
  refine ⟨1, φ.trans e.toOpenPartialHomeomorph, ⟨hφ, trivial⟩, fun y hy => (hw y hy.1).trans ?_⟩
  exact (Complex.ext_iff (z := ⟨φ y 1, φ y 2⟩) (w := 0)).symm

end FurtherProofs.Orbifold.Official
