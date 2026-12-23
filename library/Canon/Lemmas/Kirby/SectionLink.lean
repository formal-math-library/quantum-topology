import Canon.Knot.Tube

/-!
# The link of parallel curves of a tube

* `Knot.Tube.sectionLink`: the link whose `k`-th component is the curve `t ↦ T k (t, w k)` of the
  tube `T`.
* `Knot.Tube.sectionLink_apply`: the components of the link of the curves `t ↦ T k (t, w k)`.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link whose `k`-th component is the curve `t ↦ T k (t, w k)` of the tube `T`: the `k`-th
component of the link of the tube pushed to the point `w k` of the disc. -/
def sectionLink (T : Tube L) (w : Fin n → ℂ) : Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun k t := T k (t, w k)
  contMDiff' k := contMDiff_comp_curve (T.contMDiff k) contDiff_id contDiff_const
  periodic' k t := T.periodic k t _
  mfderiv_ne_zero' k t :=
    mfderiv_comp_ne_zero (T.contMDiff k) (hasDerivAt_id t) (hasDerivAt_const t (w k))
      (Or.inl one_ne_zero) (T.mfderiv_injective k _)
  injective' _ _ _ _ h := ⟨(T.injective h).1, (T.injective h).2.2⟩

/-- The components of the link of the curves `t ↦ T k (t, w k)`. -/
theorem sectionLink_apply (T : Tube L) (w : Fin n → ℂ) (k : Fin n) (t : ℝ) :
    T.sectionLink w k t = T k (t, w k) := rfl

end Tube

end Knot
