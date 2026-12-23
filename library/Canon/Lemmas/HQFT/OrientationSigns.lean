/-
Orientations of manifolds by signs and orientations of the tangent spaces.
-/
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism

/-!
# Orientations by signs

An orientation of a manifold may be given by the signs of the preferred charts or by orientations of
the tangent spaces.

## Main results

* `HQFT.ManifoldOrientation.bijective_toOrientation`: these are the same orientations.
-/

open scoped Manifold

namespace HQFT.ManifoldOrientation

/-- **Every orientation of the tangent spaces comes from exactly one choice of signs of the
preferred charts.** -/
theorem bijective_toOrientation {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] :
    Function.Bijective (toOrientation : ManifoldOrientation I M → Manifold.Orientation I M) := by
  refine ⟨fun o o' h => ?_, fun o => ⟨_, DefectTQFT.SphereCobordism.toOrientation_ofOrientation o⟩⟩
  have key (e : Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))) (a b : ℤˣ)
      (h : (if a = 1 then e else -e) = if b = 1 then e else -e) : a = b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · exact absurd h e.ne_neg_self
    · exact absurd h.symm e.ne_neg_self
    · rfl
  obtain ⟨s, hs⟩ := o
  obtain ⟨s', hs'⟩ := o'
  congr 1
  exact funext fun m => key _ _ _ (congrFun (congrArg Manifold.Orientation.toFun h) m)

end HQFT.ManifoldOrientation
