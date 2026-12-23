import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Knot.PolygonParam
import Canon.Lemmas.Links2.PlanePolygon.EdgePath
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The boundary of a simple polygon is a Jordan curve
-/

open Set

namespace Published2.Polygon.IsSimple

variable {n : ℕ} {p : Polygon ℂ n}

/-- The boundary of a simple polygon in the plane is a Jordan curve. -/
theorem isJordanCurve_boundary (hp : IsSimple p) : Jordan.IsJordanCurve (p.boundary ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.three_le; omega⟩
  have key : Knot.polygonPath p.vertices =
      fun x : Fin (m + 1) × ℝ => p.edgePath ℝ x.1 x.2 := by
    funext x
    simp [Knot.polygonPath, Polygon.edgePath, finRotate_apply]
  obtain ⟨γ, -, -, -, hc, hper, hinj, hr, -⟩ := Knot.exists_periodic_param_edges p.vertices
    (key ▸ hp.injOn_edgePath)
  let e := AddCircle.homeomorphCircle (T := (m + 1 : ℝ)) (by positivity)
  refine ⟨hper.lift ∘ e.symm, Continuous.comp ?_ e.symm.continuous,
    Function.Injective.comp ?_ e.symm.injective, ?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hc
  · intro x y
    induction x using QuotientAddGroup.induction_on with | _ x
    induction y using QuotientAddGroup.induction_on with | _ y
    intro h
    obtain ⟨k, hk⟩ := hinj x y h
    exact sub_eq_zero.1 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, (zsmul_eq_mul _ _).trans hk.symm⟩)
  · rw [e.symm.surjective.range_comp, boundary_eq_image, ← key, ← hr]
    exact (QuotientAddGroup.mk_surjective.range_comp hper.lift).symm

end Published2.Polygon.IsSimple
