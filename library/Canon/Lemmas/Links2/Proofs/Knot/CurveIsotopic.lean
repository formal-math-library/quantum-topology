import Canon.Lemmas.Aarhus.Closure.Curves

/-!
# Isotopy of links given by curves in coordinates

The proofs on closures of string links write the components of a link of `ℝ³` as periodic curves in
`ℝ × ℝ × ℝ`.  Their isotopy of such families of curves is the official isotopy of parametrized links
in these coordinates.

## Main results

* `Published2.Links.CurveIsotopic.curveIsotopic_coords_iff`: for the coordinates of two links.
* `Published2.Links.CurveIsotopic.curveIsotopic_iff`: for any two families of curves.
-/

open scoped Manifold

namespace Published2.Links.CurveIsotopic

variable {n : ℕ}

/-- Two parametrized links of `ℝ³` are isotopic exactly when the curves of the coordinates of their
components are isotopic in the sense of the proofs on closures. -/
theorem curveIsotopic_coords_iff {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    Aarhus.Closure.CurveIsotopic (fun i t => TangleB.spaceEquiv.symm (K i t))
      (fun i t => TangleB.spaceEquiv.symm (K' i t)) ↔ K.IsotopicB K' := by
  refine ⟨fun ⟨h, h', hi⟩ => ?_, fun h => ⟨Aarhus.Closure.isLinkCurves_coords K,
    Aarhus.Closure.isLinkCurves_coords K', ?_⟩⟩
  · rwa [Aarhus.Closure.link_coords, Aarhus.Closure.link_coords] at hi
  · rwa [Aarhus.Closure.link_coords, Aarhus.Closure.link_coords]

/-- Two families of curves in `ℝ × ℝ × ℝ` are isotopic in the sense of the proofs on closures
exactly when they are the coordinates of the components of two isotopic parametrized links. -/
theorem curveIsotopic_iff {γ γ' : Fin n → ℝ → ℝ × ℝ × ℝ} :
    Aarhus.Closure.CurveIsotopic γ γ' ↔
      ∃ K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i t, K i t = TangleB.spaceEquiv (γ i t)) ∧
          (∀ i t, K' i t = TangleB.spaceEquiv (γ' i t)) ∧ K.IsotopicB K' := by
  refine ⟨fun ⟨h, h', hi⟩ => ⟨h.link, h'.link, fun _ _ => rfl, fun _ _ => rfl, hi⟩, ?_⟩
  rintro ⟨K, K', h, h', hi⟩
  obtain rfl : (fun i t => TangleB.spaceEquiv.symm (K i t)) = γ := by
    funext i t
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  obtain rfl : (fun i t => TangleB.spaceEquiv.symm (K' i t)) = γ' := by
    funext i t
    rw [h', ContinuousLinearEquiv.symm_apply_apply]
  exact curveIsotopic_coords_iff.2 hi

end Published2.Links.CurveIsotopic
