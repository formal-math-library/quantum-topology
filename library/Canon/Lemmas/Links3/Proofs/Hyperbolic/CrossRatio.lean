import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The cross ratio of vectors of the plane

The proofs compute the cross ratio of four points of a projective line from nonzero vectors that
represent them, `CrossRatioCocycle.ratio`.  Over the complex numbers it is the official cross ratio
`PreBloch.crossRatio` of the four points of `ℂ ∪ {∞}`.

## Main results

* `Published3.Links.CrossRatio.ratio_eq_crossRatio`
-/

namespace Published3.Links.CrossRatio

/-- Under Mathlib's identification of `ℂ ∪ {∞}` with the projective line, the line of a nonzero
vector is the point `DecoratedSimplex.pointOf` of its two coordinates. -/
theorem equivProjectivization_symm_mk {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (OnePoint.equivProjectivization ℂ).symm (.mk ℂ v hv) =
      DecoratedSimplex.pointOf (v 0, v 1) := by
  rw [OnePoint.equivProjectivization_symm_apply_mk, DecoratedSimplex.pointOf, div_eq_inv_mul]

/-- **The cross ratio of vectors.**  Over the complex numbers, the cross ratio of four nonzero
vectors of the plane is the official cross ratio of the points of `ℂ ∪ {∞}` whose lines they
span. -/
theorem ratio_eq_crossRatio {a b c d : Fin 2 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    CrossRatioCocycle.ratio (a 0, a 1) (b 0, b 1) (c 0, c 1) (d 0, d 1) =
      PreBloch.crossRatio ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ a ha))
        ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ b hb))
        ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ c hc))
        ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ d hd)) := by
  have h : ∀ {v : Fin 2 → ℂ}, v ≠ 0 → (v 0, v 1) ≠ (0 : ℂ × ℂ) := fun {v} hv h0 =>
    hv (funext fun i => by fin_cases i <;> simp_all [Prod.ext_iff])
  simp only [equivProjectivization_symm_mk, DecoratedSimplex.crossRatio_eq_ratio]
  obtain ⟨r, hr, er⟩ := DecoratedSimplex.exists_smul_coord (h ha)
  obtain ⟨s, hs, es⟩ := DecoratedSimplex.exists_smul_coord (h hb)
  obtain ⟨t, ht, et⟩ := DecoratedSimplex.exists_smul_coord (h hc)
  obtain ⟨u, hu, eu⟩ := DecoratedSimplex.exists_smul_coord (h hd)
  conv_lhs => rw [er, es, et, eu]
  exact CrossRatioCocycle.ratio_smul _ _ _ _ hr hs ht hu

end Published3.Links.CrossRatio
