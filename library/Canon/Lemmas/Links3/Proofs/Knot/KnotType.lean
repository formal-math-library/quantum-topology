import Canon.Lemmas.SharedLemmasB.Proofs.KnotTypes

/-!
# The type of a knot

The official type `KnotType.mk k` is that of a map `k` of the circle into `ℝ³`. A knot of period one
is a closed curve `t ↦ K.curve t`, and `Canon.Knot.type K` is its class up to ambient isotopy. The
two sets of knot types are identified, and a map of the circle and the closed curve
`t ↦ k (exp (2πit))` have corresponding types.

## Main results

* `Published3.Links.existsUnique_knotTypeEquiv`
-/

open Real

namespace Published3.Links

/-- **Knot types agree.** There is exactly one bijection between the two sets of knot types under
which the type of every map `k` of the circle is the type of the knot of period one that runs
through `k` once, anticlockwise. -/
theorem existsUnique_knotTypeEquiv : ∃! e : KnotType ≃ Canon.KnotType,
    ∀ (k : ParametrizedKnot) (K : Canon.Knot), (∀ t, K.curve t = k (Circle.exp (2 * π * t))) →
      e (KnotType.mk k) = K.type := by
  obtain ⟨e, he, hu⟩ := SharedLemmasB.existsUnique_knotTypeEquiv
  refine ⟨e, fun k K hK => ?_, fun e' he' => hu e' fun K => he' _ _ fun t => ?_⟩
  · rw [← Knot.Link.knotType_toLink, he]
    refine Canon.Knot.type_eq_of_curve_eq (funext fun t => ?_)
    rw [hK, Knot.Link.toPeriodOneKnot_curve]
    rfl
  · rw [Knot.Link.toPeriodOneKnot_curve, Knot.Link.toParametrizedKnot_exp]

end Published3.Links
