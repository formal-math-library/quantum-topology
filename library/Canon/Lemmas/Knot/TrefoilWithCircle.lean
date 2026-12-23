/-
A trefoil and a separated circle need three maxima.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Standard
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.StandardCurves

/-!
# A trefoil with a circle

The link of the left trefoil and a circle far from it has at least three maxima of the height in
every Morse position, two on the trefoil and one on the circle.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Knot

/-- The trefoil curve and the circle `t ↦ (10 + cos t, 0, sin t)`. -/
def trefoilWithVerticalCircleCurve (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then trefoilCurve else xzCircle 10

/-- The circle stays away from the trefoil. -/
theorem trefoilCurve_ne_xzCircle (s t : ℝ) : trefoilCurve s ≠ xzCircle 10 t := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simp [trefoilCurve, xzCircle] at h0
  nlinarith [Real.neg_one_le_cos t, Real.cos_le_one (2 * s), Real.neg_one_le_cos (2 * s),
    Real.cos_le_one (3 * s), Real.neg_one_le_cos (3 * s)]

/-- The left trefoil together with a circle far from it. -/
def trefoilWithVerticalCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff trefoilWithVerticalCircleCurve
    (fun i => by
      fin_cases i
      · exact contDiff_trefoilCurve
      · exact contDiff_xzCircle 10)
    (fun i => by
      fin_cases i
      · exact periodic_trefoilCurve
      · exact periodic_xzCircle 10)
    (fun i t => by
      fin_cases i
      · exact deriv_trefoilCurve_ne_zero t
      · exact deriv_xzCircle_ne_zero 10 t)
    (fun i j s t h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, trefoilCurve_injective h⟩
      · exact absurd h (trefoilCurve_ne_xzCircle s t)
      · exact absurd h.symm (trefoilCurve_ne_xzCircle t s)
      · exact ⟨rfl, xzCircle_injective h⟩)

/-- Every Morse position of the trefoil with a circle has at least three maxima. -/
theorem three_le_encard_maxima_trefoilWithVerticalCircle
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : trefoilWithVerticalCircle.IsotopicB L) (hL : L.IsMorse) :
    3 ≤ {p | ∃ i t, L i t = p ∧ IsLocalMax (L.height i) t}.encard := by
  have hM := (Link.isMorse_iff_component L).1 hL
  have h0 : (trefoilWithVerticalCircle.component 0).IsotopicB (L.component 0) := h.component 0
  have hb0 : bridgeNumber (trefoilWithVerticalCircle.component 0) = 2 :=
    (congrArg bridgeNumber (Link.ext fun _ _ => rfl :
      trefoilWithVerticalCircle.component 0 = leftTrefoil)).trans bridgeNumber_leftTrefoil
  have hf0 := finite_heightMaxima _ (hM 0)
  have hf1 := finite_heightMaxima _ (hM 1)
  have h2 := bridgeNumber_le_of_isMorse h0 (hM 0) hf0.encard_eq_coe_toFinset_card
  have h1 := bridgeNumber_le_of_isMorse (h.component 1) (hM 1) hf1.encard_eq_coe_toFinset_card
  have h1' := (one_le_bridgeNumber (trefoilWithVerticalCircle.component 1)).trans h1
  have hdisj : Disjoint (heightMaxima (L.component 0)) (heightMaxima (L.component 1)) := by
    rw [Set.disjoint_left]
    rintro p ⟨s, rfl, -⟩ ⟨t, ht, -⟩
    simp only [Link.component_apply] at ht
    exact one_ne_zero (α := Fin 2) (L.injective ht).1
  have hset : {p | ∃ i t, L i t = p ∧ IsLocalMax (L.height i) t} =
      heightMaxima (L.component 0) ∪ heightMaxima (L.component 1) := by
    ext p
    constructor
    · rintro ⟨i, t, e, hmax⟩
      fin_cases i
      · exact Or.inl ⟨t, e, hmax⟩
      · exact Or.inr ⟨t, e, hmax⟩
    · rintro (⟨t, e, hmax⟩ | ⟨t, e, hmax⟩)
      · exact ⟨0, t, e, hmax⟩
      · exact ⟨1, t, e, hmax⟩
  rw [hset, Set.encard_union_eq hdisj, hf0.encard_eq_coe_toFinset_card,
    hf1.encard_eq_coe_toFinset_card, ← Nat.cast_add]
  exact_mod_cast (by omega : 3 ≤ hf0.toFinset.card + hf1.toFinset.card)

end Knot
