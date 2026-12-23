/-
Diagrams of three knots in sum position: the code of the sum is the connected sum of the codes.
-/
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Diagram.PlaneSum
import Canon.Lemmas.Knot.SumProjection

/-!
# Diagrams of a connected sum of knots

Three knots in sum position (`Knot.IsSumPosition`) with regular vertical projections are seen from
above as a sum of plane diagrams (`Diagram.PlaneDiagram.IsPlaneSum`): the first summand crosses
itself only on the left of the line `x = 0`, the second only on its right, and the sum follows the
first on the left and the second on the right.  Hence a connected sum of knots has a diagram that
is the connected sum (`Diagram.PD.connectSum`) of a diagram of the first summand and a diagram of
the second one.

## Main results

* `Knot.IsSumPosition.isPlaneSum`: the vertical projections of three knots in sum position.
* `Knot.IsSumPosition.exists_codes`: three knots of `ℝ³` in sum position have diagrams `P₁`, `P₂`
  and `P₁.connectSum a P₂ b`; if one of the two codes has no crossing, the other one is a diagram
  of the sum.
* `Knot.IsSphereConnectedSum.exists_codes`: the same for a connected sum of knots of the 3-sphere.
-/

open scoped Manifold ContDiff

namespace Knot

open Diagram

/-- The vertical projection of a right-capped curve has its double points on the left: if two
different parameter points have the same projection, the first of them has `cos s < 0`. -/
theorem IsRightCapped.cos_neg_of_vertProj_eq {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRightCapped f) {s t : ℝ} (he : vertProj (f s) = vertProj (f t))
    (hne : ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) : Real.cos s < 0 := by
  by_contra hcon
  rw [not_lt] at hcon
  have e0 : (f s) 0 = (f t) 0 := by simpa [vertProj] using congrArg (fun p => p 0) he
  have e1 : (f s) 1 = (f t) 1 := by simpa [vertProj] using congrArg (fun p => p 1) he
  have hs := h.eq_circle hcon
  have ht : 0 ≤ Real.cos t := by
    by_contra hc
    rw [not_le] at hc
    have := h.apply_zero_neg hc
    rw [← e0, hs] at this
    simp at this
    linarith
  rw [hs, h.eq_circle ht] at e0 e1
  exact hne (exists_int_sub_eq_of_cos_eq_of_sin_eq (by simpa using e0) (by simpa using e1))

/-- The vertical projection of a left-capped curve has its double points on the right: if two
different parameter points have the same projection, the first of them has `cos s > 0`. -/
theorem IsLeftCapped.cos_pos_of_vertProj_eq {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsLeftCapped f) {s t : ℝ} (he : vertProj (f s) = vertProj (f t))
    (hne : ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) : 0 < Real.cos s := by
  by_contra hcon
  rw [not_lt] at hcon
  have e0 : (f s) 0 = (f t) 0 := by simpa [vertProj] using congrArg (fun p => p 0) he
  have e1 : (f s) 1 = (f t) 1 := by simpa [vertProj] using congrArg (fun p => p 1) he
  have hs := h.eq_circle hcon
  have ht : Real.cos t ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have := h.apply_zero_pos hc
    rw [← e0, hs] at this
    simp at this
    linarith
  rw [hs, h.eq_circle ht] at e0 e1
  exact hne (exists_int_sub_eq_of_cos_eq_of_sin_eq (by simpa using e0) (by simpa using e1))

/-- The vertical projection of the sum of a sum position has its double points on the left of the
line `x = 0` or on its right: two different parameter points with the same projection lie both in
the open left half of the circle or both in the open right half. -/
theorem IsSumPosition.cos_neg_or_cos_pos_of_vertProj_eq {f₁ f₂ f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition f₁ f₂ f) {s t : ℝ} (he : vertProj (f s) = vertProj (f t))
    (hne : ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) :
    (Real.cos s < 0 ∧ Real.cos t < 0) ∨ (0 < Real.cos s ∧ 0 < Real.cos t) := by
  have e0 : (f s) 0 = (f t) 0 := by simpa [vertProj] using congrArg (fun p => p 0) he
  have e1 : (f s) 1 = (f t) 1 := by simpa [vertProj] using congrArg (fun p => p 1) he
  rcases lt_trichotomy (Real.cos s) 0 with hs | hs | hs
  · refine Or.inl ⟨hs, ?_⟩
    by_contra hc
    rw [not_lt, ← h.apply_zero_nonneg_iff, ← e0, h.apply_zero_nonneg_iff] at hc
    linarith
  · exfalso
    have ht : Real.cos t = 0 := by
      rw [← h.apply_zero_eq_zero_iff, ← e0, h.apply_zero_eq_zero_iff]
      exact hs
    rw [h.eq_circle hs, h.eq_circle ht] at e0 e1
    exact hne (exists_int_sub_eq_of_cos_eq_of_sin_eq (by simpa using e0) (by simpa using e1))
  · refine Or.inr ⟨hs, ?_⟩
    by_contra hc
    rw [not_lt, ← h.apply_zero_nonpos_iff, ← e0, h.apply_zero_nonpos_iff] at hc
    linarith

end Knot

namespace Diagram

namespace PlaneDiagram

/-- Let the knot `k` follow the knot `k₀` over an open set `S` of parameters that contains all
the parameters at which the vertical projection `D₀` of `k₀` passes through a crossing.  Then the
vertical projection `D` of `k` passes through a crossing at each of these parameters, and agrees
there with `D₀` in its point, its tangent vector and its overcrossing. -/
theorem IsProjectionOf.agree_of_eqOn
    {k₀ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D₀ D : PlaneDiagram 1} (h₀ : D₀.IsProjectionOf k₀) (hD : D.IsProjectionOf k) {S : Set ℝ}
    (hS : IsOpen S) (heq : ∀ t ∈ S, k 0 t = k₀ 0 t)
    (hcr : ∀ t, D₀ 0 t ∈ D₀.crossings → t ∈ S) {t : ℝ} (ht : D₀ 0 t ∈ D₀.crossings) :
    D 0 t ∈ D.crossings ∧ D 0 t = D₀ 0 t ∧ deriv (D 0) t = deriv (D₀ 0) t ∧
      (D.IsOver 0 t ↔ D₀.IsOver 0 t) := by
  have e : ∀ u ∈ S, D 0 u = D₀ 0 u := fun u hu => by rw [hD.1, h₀.1, heq u hu]
  obtain ⟨j, s, hs, hne⟩ := D₀.exists_not_sameParam_of_mem_crossings ht
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hs' : D₀ 0 s ∈ D₀.crossings := by
    rw [hs]
    exact ht
  have htS := hcr t ht
  have hsS := hcr s hs'
  have est : D 0 t = D 0 s := by rw [e t htS, e s hsS, hs]
  refine ⟨D.mem_crossings est hne, e t htS, ?_, ?_⟩
  · exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hS.mem_nhds htS) e)
  · rw [hD.2 0 0 t s est hne, h₀.2 0 0 t s hs.symm hne, heq t htS, heq s hsS]

end PlaneDiagram

end Diagram

namespace Knot

open Diagram

/-- **The projections of a sum position.**  Let three knots of `ℝ³` in sum position be projected
vertically onto the plane diagrams `D₁`, `D₂` and `D`.  Then `D` is made of `D₁` and `D₂` side by
side: `D₁` has its crossings at parameters of the open left half of the circle, `D₂` at parameters
of the open right half, and the crossings of `D` are those of `D₁` and those of `D₂`, met at the
same parameters, with the same tangent vectors and the same overcrossings. -/
theorem IsSumPosition.isPlaneSum
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D₁ D₂ D : PlaneDiagram 1} (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0))
    (h₁ : D₁.IsProjectionOf k₁) (h₂ : D₂.IsProjectionOf k₂) (hD : D.IsProjectionOf k) :
    D₁.IsPlaneSum D₂ D := by
  have hcr₁ : ∀ t, D₁ 0 t ∈ D₁.crossings → Real.cos t < 0 := by
    intro t ht
    obtain ⟨j, s, hs, hne⟩ := D₁.exists_not_sameParam_of_mem_crossings ht
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [h₁.1, h₁.1] at hs
    exact h.1.cos_neg_of_vertProj_eq hs.symm fun hm => hne ⟨rfl, hm⟩
  have hcr₂ : ∀ t, D₂ 0 t ∈ D₂.crossings → 0 < Real.cos t := by
    intro t ht
    obtain ⟨j, s, hs, hne⟩ := D₂.exists_not_sameParam_of_mem_crossings ht
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [h₂.1, h₂.1] at hs
    exact h.2.1.cos_pos_of_vertProj_eq hs.symm fun hm => hne ⟨rfl, hm⟩
  have a₁ := fun t (ht : D₁ 0 t ∈ D₁.crossings) =>
    h₁.agree_of_eqOn hD (isOpen_lt Real.continuous_cos continuous_const)
      (fun u (hu : Real.cos u < 0) => h.2.2.2 u hu.le) hcr₁ ht
  have a₂ := fun t (ht : D₂ 0 t ∈ D₂.crossings) =>
    h₂.agree_of_eqOn hD (isOpen_lt continuous_const Real.continuous_cos)
      (fun u (hu : 0 < Real.cos u) => h.2.2.1 u hu.le) hcr₂ ht
  refine ⟨hcr₁, hcr₂, fun t => ⟨fun ht => ?_, ?_⟩, fun t ht => (a₁ t ht).2, fun t ht => (a₂ t ht).2⟩
  · obtain ⟨j, s, hs, hne⟩ := D.exists_not_sameParam_of_mem_crossings ht
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hD.1, hD.1] at hs
    rcases h.cos_neg_or_cos_pos_of_vertProj_eq hs.symm fun hm => hne ⟨rfl, hm⟩ with
      ⟨ct, cs⟩ | ⟨ct, cs⟩
    · refine Or.inl (D₁.mem_crossings (j := 0) (t := s) ?_ hne)
      rw [h₁.1, h₁.1, ← h.2.2.2 t ct.le, ← h.2.2.2 s cs.le]
      exact hs.symm
    · refine Or.inr (D₂.mem_crossings (j := 0) (t := s) ?_ hne)
      rw [h₂.1, h₂.1, ← h.2.2.1 t ct.le, ← h.2.2.1 s cs.le]
      exact hs.symm
  · rintro (ht | ht)
    · exact (a₁ t ht).1
    · exact (a₂ t ht).1

/-- **Diagrams of a connected sum.**  Three knots of `ℝ³` in sum position have diagrams as
follows: the first summand has a diagram `(P₁, o₁)` and the second a diagram `(P₂, o₂)` such that
the sum has the diagram `P₁.connectSum a P₂ b`, the connected sum of the two codes along an arc
that leaves a crossing of `P₁` at `a` and an arc that leaves a crossing of `P₂` at `b`, with the
directions of the two codes; unless one of the two codes has no crossing, in which case the other
one is a diagram of the sum. -/
theorem IsSumPosition.exists_codes
    (k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    ∃ (P₁ P₂ : PD) (o₁ : P₁.Orientation) (o₂ : P₂.Orientation),
      P₁.IsDiagramOf o₁ k₁ ∧ P₂.IsDiagramOf o₂ k₂ ∧
        ((P₁.numCrossings = 0 ∧ P₂.IsDiagramOf o₂ k) ∨
          (P₂.numCrossings = 0 ∧ P₁.IsDiagramOf o₁ k) ∨
          ∃ (a : P₁.Dart) (b : P₂.Dart) (ha : o₁.out a = true) (hb : o₂.out b = true),
            (P₁.connectSum a P₂ b).IsDiagramOf (o₁.connectSum o₂ (ha.trans hb.symm)) k) := by
  obtain ⟨k₁', k₂', k', D₁, D₂, D, i₁, i₂, i, hsum, hD₁, hD₂, hD⟩ :=
    h.exists_isotopic_isProjectionOf
  obtain ⟨P₁, o₁, hP₁⟩ := PD.exists_presents D₁
  obtain ⟨P₂, o₂, hP₂⟩ := PD.exists_presents D₂
  have hps := hsum.isPlaneSum hD₁ hD₂ hD
  refine ⟨P₁, P₂, o₁, o₂, ⟨D₁, hP₁, k₁', i₁, hD₁⟩, ⟨D₂, hP₂, k₂', i₂, hD₂⟩, ?_⟩
  by_cases hn₁ : P₁.numCrossings = 0
  · refine Or.inl ⟨hn₁, D, hps.presents_right ?_ hP₂, k', i, hD⟩
    rw [← D₁.crossingNumber_eq_zero_iff, ← hP₁.numCrossings_eq, hn₁]
  by_cases hn₂ : P₂.numCrossings = 0
  · refine Or.inr (Or.inl ⟨hn₂, D, hps.presents_left ?_ hP₁, k', i, hD⟩)
    rw [← D₂.crossingNumber_eq_zero_iff, ← hP₂.numCrossings_eq, hn₂]
  obtain ⟨a, b, ha, hb, hP⟩ := hps.exists_presents_connectSum hP₁ hP₂ hn₁ hn₂
  exact Or.inr (Or.inr ⟨a, b, ha, hb, D, hP, k', i, hD⟩)

/-- **Diagrams of a connected sum in the 3-sphere.**  Let the knot `K` of the 3-sphere be a
connected sum of the knots `K₁` and `K₂`.  Then `K₁` has a diagram `(P₁, o₁)` and `K₂` a diagram
`(P₂, o₂)` such that `K` has the diagram `P₁.connectSum a P₂ b`, the connected sum of the two
codes along an arc that leaves a crossing of `P₁` at `a` and an arc that leaves a crossing of `P₂`
at `b`; unless one of the two codes has no crossing, in which case the other one is a diagram of
`K`. -/
theorem IsSphereConnectedSum.exists_codes
    {K₁ K₂ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) :
    ∃ (P₁ P₂ : PD) (o₁ : P₁.Orientation) (o₂ : P₂.Orientation),
      P₁.IsDiagramOfSphere o₁ K₁ ∧ P₂.IsDiagramOfSphere o₂ K₂ ∧
        ((P₁.numCrossings = 0 ∧ P₂.IsDiagramOfSphere o₂ K) ∨
          (P₂.numCrossings = 0 ∧ P₁.IsDiagramOfSphere o₁ K) ∨
          ∃ (a : P₁.Dart) (b : P₂.Dart) (ha : o₁.out a = true) (hb : o₂.out b = true),
            (P₁.connectSum a P₂ b).IsDiagramOfSphere (o₁.connectSum o₂ (ha.trans hb.symm)) K) := by
  obtain ⟨k₁, k₂, k, hK₁, hK₂, hK, k₁', k₂', k', j₁, j₂, j, hpos⟩ := h
  obtain ⟨P₁, P₂, o₁, o₂, hP₁, hP₂, hP⟩ := IsSumPosition.exists_codes k₁' k₂' k' hpos
  have up : ∀ {P : PD} {o : P.Orientation}, P.IsDiagramOf o k' → P.IsDiagramOfSphere o K :=
    fun hQ => (hQ.of_isotopic j).toSphere.of_isotopic hK.symm
  refine ⟨P₁, P₂, o₁, o₂, (hP₁.of_isotopic j₁).toSphere.of_isotopic hK₁.symm,
    (hP₂.of_isotopic j₂).toSphere.of_isotopic hK₂.symm, ?_⟩
  rcases hP with ⟨hn, hQ⟩ | ⟨hn, hQ⟩ | ⟨a, b, ha, hb, hQ⟩
  · exact Or.inl ⟨hn, up hQ⟩
  · exact Or.inr (Or.inl ⟨hn, up hQ⟩)
  · exact Or.inr (Or.inr ⟨a, b, ha, hb, up hQ⟩)

end Knot
