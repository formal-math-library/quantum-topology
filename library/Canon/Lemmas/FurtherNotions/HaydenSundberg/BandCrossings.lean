/-
The crossings of a link and of the link after a band in a placed window.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowFrame

/-!
# The crossings after a band

A band in a window adds no crossing and removes none: over the window lie two parallel strands at
one height before the band, and two turns at this height after it.

## Main results

* `FurtherNotions.HaydenSundberg.crossings_eq_of_isWindowTop`.
* `FurtherNotions.HaydenSundberg.notMem_crossings_of_window`.
-/

open scoped Manifold
open Diagram FarFloer.HaydenSundberg TopologicalFour.BallSurfaces

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {n m : ℕ} {c z : ℝ} {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {D : PlaneDiagram n} {D' : PlaneDiagram m}

/-- The projection of a placed link, in the coordinates of the window. -/
theorem apply_eq_of_isProjectionOf_placedLink (hD : D.IsProjectionOf (placedLink e z L)) (i : Fin n)
    (t : ℝ) : D i t = e (vertProj (L i t)) := by
  rw [hD.1, placedLink_apply, vertProj_windowPlacement]

/-- The crossings of the projection of a placed link are the shadows of two of its points. -/
theorem mem_crossings_placedLink_iff (hD : D.IsProjectionOf (placedLink e z L))
    {p : EuclideanSpace ℝ (Fin 2)} : p ∈ D.crossings ↔
      ∃ x ∈ L.carrier, ∃ y ∈ L.carrier, x ≠ y ∧ e (vertProj x) = p ∧ e (vertProj y) = p := by
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    exact ⟨L i s, Knot.Link.apply_mem_carrier L i s, L j t, Knot.Link.apply_mem_carrier L j t,
      fun h => hne (L.injective h), by rw [← hs, apply_eq_of_isProjectionOf_placedLink hD],
      by rw [← ht, apply_eq_of_isProjectionOf_placedLink hD]⟩
  · rintro ⟨x, hx, y, hy, hxy, hpx, hpy⟩
    obtain ⟨i, s, rfl⟩ := (mem_carrier_iff L).1 hx
    obtain ⟨j, t, rfl⟩ := (mem_carrier_iff L).1 hy
    refine ⟨i, j, s, t, by rw [← hpx, apply_eq_of_isProjectionOf_placedLink hD],
      by rw [← hpy, apply_eq_of_isProjectionOf_placedLink hD], ?_⟩
    rintro ⟨rfl, k, hk⟩
    refine hxy ?_
    rw [← (L.periodic i).sub_int_mul_eq k, ← hk, sub_sub_cancel]

/-- No crossing lies over the window. -/
theorem notMem_crossings_of_window (hL : IsBandWindow L c)
    (hD : D.IsProjectionOf (placedLink e z L)) {x : EuclideanSpace ℝ (Fin 3)} (h0 : |x 0| ≤ 1)
    (h1 : |x 1| ≤ 3 / 2) : e (vertProj x) ∉ D.crossings := by
  rw [mem_crossings_placedLink_iff hD]
  rintro ⟨y, hy, y', hy', hne, hyx, hyx'⟩
  have key : ∀ y ∈ L.carrier, e (vertProj y) = e (vertProj x) → y = point (x 0) (x 1) 0 := by
    intro y hy h
    have h' := e.injective h
    have e0 : y 0 = x 0 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
    have e1 : y 1 = x 1 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
    obtain ⟨e2, -⟩ := hL.window y hy (by rwa [e0]) (by rwa [e1])
    ext k
    fin_cases k <;> simp [e0, e1, e2]
  exact hne ((key y hy hyx).trans (key y' hy' hyx').symm)

/-- **A band keeps the crossings.** -/
theorem crossings_eq_of_isWindowTop (hL : IsBandWindow L c) (hK : IsWindowTop L c K)
    (hD : D.IsProjectionOf (placedLink e z L)) (hD' : D'.IsProjectionOf (placedLink e z K)) :
    D'.crossings = D.crossings := by
  ext p
  rw [mem_crossings_placedLink_iff hD, mem_crossings_placedLink_iff hD']
  -- two points over one place of the middle of the window are equal
  have hmid : ∀ x y : EuclideanSpace ℝ (Fin 3), ¬ (c < |x 0| ∨ 3 / 5 < |x 1|) →
      e (vertProj x) = p → e (vertProj y) = p →
      ((x ∈ L.carrier ∧ y ∈ L.carrier) ∨ (x ∈ K.carrier ∧ y ∈ K.carrier)) → x = y := by
    intro x y h hx hy hxy
    rw [not_or, not_lt, not_lt] at h
    have h' := e.injective (hy.trans hx.symm)
    have e0 : y 0 = x 0 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
    have e1 : y 1 = x 1 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
    have hc1 := hL.c_lt.le
    have key : x 2 = 0 ∧ y 2 = 0 := by
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨(hL.window x hx (h.1.trans hc1) (by linarith [h.2])).1,
          (hL.window y hy (by rw [e0]; exact h.1.trans hc1) (by rw [e1]; linarith [h.2])).1⟩
      · rw [hK.mem_carrier] at hx hy
        exact ⟨((hL.mem_windowCarrier_iff_of_mem_unitSquare 1 (h.1.trans hc1)
            (by linarith [h.2])).1 hx).1,
          ((hL.mem_windowCarrier_iff_of_mem_unitSquare 1 (by rw [e0]; exact h.1.trans hc1)
            (by rw [e1]; linarith [h.2])).1 hy).1⟩
    ext k
    fin_cases k
    exacts [e0.symm, e1.symm, key.1.trans key.2.symm]
  have hout : ∀ x y : EuclideanSpace ℝ (Fin 3), x ≠ y → e (vertProj x) = p → e (vertProj y) = p →
      ((x ∈ L.carrier ∧ y ∈ L.carrier) ∨ (x ∈ K.carrier ∧ y ∈ K.carrier)) →
      (x ∈ K.carrier ↔ x ∈ L.carrier) := by
    intro x y hne hx hy h
    by_cases ho : c < |x 0| ∨ 3 / 5 < |x 1|
    · rw [hK.mem_carrier]
      exact hL.mem_windowCarrier_iff_of_outside (p := (x, 1)) ho
    · exact absurd (hmid x y ho hx hy h) hne
  constructor
  · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
    exact ⟨x, (hout x y hne hxp hyp (.inr ⟨hx, hy⟩)).1 hx, y,
      (hout y x hne.symm hyp hxp (.inr ⟨hy, hx⟩)).1 hy, hne, hxp, hyp⟩
  · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
    exact ⟨x, (hout x y hne hxp hyp (.inl ⟨hx, hy⟩)).2 hx, y,
      (hout y x hne.symm hyp hxp (.inl ⟨hy, hx⟩)).2 hy, hne, hxp, hyp⟩

end FurtherNotions.HaydenSundberg

end
