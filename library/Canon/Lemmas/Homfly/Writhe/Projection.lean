/-
The writhe of closed curves with the vertical field is the writhe of their projection.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Homfly.Writhe.Lift

/-!
# The writhe of the vertical field

If a plane diagram is the vertical projection of disjoint closed curves, then their writhe for the
vertical field is the writhe of the diagram: the band linking of two different curves is their
linking number, which counts the crossings of the one over the other, and that of a curve with
itself counts its self-crossings.

## Main results

* `Homfly.Writhe.writhe_vertical_eq`: the equality.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter GaussLinking
open Diagram (PlaneDiagram)
open scoped ContDiff Topology Manifold

/-- The vertical vector of framed curves is the unit vector of the third coordinate. -/
theorem vertical_eq : Homfly.vertical = Diagram.vertical := by
  ext i
  fin_cases i <;> simp [Homfly.vertical, Diagram.vertical]

/-- A term of the band linking of curves with the vertical field is the linking integral of the
first curve and the second one lifted by twice the amount. -/
theorem gaussLinking_sideCurve_vertical {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramed c fun _ _ => Homfly.vertical) (ε : ℝ) (i j : Fin n) :
    gaussLinking 1 (sideCurve c (fun _ _ => Homfly.vertical) (-ε) i)
        (sideCurve c (fun _ _ => Homfly.vertical) ε j) =
      Knot.linkingIntegral (h.link i) fun t => h.link j t + (2 * ε) • Diagram.vertical := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h1 := gaussLinking_comp_mul_left hπ (2 * Real.pi)
    (fun s => Knot.coords3 (h.link i s + (-ε) • Homfly.vertical))
    (fun t => Knot.coords3 (h.link j t + ε • Homfly.vertical))
  have h2 := gaussLinking_add_const (2 * Real.pi) (fun s => Knot.coords3 (h.link i s))
    (fun t => Knot.coords3 (h.link j t + (2 * ε) • Diagram.vertical))
    (Knot.coords3 ((-ε) • Diagram.vertical))
  rw [div_self hπ] at h1
  simp only [IsFramed.link_apply, mul_div_cancel_left₀ _ hπ] at h1
  rw [show sideCurve c (fun _ _ => Homfly.vertical) (-ε) i = fun s =>
      Knot.coords3 (c i s + (-ε) • Homfly.vertical) from rfl,
    show sideCurve c (fun _ _ => Homfly.vertical) ε j = fun t =>
      Knot.coords3 (c j t + ε • Homfly.vertical) from rfl, h1, Knot.linkingIntegral, ← h2]
  simp only [IsFramed.link_apply, vertical_eq, ← map_add]
  congr 1
  funext t
  congr 1
  module

/-- Lifting the second of two different curves by a small amount keeps their linking integral. -/
theorem exists_pos_linkingIntegral_lift {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramed c fun _ _ => Homfly.vertical) :
    ∃ u₀ > (0 : ℝ), ∀ i j, i ≠ j → ∀ u : ℝ, 0 ≤ u → u ≤ u₀ →
      Knot.linkingIntegral (h.link i) (fun t => h.link j t + u • Diagram.vertical) =
        Knot.linkingIntegral (h.link i) (h.link j) := by
  obtain ⟨u₀, hu₀, hne⟩ := h.exists_pos_sideCurve_ne
  refine ⟨u₀, hu₀, fun i j hij u hu hu' => ?_⟩
  have hC : ∀ k, ContDiff ℝ 2 fun s => Knot.coords3 (h.link k s) := fun k =>
    Knot.coords3.contDiff.comp (((h.contDiff k).of_le (by norm_cast)).comp
      (contDiff_id.div_const _))
  have := gaussLinking_eq_of_disjoint_on_uIcc (T := 2 * Real.pi)
    (c₁ := fun _ s => Knot.coords3 (h.link i s))
    (c₂ := fun w t => Knot.coords3 (h.link j t + w • Diagram.vertical))
    ((hC i).comp contDiff_snd)
    (Knot.coords3.contDiff.comp ((((h.contDiff j).of_le (by norm_cast)).comp
      (contDiff_snd.div_const _)).add (contDiff_fst.smul contDiff_const)))
    (fun _ s => by rw [(h.link).periodic i s]) (fun w t => by
      rw [(h.link).periodic j t]) (u := u) (u' := 0) fun w hw s t e => ?_
  · simpa [Knot.linkingIntegral] using this
  · rw [uIcc_of_ge hu] at hw
    have e' := Knot.coords3_injective e
    simp only [IsFramed.link_apply] at e'
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hij (h.inj i j _ _ (by simpa using e')).1
    · refine hne 0 w (by simpa using hu₀.le) (by rw [abs_of_nonneg hw.1]; exact hw.2.trans hu')
        hw0.symm i j (s / (2 * Real.pi)) (t / (2 * Real.pi)) ?_
      simp only [sideCurve, zero_smul, add_zero, vertical_eq]
      rw [e']

/-- **The writhe of the vertical field is the writhe of the projection.** -/
theorem writhe_vertical_eq {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramed c fun _ _ => Homfly.vertical) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf h.link) :
    writhe c (fun _ _ => Homfly.vertical) = D.writhe := by
  obtain ⟨u₀, hu₀, hcross⟩ := exists_pos_linkingIntegral_lift h
  choose w hw hself using fun i => hD.exists_pos_linkingIntegral_self_add_vertical i
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε ≤ u₀ ∧ ∀ i, 2 * ε < w i := by
    have hnear : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact eventually_mem_nhdsWithin.and ((hnear.eventually_le_const hu₀).and
      (eventually_all.2 fun i => hnear.eventually_lt_const (hw i)))
  refine writhe_eq ?_
  filter_upwards [hev] with ε ⟨hε, hεu, hεw⟩
  rw [D.writhe_eq_sum_overCrossings, Fintype.sum_prod_type]
  simp only [bandLinking, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gaussLinking_sideCurve_vertical h]
  rcases eq_or_ne i j with rfl | hij
  · exact hself i _ (by linarith) (hεw i)
  · rw [hcross i j hij _ (by linarith) hεu, hD.linkingIntegral_eq_over hij,
      D.overCrossings_of_ne hij]

end Homfly.Writhe
