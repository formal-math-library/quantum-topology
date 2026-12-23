/-
The surfaces swept out by a circle that gets a kink, as isotopies.
-/
import Canon.Lemmas.Knot.Cobordism.KinkPath
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Links3.Knot.TraceSlice
import Canon.Published3.LinkCobordism.Slice

/-!
# A circle that gets a kink

The knots `Knot.kinkLink κ` move, as `κ` goes from `0` to `1`, only over a round disc of the plane,
and no kink is made before `κ = 1 / 2`.

## Main results

* `Knot.LinkCobordism.isIsotopyPiece_of_levels`: the surface swept out by a smooth family of links
  is an isotopy.
* `Knot.isIsotopyPiece_kinkTrace`, `Knot.isIsotopyPiece_kinkTouchTrace`: two examples.
* `Knot.mem_kinkLink_iff_of_notMem`: the knots move only over a disc.
-/

open scoped Manifold ContDiff

open Diagram Published3.LinkCobordism

noncomputable section

namespace Knot

/-- A link cobordism whose levels are the links of a smooth family, at the times before `0` the
first link with its components numbered in any way, is an isotopy between any two times. -/
theorem LinkCobordism.isIsotopyPiece_of_levels {n n₀ n₁ : ℕ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (S : LinkCobordism K K') (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, Φ t i s = K j s) {a b : ℝ} (hab : a ≤ b) :
    IsIsotopyPiece S a b Φ :=
  ⟨hab, fun i => (continuous_prodMk_deriv_of_family hΦ i).continuousOn, fun t _ =>
    ⟨hS t, fun i s => S.exists_isPositiveChart_of_levels hΦ hS h0 t i s⟩⟩

/-- The surface swept out by a circle that gets a kink is an isotopy. -/
theorem isIsotopyPiece_kinkTrace {a b : ℝ} (hab : a ≤ b) :
    IsIsotopyPiece kinkTrace a b kinkFamily :=
  kinkTrace.isIsotopyPiece_of_levels contDiff_kinkFamily (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by
      rw [kinkFamily_of_le (by linarith), kinkFamily_of_le (by norm_num)]⟩) hab

/-- The surface swept out by a circle that almost gets a kink, and comes back, is an isotopy. -/
theorem isIsotopyPiece_kinkTouchTrace {a b : ℝ} (hab : a ≤ b) :
    IsIsotopyPiece kinkTouchTrace a b fun t => kinkLink (kinkTouch t) :=
  kinkTouchTrace.isIsotopyPiece_of_levels
    (fun _ => contDiff_kinkSpaceCurve_comp (contDiff_kinkTouch.comp contDiff_fst) contDiff_snd)
    (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by
      rw [kinkTouch_of_le (by linarith), kinkTouch_of_le (by norm_num)]⟩) hab

/-- The knots move only over a round disc. -/
theorem mem_kinkLink_iff_of_notMem {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : vertProj x ∉ Metric.closedBall Witness.kinkCentre (197 / 100)) :
    x ∈ (kinkLink κ).carrier ↔ x ∈ (kinkLink 0).carrier := by
  simp only [Link.mem_carrier]
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨h2, h3⟩ := kinkLink_disc h0 h1 i s
    exact ⟨i, s, (h2 fun h => hx (h3 h)).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, s, (kinkLink_disc h0 h1 i s).1 hx⟩

end Knot
