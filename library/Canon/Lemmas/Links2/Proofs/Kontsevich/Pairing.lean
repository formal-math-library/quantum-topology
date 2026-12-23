import Canon.Bridge.Proofs.Kontsevich.Integral
import Canon.Published2.KontsevichIntegral.Levels
import Canon.Published2.KontsevichIntegral.Pairing

/-!
# Levels and pairings of the Kontsevich integral

The proof of the invariance of the Kontsevich integral works with the curves of a link, run through
with period one. For every link its noncritical levels, its domains of integration, its horizontal
chords, the signs of its points and the integrand of its pairings are the official ones; a point
with the parameter `s` has the parameter `2πs` on the official link.

## Main results

* `Published2.Links.Kontsevich.levels_eq`, `Published2.Links.Kontsevich.simplex_eq`
* `Published2.Links.Kontsevich.mem_chordsAt_iff`
* `Published2.Links.Kontsevich.downSign_eq`, `Published2.Links.Kontsevich.pairingWeight_eq`
-/

open scoped Manifold
open Real
open Kontsevich (periodOneCurve scalePoint scalePairing)

namespace Published2.Links.Kontsevich

variable {n m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The sign of a point of a link is the official one. -/
theorem downSign_eq (a : Fin n × ℝ) :
    Canon.Kontsevich.downSign (periodOneCurve L) a =
      KontsevichIntegral.descentSign L (a.1, 2 * π * a.2) :=
  _root_.Kontsevich.downSign_toPeriodOne L a

/-- The horizontal chords of a link at any height are the official ones. -/
theorem mem_chordsAt_iff (t : ℝ) (c : (Fin n × ℝ) × (Fin n × ℝ)) :
    c ∈ Canon.Kontsevich.chordsAt (periodOneCurve L) t ↔
      ((c.1.1, 2 * π * c.1.2), (c.2.1, 2 * π * c.2.2)) ∈ KontsevichIntegral.horizontalChords L t :=
  (_root_.Kontsevich.isChord_iff L t c).trans
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩, h₅⟩,
      fun ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- The levels of a link are the official noncritical levels. -/
theorem levels_eq : Canon.Kontsevich.levels (periodOneCurve L) = KontsevichIntegral.levels L := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  have hp (a : Fin n × ℝ) : scalePoint (a.1, a.2 / (2 * π)) = a :=
    Prod.ext rfl (mul_div_cancel₀ _ hc)
  ext t
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨⟨_, _, ha⟩, fun i s hs ↦ ?_⟩
    have h' := h (i, s / (2 * π)) (by rwa [_root_.Kontsevich.heightAt_toPeriodOne, hp (i, s)])
    rw [_root_.Kontsevich.heightSpeed_toPeriodOne, hp (i, s)] at h'
    exact right_ne_zero_of_mul h'
  · rintro ⟨⟨i, s, hs⟩, h⟩
    refine ⟨⟨(i, s / (2 * π)), by rwa [_root_.Kontsevich.heightAt_toPeriodOne, hp (i, s)]⟩,
      fun a ha ↦ ?_⟩
    rw [_root_.Kontsevich.heightSpeed_toPeriodOne]
    exact mul_ne_zero hc (h _ _ ha)

/-- In every degree the domain of integration is the official one. -/
theorem simplex_eq (m : ℕ) :
    Canon.Kontsevich.simplex (periodOneCurve L) m = KontsevichIntegral.domain L m := by
  rw [Canon.Kontsevich.simplex, levels_eq, KontsevichIntegral.domain]

/-- The integrand of every pairing of a link is the official one. -/
theorem pairingWeight_eq (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    Canon.Kontsevich.pairingWeight (periodOneCurve L) P = KontsevichIntegral.pairingWeight L
      fun j ↦ (((P j).1.1, 2 * π * (P j).1.2), ((P j).2.1, 2 * π * (P j).2.2)) :=
  _root_.Kontsevich.pairingWeight_toPeriodOne L P

end Published2.Links.Kontsevich
