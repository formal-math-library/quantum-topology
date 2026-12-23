/-
Bands about circles dual to some circles of a system, holding all crossings of these.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Bands which hold the crossings of some circles

Bands about circles dual to some circles `b` of a system, each crossed by its circle alone in the
radius at the angle zero, whose middle holds all crossings of that circle with another system.

## Main definitions

* `FloerTheory.TorsionNonvanishing.IsCrossingBands`.

## Main results

* `FloerTheory.TorsionNonvanishing.IsCrossingBands.comp`: a diffeomorphism which keeps the circles,
  the crossings and the basepoint keeps the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}

/-- Disjoint bands `G` off `z`, the `i`th of which meets `b (idx i)` alone, in the radius at the
angle zero, and has all crossings of that circle with `a` below the height `r` on this radius. -/
structure IsCrossingBands (a b : Fin d → Circle → S) (z : S) (idx : Fin k → Fin d) (r : ℝ)
    (G : Fin k → ℝ × ℝ → S) : Prop where
  /-- The bands are bands. -/
  isBand : ∀ i, IsBand (G i)
  /-- They are disjoint. -/
  disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j
  /-- The basepoint is off them. -/
  ne_base : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z
  /-- Each meets one circle alone. -/
  eq_idx : ∀ i (p : ℝ × ℝ) j, |p.2| < 1 → G i p ∈ range (b j) → j = idx i
  /-- It meets it in a radius. -/
  mem_iff : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
    (G i p ∈ range (b (idx i)) ↔ ∃ l : ℤ, p.1 = l * (2 * π))
  /-- The crossings are in the middle. -/
  middle : ∀ i, ∀ x ∈ range (b (idx i)) ∩ circleSet a, ∃ t : ℝ, |t| < r ∧ x = G i (0, t)

namespace IsCrossingBands

variable {a b : Fin d → Circle → S} {z : S} {idx : Fin k → Fin d} {r : ℝ}
  {G : Fin k → ℝ × ℝ → S}

/-- The circles meet the bands in these radii. -/
theorem mem_circleSet_iff (h : IsCrossingBands a b z idx r G) {i : Fin k} {p : ℝ × ℝ}
    (hp : |p.2| < 1) : G i p ∈ circleSet b ↔ ∃ l : ℤ, p.1 = l * (2 * π) := by
  refine ⟨fun hm => ?_, fun hm => mem_iUnion_of_mem (idx i) ((h.mem_iff i p hp).2 hm)⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact (h.mem_iff i p hp).1 (h.eq_idx i p j hp hj ▸ hj)

/-- The radius at the angle zero is on the circle. -/
theorem radius_mem (h : IsCrossingBands a b z idx r G) (i : Fin k) {t : ℝ} (ht : |t| < 1) :
    G i (0, t) ∈ range (b (idx i)) :=
  (h.mem_iff i (0, t) ht).2 ⟨0, by simp⟩

/-- **Moving the bands.**  A diffeomorphism which fixes the basepoint, maps each circle onto
itself and fixes the crossings of the circles to be held keeps the bands. -/
theorem comp (h : IsCrossingBands a b z idx r G) (f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hz : f z = z)
    (hb : ∀ j, f '' range (b j) = range (b j))
    (hab : ∀ i, ∀ x ∈ range (b (idx i)) ∩ circleSet a, f x = x) :
    IsCrossingBands a b z idx r fun i => f ∘ G i where
  isBand i := ⟨f.contMDiff.comp (h.isBand i).contMDiff,
    fun s t => congrArg f ((h.isBand i).periodic s t),
    fun p hp => ((h.isBand i).isLocalDiffeomorphAt p hp).comp _ _ (f.isLocalDiffeomorph _),
    fun p q hp hq e => (h.isBand i).injective p q hp hq (f.injective e)⟩
  disjoint i j p q hp hq e := h.disjoint i j p q hp hq (f.injective e)
  ne_base i p hp e := h.ne_base i p hp (f.injective (e.trans hz.symm))
  eq_idx i p j hp hm := by
    rw [← hb j] at hm
    obtain ⟨y, hy, e⟩ := hm
    exact h.eq_idx i p j hp (f.injective e ▸ hy)
  mem_iff i p hp := by
    rw [← h.mem_iff i p hp]
    conv_lhs => rw [← hb, comp_apply]
    exact f.injective.mem_set_image
  middle i x hx := by
    obtain ⟨t, ht, e⟩ := h.middle i x hx
    exact ⟨t, ht, by rw [comp_apply, ← e, hab i x hx]⟩

end IsCrossingBands

end FloerTheory.TorsionNonvanishing

end
