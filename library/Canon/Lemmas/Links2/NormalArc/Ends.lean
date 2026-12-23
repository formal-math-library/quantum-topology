/-
The ends of a normal arc in a triangle.
-/
import Canon.Published2.NormalArc
import Mathlib.Topology.Order.IntermediateValue

/-!
# The ends of a normal arc

Whichever way an arc in the triangle is run through, it starts and finishes at its ends.  So a path
that runs once along an arc shows whether the arc is normal.
-/

open Set Topology

namespace Published2.NormalArc

/-- A continuous bijection of the interval onto itself fixes its ends or exchanges them. -/
theorem ends_of_bijective {φ : unitInterval → unitInterval} (hc : Continuous φ)
    (hb : Function.Bijective φ) : φ 0 = 0 ∧ φ 1 = 1 ∨ φ 0 = 1 ∧ φ 1 = 0 := by
  obtain ⟨s, hs⟩ := hb.2 0
  obtain ⟨t, ht⟩ := hb.2 1
  rcases hc.strictMono_of_inj hb.1 with h | h
  · exact .inl ⟨bot_unique ((h.monotone (bot_le (a := s))).trans hs.le),
      top_unique (ht.ge.trans (h.monotone (le_top (a := t))))⟩
  · exact .inr ⟨top_unique (ht.ge.trans (h.antitone (bot_le (a := t)))),
      bot_unique ((h.antitone (le_top (a := s))).trans hs.le)⟩

/-- **A path along a normal arc**: the range of an embedded path is a normal arc exactly when the
path meets the sides of the triangle in its two ends only, and these lie in the interiors of two
different sides. -/
theorem isNormalArc_range_iff {γ : unitInterval → stdSimplex ℝ (Fin 3)} (hγ : IsEmbedding γ) :
    IsNormalArc (range γ) ↔ (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧
      ∃ i j, i ≠ j ∧ (∀ k, γ 0 k = 0 ↔ k = i) ∧ ∀ k, γ 1 k = 0 ↔ k = j := by
  refine ⟨?_, fun ⟨hb, h⟩ => ⟨γ, hγ, rfl, hb, h⟩⟩
  rintro ⟨δ, hδ, hr, hb, i, j, hij, hi, hj⟩
  choose φ hφ using fun t => (hr ▸ mem_range_self t : γ t ∈ range δ)
  have hφc : Continuous φ := hδ.continuous_iff.2 ((funext hφ : δ ∘ φ = γ) ▸ hγ.continuous)
  have hφb : Function.Bijective φ := by
    refine ⟨fun s t h => hγ.injective (by rw [← hφ, ← hφ, h]), fun s => ?_⟩
    obtain ⟨t, ht⟩ := (hr ▸ mem_range_self s : δ s ∈ range γ)
    exact ⟨t, hδ.injective ((hφ t).trans ht)⟩
  have hφb' : ∀ t, (∃ k, γ t k = 0) ↔ φ t = 0 ∨ φ t = 1 := fun t => by rw [← hφ, hb]
  rcases ends_of_bijective hφc hφb with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨fun t => ?_, i, j, hij, fun k => ?_, fun k => ?_⟩
    · rw [hφb', hφb.1.eq_iff' h0, hφb.1.eq_iff' h1]
    · rw [← hφ, h0, hi]
    · rw [← hφ, h1, hj]
  · refine ⟨fun t => ?_, j, i, hij.symm, fun k => ?_, fun k => ?_⟩
    · rw [hφb', hφb.1.eq_iff' h0, hφb.1.eq_iff' h1, or_comm]
    · rw [← hφ, h0, hj]
    · rw [← hφ, h1, hi]

end Published2.NormalArc
