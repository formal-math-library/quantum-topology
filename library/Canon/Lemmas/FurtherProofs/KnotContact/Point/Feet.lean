/-
The chords between a knot and a point off it.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.KnotContact.OvalChords

/-!
# Chords between a knot and a point

The chords to a knot from a point off it, and back, are the segments to the critical points of the
distance.

## Main results

* `KnotContact.exists_linkChord`: the two chords over a critical point.
* `KnotContact.LinkChord.IsToKnot.exists_parameter`,
  `KnotContact.LinkChord.IsFromKnot.exists_parameter`: the critical point and the degree of a chord.
-/

open scoped RealInnerProductSpace

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- Over a critical point of the distance there is a chord to the knot and one back. -/
theorem exists_linkChord {s : ℝ} (hs : K 0 s ≠ p) (h : ⟪K 0 s - p, deriv (K 0) s⟫ = 0) :
    (∃ c : LinkChord K p, c.IsToKnot ∧ c.finish.1 = K 0 s) ∧
      ∃ c : LinkChord K p, c.IsFromKnot ∧ c.start.1 = K 0 s := by
  have h0 := norm_pos_iff.2 (sub_ne_zero.2 hs)
  have hn : ‖‖K 0 s - p‖⁻¹ • (K 0 s - p)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have ho : ⟪‖K 0 s - p‖⁻¹ • (K 0 s - p), deriv (K 0) s⟫ = 0 := by
    rw [real_inner_smul_left, h, mul_zero]
  have hl := smul_inv_smul₀ h0.ne' (K 0 s - p)
  generalize ‖K 0 s - p‖⁻¹ • (K 0 s - p) = v at hn ho hl
  have hK : reebFlow ‖K 0 s - p‖ (p, v) ∈ unitConormal K := ⟨s, by simp [reebFlow, hl], hn, ho⟩
  have hK' : ((K 0 s, -v) : Phase) ∈ unitConormal K :=
    ⟨s, rfl, by simpa using hn, by simpa using ho⟩
  have hp : reebFlow ‖K 0 s - p‖ (K 0 s, -v) ∈ unitFibre p :=
    ⟨by simp [reebFlow, hl], by simpa [reebFlow] using hn⟩
  exact ⟨⟨⟨(p, v), _, h0, .inr ⟨rfl, hn⟩, .inl hK⟩, ⟨⟨rfl, hn⟩, hK⟩, by
    simp [LinkChord.finish, reebFlow, hl]⟩, ⟨(K 0 s, -v), _, h0, .inl hK', .inr hp⟩, ⟨hK', hp⟩, rfl⟩

/-- A chord to the knot ends at a critical point of the distance. -/
theorem LinkChord.IsToKnot.exists_parameter (hp : ∀ s, K 0 s ≠ p) {c : LinkChord K p}
    (hc : c.IsToKnot) : ∃ s, K 0 s = c.finish.1 ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0 ∧
      c.degree = if footHessian K p (K 0 s) < 0 then 1 else 0 := by
  obtain ⟨⟨h1, -⟩, s, hs, -, h2⟩ := hc
  have h3 : K 0 s - p = c.length • c.finish.2 :=
    sub_eq_of_eq_add' (hs.trans (congrArg (· + c.length • c.start.2) h1))
  have h4 : c.start ∉ unitConormal K := fun ⟨s, hs, _⟩ => hp s (hs.trans h1)
  refine ⟨s, hs, by rw [h3, real_inner_smul_left, h2, mul_zero], ?_⟩
  rw [LinkChord.degree, dif_neg fun h => h4 h.1, if_neg fun h => h4 h.1, hs]

/-- A chord to the point begins at a critical point of the distance. -/
theorem LinkChord.IsFromKnot.exists_parameter (hp : ∀ s, K 0 s ≠ p) {c : LinkChord K p}
    (hc : c.IsFromKnot) : ∃ s, K 0 s = c.start.1 ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0 ∧
      c.degree = if footHessian K p (K 0 s) < 0 then 2 else 1 := by
  have hc' := hc
  obtain ⟨⟨s, hs, -, h2⟩, h1, -⟩ := hc'
  have h3 : K 0 s - p = -(c.length • c.start.2) := by
    rw [sub_eq_iff_eq_add', ← sub_eq_add_neg, eq_sub_iff_add_eq, hs]
    exact h1
  have h4 : c.finish ∉ unitConormal K := fun ⟨s, hs, _⟩ => hp s (hs.trans h1)
  refine ⟨s, hs, by rw [h3, inner_neg_left, real_inner_smul_left, h2, mul_zero, neg_zero], ?_⟩
  rw [LinkChord.degree, dif_neg fun h => h4 h.2, if_pos hc, hs]

/-- A chord of the link is pure, or goes to the knot, or comes from it. -/
theorem LinkChord.isPure_or (c : LinkChord K p) : c.IsPure ∨ c.IsToKnot ∨ c.IsFromKnot := by
  obtain hs | hs := c.start_mem <;> obtain hf | hf := c.finish_mem
  · exact .inl ⟨hs, hf⟩
  · exact .inr (.inr ⟨hs, hf⟩)
  · exact .inr (.inl ⟨hs, hf⟩)
  · have h1 : c.start.1 + c.length • c.start.2 = p := hf.1
    rw [hs.1, add_eq_left, smul_eq_zero, or_iff_right c.length_pos.ne'] at h1
    simpa [h1] using hs.2

end KnotContact
