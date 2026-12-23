/-
Names of the chords of near knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearbyChords

/-!
# Chords of near knots

The chords of knots near a knot with nondegenerate chords are near those of the limit, one by one.
So they have the same names, and a chord is determined by its place.

## Main results

* `KnotContact.HasMorseChords.eventually_exists_equiv`: the chords of near knots.
* `KnotContact.HasMorseChords.eventually_eq`: chords with one limit are the same.
-/

open Filter Metric Topology

noncomputable section

namespace KnotContact

/-- The chords of a conormal torus are the pure chords of a link. -/
def ReebChord.equivPure (K : SpaceKnot) (p : Space) :
    ReebChord K ≃ {c : LinkChord K p // c.IsPure} where
  toFun c := ⟨⟨c.start, c.length, c.length_pos, .inl c.start_mem, .inl c.finish_mem⟩, c.start_mem,
    c.finish_mem⟩
  invFun c := c.1.toReebChord c.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot}

/-- **The chords of near knots** are near those of the limit, one by one, with the same degrees. -/
theorem HasMorseChords.eventually_exists_equiv (h : HasMorseChords K₀)
    (hK : KnotTendsto K K₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, HasMorseChords (K n) ∧ ∃ e : ReebChord K₀ ≃ ReebChord (K n), ∀ c,
      dist ((e c).start, (e c).length) (c.start, c.length) < ε ∧ (e c).degree = c.degree := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  filter_upwards [hp.eventually_exists_equiv hK tendsto_const_nhds hε] with n ⟨hn, e, he⟩
  refine ⟨hn.pure, (ReebChord.equivPure K₀ p).trans ((e.subtypeEquiv fun c =>
    (he c).2.2.2.1.symm).trans (ReebChord.equivPure (K n) p).symm), fun c => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := he (ReebChord.equivPure K₀ p c).1
  refine ⟨?_, ?_⟩
  · rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨h1, h2⟩
  · rw [LinkChord.degree, LinkChord.degree, dif_pos (h4.2 (ReebChord.equivPure K₀ p c).2),
      dif_pos (ReebChord.equivPure K₀ p c).2] at h3
    exact h3

/-- **Chords of near knots with the same limit** are the same. -/
theorem HasMorseChords.eventually_eq (h : HasMorseChords K₀)
    (hK : KnotTendsto K K₀) {c c' : ∀ n, ReebChord (K n)} {c₀ : ReebChord K₀}
    (hc : Tendsto (fun n => ((c n).start, (c n).length)) atTop (𝓝 (c₀.start, c₀.length)))
    (hc' : Tendsto (fun n => ((c' n).start, (c' n).length)) atTop (𝓝 (c₀.start, c₀.length))) :
    ∀ᶠ n in atTop, c n = c' n := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  obtain ⟨hne, hnd⟩ := hasMorseLinkChords_iff_forall.1 hp
  obtain ⟨δ, hδ, h1⟩ := (hnd (ReebChord.equivPure K₀ p c₀).1).eventually_existsUnique hK
    tendsto_const_nhds hne
  filter_upwards [h1 1 one_pos, hc.eventually (ball_mem_nhds _ hδ),
    hc'.eventually (ball_mem_nhds _ hδ)] with n hn h2 h3
  exact (ReebChord.equivPure (K n) p).injective (Subtype.ext (hn.2.1 _ _ h2 h3))

end KnotContact

end
