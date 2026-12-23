/-
Chords of the knots near a given one in a family.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordJets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Secants

/-!
# Chords of nearby knots

In a smooth family of knots and points the parameters of the ends of chords stay in compact sets
away from the diagonal.  So the chords near a given time are nondegenerate if the conditions for
degenerate chords are excluded near each pair of parameters.

## Main results

* `KnotContact.eventually_inner_ne_zero_of_eq`: no chords near the diagonal.
* `KnotContact.eventually_hasMorseLinkChords`: nondegenerate chords at nearby times.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The jets of a knot are those at the parameters of one period. -/
theorem exists_mem_Icc_jet_eq (K : SpaceKnot) (s : ℝ) :
    ∃ s' ∈ Icc 0 (2 * Real.pi), jet (K 0) s' = jet (K 0) s := by
  obtain ⟨s', hs', h⟩ := (K.periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  refine ⟨s', Ico_subset_Icc_self hs', ?_⟩
  have h1 := deriv_parameter K s
  rw [h] at h1
  rw [jet, jet, ← h, ← h1.1, ← h1.2, (deriv_parameter K s').1, (deriv_parameter K s').2]

variable {G : ℝ → SpaceKnot} {Q : ℝ → Space} {S : Set ℝ} {t : ℝ}

/-- Near the parameters of one point of a knot there are no ends of chords, also in a family. -/
theorem eventually_inner_ne_zero_of_eq (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 0 x.2) {s s' : ℝ}
    (h : G t 0 s = G t 0 s') : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (t, s, s'), G x.1 0 x.2.1 ≠ G x.1 0 x.2.2 →
      ⟪G x.1 0 x.2.1 - G x.1 0 x.2.2, deriv (G x.1 0) x.2.1⟫ ≠ 0 := by
  obtain ⟨-, k, hk⟩ := (G t).injective h
  have h1 : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2 + k * (2 * Real.pi))) (𝓝 (t, s, s'))
      (𝓝 (t, s, s)) := Continuous.tendsto' (by fun_prop) _ _ (by simp [← hk])
  filter_upwards [h1.eventually (eventually_inner_ne_zero hG ((G t).deriv_ne_zero 0 s))]
    with x hx hne
  have h2 : G x.1 0 (x.2.2 + k * (2 * Real.pi)) = G x.1 0 x.2.2 :=
    ((G x.1).periodic 0).int_mul k _
  simp only [h2] at hx
  exact hx fun h => hne (by rw [h, h2])

/-- **Nondegenerate chords at nearby times.**  The chords are nondegenerate at the times near `t` in
`S` if near each pair of parameters, and each parameter, no degenerate chord has its time in `S`. -/
theorem eventually_hasMorseLinkChords
    (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 0 x.2) (hQ : Continuous Q) (h : ∀ s, G t 0 s ≠ Q t)
    (hc : ∀ s s', G t 0 s ≠ G t 0 s' → ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (t, s, s'), x.1 ∈ S →
      chordMap (jet (G x.1 0) x.2.1, jet (G x.1 0) x.2.2) ≠ 0)
    (hf : ∀ s, ∀ᶠ x : ℝ × ℝ in 𝓝 (t, s), x.1 ∈ S → footMap (jet (G x.1 0) x.2, Q x.1) ≠ 0) :
    ∀ᶠ u in 𝓝[S] t, HasMorseLinkChords (G u) (Q u) := by
  have hI : IsCompact (Icc 0 (2 * Real.pi)) := isCompact_Icc
  have h1 : ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc 0 (2 * Real.pi), G u 0 s ≠ Q u :=
    hI.eventually_forall_of_forall_eventually fun s _ =>
      (hG.continuous.continuousAt.ne_iff_eventually_ne
        (hQ.comp continuous_fst).continuousAt).1 (h s)
  have h2 : ∀ᶠ u in 𝓝 t, ∀ x ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi), u ∈ S →
      G u 0 x.1 ≠ G u 0 x.2 → chordMap (jet (G u 0) x.1, jet (G u 0) x.2) ≠ 0 :=
    (hI.prod hI).eventually_forall_of_forall_eventually fun x _ => by
      by_cases hx : G t 0 x.1 = G t 0 x.2
      · filter_upwards [eventually_inner_ne_zero_of_eq hG hx] with y hy _ hne h0
        exact hy hne (congrArg Prod.fst h0)
      · filter_upwards [hc _ _ hx] with y hy hS _ using hy hS
  have h3 : ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc 0 (2 * Real.pi), u ∈ S → footMap (jet (G u 0) s, Q u) ≠ 0 :=
    hI.eventually_forall_of_forall_eventually fun s _ => hf s
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with u h1 h2 h3 hu
  refine hasMorseLinkChords_iff.2 ⟨fun s => ?_, fun s s' hne => ?_, fun s => ?_⟩
  · obtain ⟨a, ha, h⟩ := exists_mem_Icc_jet_eq (G u) s
    exact fun e => h1 a ha ((congrFun h 0).trans e)
  · obtain ⟨a, ha, h⟩ := exists_mem_Icc_jet_eq (G u) s
    obtain ⟨b, hb, h'⟩ := exists_mem_Icc_jet_eq (G u) s'
    have h4 : G u 0 a ≠ G u 0 b := fun e =>
      hne ((congrFun h 0).symm.trans (e.trans (congrFun h' 0)))
    exact h ▸ h' ▸ h2 (a, b) ⟨ha, hb⟩ hu h4
  · obtain ⟨a, ha, h⟩ := exists_mem_Icc_jet_eq (G u) s
    exact h ▸ h3 a ha hu

end KnotContact
