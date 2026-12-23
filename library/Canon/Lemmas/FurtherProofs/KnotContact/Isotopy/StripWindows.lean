/-
Strips of cobordisms near the trivial one, between chords with one limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ShortStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UniformlyNear

/-!
# Strips between near chords

A strip between chords whose lengths have one limit has little energy, so it is near translates of
the cylinder over one chord of the limit.  This is the chord to which the chords at its ends
converge.

## Main result

* `KnotContact.IsNearTrivial.eventually_isNearTranslate_cylinder`
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)}
  {c₁ : ∀ n, LinkChord (K' n) (p' n)}

/-- Finitely many chords are apart. -/
theorem LinkChord.exists_eq_of_dist_lt [Finite (LinkChord K₀ p₀)] (c : LinkChord K₀ p₀) :
    ∃ ε > 0, ∀ c' : LinkChord K₀ p₀, ‖c'.start - c.start‖ + |c'.length - c.length| ≤ ε →
      c' = c := by
  have h (c' : LinkChord K₀ p₀) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖c'.start - c.start‖ + |c'.length - c.length| ≤ ε → c' = c := by
    by_cases hc : c' = c
    · exact .of_forall fun _ _ => hc
    have h1 : 0 < ‖c'.start - c.start‖ + |c'.length - c.length| := by
      refine lt_of_le_of_ne (by positivity) fun h => hc ?_
      have h2 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (abs_nonneg _)).1 h.symm
      exact LinkChord.ext (sub_eq_zero.1 (norm_eq_zero.1 h2.1)) (sub_eq_zero.1 (abs_eq_zero.1 h2.2))
    exact ((eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds).mono fun ε h2 h3 =>
      absurd h3 h2.not_ge
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 h).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, h2, h1⟩

/-- **Strips between near chords** are near translates of the cylinder over their limit. -/
theorem IsNearTrivial.eventually_isNearTranslate_cylinder (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsCylindrical J₀)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) {D : ∀ n, (C n).Disc}
    (hD : ∀ n, (D n).IsStrip (c₁ n) (c₀ n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i, ∀ t > 0, IsNearTranslate (fun z => c.cylinder false (halfLog z)) η
      (D n).toFun ((D n).puncture i) t (2 * t) := by
  obtain ⟨ε, hε, hsep⟩ := c.exists_eq_of_dist_lt
  obtain ⟨B, hB⟩ := exists_norm_fst_le K₀ p₀
  obtain ⟨μ, hμ, hμη, hμε⟩ : ∃ μ > 0, 2 * μ ≤ η ∧ 24 * μ ≤ ε :=
    ⟨min (η / 2) (ε / 24), by positivity, by linarith [min_le_left (η / 2) (ε / 24)],
      by linarith [min_le_right (η / 2) (ε / 24)]⟩
  have h1 := ((hs₀.sub_const c.start).norm.add (hl₀.sub_const c.length).abs)
  rw [sub_self, sub_self, norm_zero, abs_zero, add_zero] at h1
  filter_upwards [h.eventually_isNearTranslate hC h₀ hfin hJ₀ c.length_pos hl₁ hl₀ hD hμ,
    eventually_relDist_cotangentLift_le hC.tendsto_map B hμ,
    h1.eventually_le_const (half_pos hε)] with n ⟨c', hc'⟩ hφ h1 i
  have hlow (t : ℝ) (ht : 0 < t) : IsNearTranslate ((chordCylinders _).map (c', false)) (2 * μ)
      (D n).toFun ((D n).puncture i) t (2 * t) := by
    obtain ⟨s, hs, h2⟩ := hc' i t ht
    refine ⟨s, hs, fun z hz h3 h4 => ?_⟩
    have h5 := hφ _ _ ?_ (snd_scaleFibre_map_ne_zero _ hs _) (h2 z hz h3 h4)
    · rwa [cotangentLift_apply_symm] at h5
    · exact (isBoundedCurve_chordCylinders hJ₀ (isLagrangianCone_union h₀) hB (c', false)
        (T := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).norm_le _
          ⟨norm_pos_iff.1 (ht.trans_le h3), by simpa [upperHalf] using hz⟩
  -- the ends
  obtain ⟨-, -, h2⟩ := hD n
  set q := (D n).puncture i with hq
  have h3 : IsAsymptoticToCylinder (D n).toFun q (-1)
      (flowCylinder (c₀ n).start (c₀ n).length) := by
    have h4 := (D n).isDisc.asymptotic i
    rw [h2 i] at h4
    exact h4
  have hreal (t : ℝ) : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  obtain ⟨h4, h5⟩ := h3.norm_sub_le (y := c'.start) (y' := reebFlow c'.length c'.start) (q := q)
    (ε := 2 * μ) (Chord.ofLinkChord (c₀ n)).norm_start (.inr ⟨rfl, rfl⟩) c'.norm_start c'.norm_start
    (fun t ht => by
      have h4 := exists_relDist_reebFlow_le hlow (hreal t) (by exact_mod_cast ht.ne')
      rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_pos.2 ht).le] at h4
      simpa [reebFlow] using h4)
    (fun t ht => by
      have h4 := exists_relDist_reebFlow_le hlow (hreal t) (by exact_mod_cast ht.ne)
      rwa [← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 ht),
        div_self Real.pi_ne_zero, one_mul] at h4)
  have h6 := abs_length_sub_le (Chord.ofLinkChord (c₀ n)).norm_start c'.norm_start
    (c₀ n).length_pos.le c'.length_pos.le
  have h7 : Chord.linkEquiv.symm c' = c := hsep _ (by
    change ‖c'.start - c.start‖ + |c'.length - c.length| ≤ ε
    have h7 := norm_sub_le_norm_sub_add_norm_sub c'.start (c₀ n).start c.start
    have h8 := abs_sub_le c'.length (c₀ n).length c.length
    rw [norm_sub_rev c'.start (c₀ n).start] at h7
    rw [abs_sub_comm c'.length (c₀ n).length] at h8
    change ‖(c₀ n).start - c'.start‖ ≤ _ at h4
    change ‖reebFlow (c₀ n).length (c₀ n).start - _‖ ≤ _ at h5
    change _ ≤ ‖reebFlow (c₀ n).length (c₀ n).start - _‖ + ‖(c₀ n).start - c'.start‖ at h6
    linarith)
  intro t ht
  obtain ⟨s, hs, h8⟩ := hlow t ht
  exact ⟨s, hs, fun z hz h9 h10 => h7 ▸ (h8 z hz h9 h10).trans hμη⟩

end KnotContact

end
