/-
Several germs of homeomorphisms of the plane that preserve the real line.
-/
import Canon.Lemmas.Jordan.LineGerm

/-!
# Extending several germs that preserve the real line

At finitely many integers of the plane germs are given that preserve the real line, in its
direction, and its sides.  There is a homeomorphism of the plane with these germs which preserves
the real line and its sides.

## Main results

* `Jordan.exists_homeomorph_lineGerms`
-/

open Set Metric Topology Filter

namespace Jordan

/-- A germ that preserves the real line and carries one upper point near `0` to an upper one
preserves the sides. -/
theorem im_pos_of_lineGerm {G : ℂ → ℂ} {ρ : ℝ} (hG : ContinuousOn G (ball 0 ρ))
    (hi : InjOn G (ball 0 ρ)) (hline : ∀ z ∈ ball (0 : ℂ) ρ, (G z).im = 0 ↔ z.im = 0)
    (hup : ∃ z ∈ ball (0 : ℂ) ρ, 0 < z.im ∧ 0 < (G z).im) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    (0 < z.im → 0 < (G z).im) ∧ (z.im < 0 → (G z).im < 0) := by
  have hconv (s : Set ℂ) (hs : Convex ℝ s) (h0 : ∀ w ∈ s, w.im ≠ 0) {z w : ℂ}
      (hz : z ∈ ball (0 : ℂ) ρ ∩ s) (hw : w ∈ ball (0 : ℂ) ρ ∩ s) (h : 0 < (G z).im) :
      0 < (G w).im := by
    have hp : IsPreconnected ((fun z => (G z).im) '' (ball (0 : ℂ) ρ ∩ s)) :=
      ((convex_ball 0 ρ).inter hs).isPreconnected.image _
        (Complex.continuous_im.comp_continuousOn (hG.mono inter_subset_left))
    by_contra hneg
    obtain ⟨x, hx, hx'⟩ := hp.ordConnected.out (mem_image_of_mem _ hw) (mem_image_of_mem _ hz)
      ⟨not_lt.1 hneg, h.le⟩
    exact h0 x hx.2 ((hline x hx.1).1 hx')
  obtain ⟨u, hu, hu1, hu2⟩ := hup
  have hupper {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (h : 0 < w.im) : 0 < (G w).im :=
    hconv {z | 0 < z.im} (convex_halfSpace_im_gt 0) (fun w hw => hw.ne') ⟨hu, hu1⟩ ⟨hw, h⟩ hu2
  refine ⟨hupper hz, fun h => ?_⟩
  by_contra hneg
  have hpos : 0 < (G z).im := lt_of_le_of_ne (not_lt.1 hneg) fun e => h.ne ((hline z hz).1 e.symm)
  have hall : ∀ w ∈ ball (0 : ℂ) ρ, 0 ≤ (G w).im := fun w hw => by
    rcases lt_trichotomy w.im 0 with h' | h' | h'
    · exact (hconv {z | z.im < 0} (convex_halfSpace_im_lt 0) (fun w hw => hw.ne) ⟨hz, h⟩ ⟨hw, h'⟩
        hpos).le
    · exact ((hline w hw).2 h').ge
    · exact (hupper hw h').le
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hG hi
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (pos_of_mem_ball hz)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem G h0)
  obtain ⟨w, hw, hw'⟩ := hb (show G 0 - (ε / 2 : ℝ) * Complex.I ∈ ball (G 0) ε by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε)
  have := hall w hw
  rw [hw', Complex.sub_im, (hline 0 h0).2 Complex.zero_im] at this
  simp at this
  linarith

/-- **Several germs.**  Germs at integers that preserve the real line, in its direction, and its
sides are those of a homeomorphism of the plane that preserves the sides of the real line. -/
theorem exists_homeomorph_lineGerms {N : ℕ} {G : Fin N → ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ j, ContinuousOn (G j) (ball 0 ρ)) (hi : ∀ j, InjOn (G j) (ball 0 ρ))
    (h0 : ∀ j, G j 0 = 0) (hline : ∀ j, ∀ z ∈ ball (0 : ℂ) ρ, (G j z).im = 0 ↔ z.im = 0)
    (hup : ∀ j, ∃ z ∈ ball (0 : ℂ) ρ, 0 < z.im ∧ 0 < (G j z).im)
    (hdir : ∀ j, ∀ x : ℝ, |x| < ρ → (0 < x → 0 < (G j x).re) ∧ (x < 0 → (G j x).re < 0)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ (∀ (j : Fin N) z, ‖z‖ ≤ r → Φ (j + z) = j + G j z) ∧
      ∀ z, (0 < z.im → 0 < (Φ z).im) ∧ (z.im < 0 → (Φ z).im < 0) ∧ (z.im = 0 → (Φ z).im = 0) := by
  classical
  have key (j : Fin N) : ∃ (Φ : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ r < 1 / 3 ∧
      (∀ z, ‖z‖ ≤ r → Φ z = G j z ∧ ‖G j z‖ < 1 / 3) ∧ (∀ z, 1 / 3 ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, (0 < z.im → 0 < (Φ z).im) ∧ (z.im < 0 → (Φ z).im < 0) ∧ (z.im = 0 → (Φ z).im = 0) := by
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 (((hG j).continuousAt
      (ball_mem_nhds 0 hρ)).preimage_mem_nhds (by
        rw [h0]
        exact ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 3)))
    have hm : 0 < min ε (min ρ (1 / 3)) := lt_min hε (lt_min hρ (by norm_num))
    set r := min ε (min ρ (1 / 3)) / 2
    have hr : 0 < r := half_pos hm
    have hrε : r < ε := (half_lt_self hm).trans_le (min_le_left _ _)
    have hrρ : r < ρ := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr3 : r < 1 / 3 := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
    have hside {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :=
      im_pos_of_lineGerm (hG j) (hi j) (hline j) (hup j) (hsub hz)
    have hmap : MapsTo (G j) (closedBall 0 r) (ball 0 (1 / 3)) := fun z hz =>
      hε' (closedBall_subset_ball hrε hz)
    have h1 := (hdir j r (by rwa [abs_of_pos hr])).1 hr
    have h2 := (hdir j (-r) (by rwa [abs_neg, abs_of_pos hr])).2 (by linarith)
    obtain ⟨Φ, hΦ, hΦ1, hΦ2⟩ := exists_homeomorph_extend_lineGerm hr hr3 ((hG j).mono hsub)
      ((hi j).mono hsub) (fun z hz => (hside hz).1) (fun z hz => (hside hz).2)
      (fun z hz => (hline j z (hsub hz)).2) hmap (h2.trans h1)
    have hmem {z : ℂ} (hz : ‖z‖ ≤ r) : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 hz
    refine ⟨Φ, r, hr, hr3, fun z hz => ⟨hΦ (hmem hz), mem_ball_zero_iff.1 (hmap (hmem hz))⟩, hΦ1,
      fun z => ?_⟩
    have hI : Φ Complex.I = Complex.I := hΦ1 _ (by rw [Complex.norm_I]; norm_num)
    have := im_pos_of_lineGerm (G := Φ) (ρ := ‖z‖ + 2) Φ.continuous.continuousOn Φ.injective.injOn
      (fun z _ => hΦ2 z) ⟨Complex.I, by simp; linarith [norm_nonneg z], by simp, by simp [hI]⟩
      (z := z) (by simp)
    exact ⟨this.1, this.2, (hΦ2 z).2⟩
  choose Φ r hr hr3 hΦ hΦ1 hΦ2 using key
  have hdist {i j : Fin N} (hij : i ≠ j) {z : ℂ} (hz : ‖z‖ < 1 / 3) :
      1 / 3 ≤ ‖(i : ℂ) + z - j‖ := by
    have h1 : (1 : ℝ) ≤ ‖(i : ℂ) - j‖ := by
      have : (i : ℂ) - j = ((i : ℤ) - (j : ℤ) : ℤ) := by push_cast; rfl
      have hne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      rw [this, Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h2 := norm_sub_le ((i : ℂ) + z - j) z
    rw [show (i : ℂ) + z - j - z = i - j by ring] at h2
    linarith
  have ind (F : Finset (Fin N)) : ∃ (Ψ : ℂ ≃ₜ ℂ) (s : ℝ), 0 < s ∧ s < 1 / 3 ∧
      (∀ j ∈ F, ∀ z, ‖z‖ ≤ s → Ψ (j + z) = j + G j z) ∧
      (∀ z : ℂ, (∀ j ∈ F, 1 / 3 ≤ ‖z - j‖) → Ψ z = z) ∧
      ∀ z, (0 < z.im → 0 < (Ψ z).im) ∧ (z.im < 0 → (Ψ z).im < 0) ∧ (z.im = 0 → (Ψ z).im = 0) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨.refl ℂ, 1 / 4, by norm_num, by norm_num, by simp, by simp, by simp⟩
    | insert a F ha ih =>
      obtain ⟨Ψ, s, hs, hs3, hΨ, hΨ1, hΨ2⟩ := ih
      refine ⟨((Homeomorph.subRight (a : ℂ)).trans
        ((Φ a).trans (Homeomorph.addLeft (a : ℂ)))).trans Ψ, min s (r a), lt_min hs (hr a),
        (min_le_left _ _).trans_lt hs3, fun j hj z hz => ?_, fun z hz => ?_, fun z => ?_⟩
      · change Ψ (a + Φ a (j + z - a)) = _
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [add_sub_cancel_left, (hΦ j z (hz.trans (min_le_right _ _))).1]
          exact hΨ1 _ fun i hi => hdist (i := j) (j := i) (fun e => ha (e ▸ hi))
            (hΦ j z (hz.trans (min_le_right _ _))).2
        · have hz' := hz.trans (min_le_left _ _)
          rw [hΦ1 a _ (hdist (i := j) (j := a) (fun e => ha (e ▸ hj)) (hz'.trans_lt hs3)),
            add_sub_cancel, hΨ j hj z hz']
      · change Ψ (a + Φ a (z - a)) = _
        rw [hΦ1 a _ (hz a (Finset.mem_insert_self _ _)), add_sub_cancel]
        exact hΨ1 z fun j hj => hz j (Finset.mem_insert_of_mem hj)
      · change (0 < z.im → 0 < (Ψ (a + Φ a (z - a))).im) ∧
          (z.im < 0 → (Ψ (a + Φ a (z - a))).im < 0) ∧ (z.im = 0 → (Ψ (a + Φ a (z - a))).im = 0)
        have h1 := hΦ2 a (z - a)
        have h2 := hΨ2 (a + Φ a (z - a))
        simp only [Complex.sub_im, Complex.natCast_im, sub_zero, Complex.add_im, zero_add] at h1 h2
        exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩
  obtain ⟨Ψ, s, hs, -, hΨ, -, hΨ2⟩ := ind Finset.univ
  exact ⟨Ψ, s, hs, fun j => hΨ j (Finset.mem_univ j), hΨ2⟩

end Jordan
