/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Analysis.PeriodizeWindow
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Replacing an arc of a knot by a family of arcs

Let `[s, t]` be an arc of a knot `K`, shorter than the period, and let `A u` be a jointly smooth
family of curves which coincide with `K` near both ends of the arc.  If `A 0` is the arc of `K`
and, for every `u` in `[0, 1]`, the curve `A u` is regular and injective on `[s, t]` and does not
meet the rest of the knot there, then `K` is isotopic to the knot in which the arc is replaced
by `A 1` (`Knot.BridgeArc.exists_isotopic_patch`).

The family of knots is `K + B u`, where `B u` is the difference `A u - K` on the arc, cut off
outside it and made periodic by `Analysis.exists_periodic_eq_window`.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

namespace BridgeArc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every real number is congruent modulo `2π` to a number of the interval `(a, a + 2π]`. -/
theorem exists_mem_Ioc_add_int_mul (a t : ℝ) :
    ∃ t₀ ∈ Ioc a (a + 2 * Real.pi), ∃ k : ℤ, t = t₀ + k * (2 * Real.pi) := by
  refine ⟨toIocMod Real.two_pi_pos a t, toIocMod_mem_Ioc _ a t, toIocDiv Real.two_pi_pos a t, ?_⟩
  have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos a t
  rw [zsmul_eq_mul] at h
  exact h.symm

/-- **Patch.**  Replace the arc `[s, t]` of a knot by a smooth family of arcs `A u` that starts
at the knot, agrees with it near both ends, is immersed and injective on `[s, t]` and misses the
rest of the knot: the knot is isotopic to the knot which is `A 1` on `[s, t]` and is unchanged
on the rest of the period. -/
theorem exists_isotopic_patch (K : Knot.Link 𝓘(ℝ, F) F 1) {s t : ℝ}
    (hst : s < t) (hts : t < s + 2 * Real.pi) (A : ℝ → ℝ → F)
    (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 p.2) {η : ℝ} (hη : 0 < η)
    (hs : ∀ u, ∀ τ ∈ Ico s (s + η), A u τ = K 0 τ)
    (ht : ∀ u, ∀ τ ∈ Ioc (t - η) t, A u τ = K 0 τ)
    (h0 : ∀ τ ∈ Icc s t, A 0 τ = K 0 τ)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc s t, deriv (A u) τ ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc s t, ∀ τ' ∈ Icc s t, A u τ = A u τ' → τ = τ')
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc s t, ∀ τ' ∈ Ioo t (s + 2 * Real.pi),
      A u τ ≠ K 0 τ') :
    ∃ K' : Knot.Link 𝓘(ℝ, F) F 1,
      K.IsotopicB K' ∧ (∀ τ ∈ Icc s t, K' 0 τ = A 1 τ) ∧
        ∀ τ ∈ Icc t (s + 2 * Real.pi), K' 0 τ = K 0 τ := by
  have hpi := Real.pi_pos
  have hKper : ∀ (τ : ℝ) (k : ℤ), K 0 (τ + k * (2 * Real.pi)) = K 0 τ := fun τ k =>
    ((K.periodic 0).int_mul k) τ
  -- the difference, cut off outside the arc
  set ψ : ℝ → ℝ := fun τ =>
    Real.smoothTransition ((τ - s) / η) * Real.smoothTransition ((t - τ) / η) with hψdef
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η))
  have hψs : ∀ τ, τ ≤ s → ψ τ = 0 := by
    intro τ hτ
    have : (τ - s) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simp [hψdef, Real.smoothTransition.zero_of_nonpos this]
  have hψt : ∀ τ, t ≤ τ → ψ τ = 0 := by
    intro τ hτ
    have : (t - τ) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simp [hψdef, Real.smoothTransition.zero_of_nonpos this]
  have hψ1 : ∀ τ, s + η ≤ τ → τ ≤ t - η → ψ τ = 1 := by
    intro τ h1 h2
    have e1 : 1 ≤ (τ - s) / η := by rw [le_div_iff₀ hη]; linarith
    have e2 : 1 ≤ (t - τ) / η := by rw [le_div_iff₀ hη]; linarith
    simp [hψdef, Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2]
  set D : ℝ → ℝ → F := fun u τ => ψ τ • (A u τ - K 0 τ) with hDdef
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2 :=
    (hψ.comp contDiff_snd).smul (hA.sub ((K.contDiff 0).comp contDiff_snd))
  have hDarc : ∀ u, ∀ τ ∈ Icc s t, D u τ = A u τ - K 0 τ := by
    intro u τ hτ
    simp only [hDdef]
    rcases lt_or_ge τ (s + η) with h1 | h1
    · rw [hs u τ ⟨hτ.1, h1⟩, sub_self, smul_zero]
    · rcases lt_or_ge (t - η) τ with h2 | h2
      · rw [ht u τ ⟨h2, hτ.2⟩, sub_self, smul_zero]
      · rw [hψ1 τ h1 h2, one_smul]
  have hDout : ∀ u τ, τ ≤ s ∨ t ≤ τ → D u τ = 0 := by
    rintro u τ (h | h)
    · simp [hDdef, hψs τ h]
    · simp [hDdef, hψt τ h]
  have hr : (t - s) / 2 < Real.pi := by linarith
  obtain ⟨B, hB, hBper, hBeq⟩ := Analysis.exists_periodic_eq_window (s₀ := (s + t) / 2) hD hr
    (fun u τ hτ => hDout u τ (by
      rcases le_abs'.1 hτ with h | h
      · left; linarith
      · right; linarith))
  set Γ : ℝ → Fin 1 → ℝ → F := fun u _ τ => K 0 τ + B u τ with hΓdef
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun _ =>
    ((K.contDiff 0).comp contDiff_snd).add hB
  have hcurve : ∀ u i, ContDiff ℝ ∞ (Γ u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun τ : ℝ => (u, τ) := contDiff_const.prodMk contDiff_id
    exact (hΓ i).comp h
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u i τ
    simp only [hΓdef]
    rw [K.periodic 0 τ, hBper u τ]
  have hperk : ∀ u i (τ : ℝ) (k : ℤ), Γ u i (τ + k * (2 * Real.pi)) = Γ u i τ := fun u i τ k =>
    ((hper u i).int_mul k) τ
  -- the family on the arc and on the rest of the period
  have hΓA : ∀ u i, ∀ τ ∈ Icc s t, Γ u i τ = A u τ := by
    intro u i τ hτ
    have habs : |τ - (s + t) / 2| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
    simp only [hΓdef]
    rw [hBeq u τ habs, hDarc u τ hτ]
    abel
  have hΓK : ∀ u i, ∀ τ ∈ Icc t (s + 2 * Real.pi), Γ u i τ = K 0 τ := by
    intro u i τ hτ
    rcases le_or_gt τ ((s + t) / 2 + Real.pi) with h | h
    · have habs : |τ - (s + t) / 2| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith [hτ.1]
      simp only [hΓdef]
      rw [hBeq u τ habs, hDout u τ (Or.inr hτ.1), add_zero]
    · have habs : |τ - 2 * Real.pi - (s + t) / 2| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith [hτ.2]
      have e := hperk u i (τ - 2 * Real.pi) 1
      simp only [Int.cast_one, one_mul, sub_add_cancel] at e
      rw [e]
      simp only [hΓdef]
      rw [hBeq u _ habs, hDout u _ (Or.inl (by linarith [hτ.2])), add_zero]
      have e' := hKper (τ - 2 * Real.pi) 1
      simp only [Int.cast_one, one_mul, sub_add_cancel] at e'
      exact e'.symm
  -- near the rest of the period the family is the knot
  set η' : ℝ := min η ((t - s) / 2) with hη'def
  have hη' : 0 < η' := lt_min hη (by linarith)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'st : η' ≤ (t - s) / 2 := min_le_right _ _
  have hΓK' : ∀ u i, ∀ τ ∈ Ioo (t - η') (s + η' + 2 * Real.pi), Γ u i τ = K 0 τ := by
    intro u i τ hτ
    rcases le_or_gt τ t with h1 | h1
    · rw [hΓA u i τ ⟨by linarith [hτ.1], h1⟩]
      exact ht u τ ⟨by linarith [hτ.1], h1⟩
    · rcases le_or_gt τ (s + 2 * Real.pi) with h2 | h2
      · exact hΓK u i τ ⟨h1.le, h2⟩
      · have e := hperk u i (τ - 2 * Real.pi) 1
        simp only [Int.cast_one, one_mul, sub_add_cancel] at e
        rw [e, hΓA u i _ ⟨by linarith, by linarith [hτ.2]⟩,
          hs u _ ⟨by linarith, by linarith [hτ.2]⟩]
        have e' := hKper (τ - 2 * Real.pi) 1
        simp only [Int.cast_one, one_mul, sub_add_cancel] at e'
        exact e'.symm
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i τ, deriv (Γ u i) τ ≠ 0 := by
    intro u hu i τ
    obtain ⟨τ₀, hτ₀, k, rfl⟩ := exists_mem_Ioc_add_int_mul s τ
    have hdper : deriv (Γ u i) (τ₀ + k * (2 * Real.pi)) = deriv (Γ u i) τ₀ := by
      rw [← deriv_comp_add_const]
      congr 1
      funext y
      exact hperk u i y k
    rw [hdper]
    rcases lt_or_ge τ₀ t with h | h
    · have hev : Γ u i =ᶠ[nhds τ₀] A u := by
        filter_upwards [Ioo_mem_nhds hτ₀.1 h] with σ hσ
        exact hΓA u i σ ⟨hσ.1.le, hσ.2.le⟩
      rw [hev.deriv_eq]
      exact hreg u hu τ₀ ⟨hτ₀.1.le, h.le⟩
    · have hev : Γ u i =ᶠ[nhds τ₀] K 0 := by
        filter_upwards [Ioo_mem_nhds (show t - η' < τ₀ by linarith)
          (show τ₀ < s + η' + 2 * Real.pi by linarith [hτ₀.2])] with σ hσ
        exact hΓK' u i σ hσ
      rw [hev.deriv_eq]
      exact K.deriv_ne_zero 0 τ₀
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j τ τ', Γ u i τ = Γ u j τ' →
      i = j ∧ ∃ k : ℤ, τ - τ' = k * (2 * Real.pi) := by
    intro u hu i j τ τ' h
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨σ, hσ, k, rfl⟩ := exists_mem_Ioc_add_int_mul s τ
    obtain ⟨σ', hσ', k', rfl⟩ := exists_mem_Ioc_add_int_mul s τ'
    rw [hperk u i σ k, hperk u j σ' k', Subsingleton.elim j i] at h
    -- a point of the arc against a point of the rest
    have key : ∀ ρ ∈ Ioc s (s + 2 * Real.pi), ∀ ρ' ∈ Ioc s (s + 2 * Real.pi), ρ < t → t ≤ ρ' →
        Γ u i ρ ≠ Γ u i ρ' := by
      intro ρ hρ ρ' hρ' h1 h2 he
      rw [hΓA u i ρ ⟨hρ.1.le, h1.le⟩, hΓK u i ρ' ⟨h2, hρ'.2⟩] at he
      rcases eq_or_lt_of_le h2 with h3 | h3
      · rw [← h3, ← ht u t ⟨by linarith, le_rfl⟩] at he
        have := hinj u hu ρ ⟨hρ.1.le, h1.le⟩ t ⟨hst.le, le_rfl⟩ he
        linarith
      · rcases eq_or_lt_of_le hρ'.2 with h4 | h4
        · have e' := hKper s 1
          simp only [Int.cast_one, one_mul] at e'
          rw [h4, e', ← hs u s ⟨le_rfl, by linarith⟩] at he
          have := hinj u hu ρ ⟨hρ.1.le, h1.le⟩ s ⟨le_rfl, hst.le⟩ he
          linarith [hρ.1]
        · exact hrest u hu ρ ⟨hρ.1.le, h1.le⟩ ρ' ⟨h3, h4⟩ he
    rcases lt_or_ge σ t with h1 | h1 <;> rcases lt_or_ge σ' t with h2 | h2
    · rw [hΓA u i σ ⟨hσ.1.le, h1.le⟩, hΓA u i σ' ⟨hσ'.1.le, h2.le⟩] at h
      have := hinj u hu σ ⟨hσ.1.le, h1.le⟩ σ' ⟨hσ'.1.le, h2.le⟩ h
      exact ⟨k - k', by rw [this]; push_cast; ring⟩
    · exact absurd h (key σ hσ σ' hσ' h1 h2)
    · exact absurd h.symm (key σ' hσ' σ hσ h2 h1)
    · rw [hΓK u i σ ⟨h1, hσ.2⟩, hΓK u i σ' ⟨h2, hσ'.2⟩] at h
      obtain ⟨m, hm⟩ := (K.injective h).2
      exact ⟨m + k - k', by push_cast; linear_combination hm⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (Γ 1) (hcurve 1) (hper 1) (hderiv 1 h1mem) (hinj' 1 h1mem), ?_,
    fun τ hτ => hΓA 1 0 τ hτ, fun τ hτ => hΓK 1 0 τ hτ⟩
  refine Link.isotopic_of_curveFamily K _ Γ hΓ (fun u _ => hper u) hderiv hinj'
    (fun i τ => ?_) (fun i τ => rfl)
  rw [Subsingleton.elim i 0]
  obtain ⟨σ, hσ, k, rfl⟩ := exists_mem_Ioc_add_int_mul s τ
  rw [hperk 0 0 σ k, hKper σ k]
  rcases lt_or_ge σ t with h | h
  · rw [hΓA 0 0 σ ⟨hσ.1.le, h.le⟩, h0 σ ⟨hσ.1.le, h.le⟩]
  · exact hΓK 0 0 σ ⟨h, hσ.2⟩

end BridgeArc

end Knot
