/-
The crossings of a curve of large fractional slope and their labels.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCrossings

/-!
# The crossings of a curve of fractional slope in the band

A crossing of a curve of band strands with a lower circle is over the middle of a window, on one
strand `j` at a level `x` of the period left of the longitude, or between two windows.  In the
first case `q` times its label is `q` times the turns of the meridian at `x` less `j`, modulo
`N`; in the second it is bounded independently of the curve.  A window of classes is an interval
of strands each of which crosses every such level once and is congruent modulo `N` to no other
strand that crosses one.

## Main definitions

* `KnotFloer.SurgeryFormula.crossHeight`: the height at which a strand takes a level.
* `KnotFloer.SurgeryFormula.IsClassWindow`: windows of classes.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.crossing_cases`, `strandParam_inj`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.turnLabel_strandParam`.
* `KnotFloer.SurgeryFormula.IsGapLift.exists_bound`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The height in the band at which the strand `j` of `L` takes the level `x`, and `0` if it
does not. -/
def crossHeight (L : ℤ → ℝ → ℝ) (x : ℝ) (j : ℤ) : ℝ :=
  open scoped Classical in
  if h : ∃ θ : ℝ, |θ| < 3 / 4 ∧ L j θ = x then h.choose else 0

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {ι : S → Y} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- *A window of classes* `[j₁, j₂)` of the strands `L`: each of its strands takes every level of
a lower circle in the period left of the longitude once in the band, and is congruent modulo `N`
to no other strand that takes one. -/
structure IsClassWindow (F : WindingFrame S (t + 1)) (N : ℤ) (L : ℤ → ℝ → ℝ) (j₁ j₂ : ℤ) :
    Prop where
  unique : ∀ i x, x ∈ F.level F.μ i → x ∈ Ico (F.s₀ - 2 * π) F.s₀ → ∀ j ∈ Ico j₁ j₂,
    ∃! θ : ℝ, |θ| < 3 / 4 ∧ L j θ = x
  separated : ∀ i x, x ∈ F.level F.μ i → x ∈ Ico (F.s₀ - 2 * π) F.s₀ → ∀ (j : ℤ) (θ : ℝ),
    |θ| < 3 / 4 → L j θ = x → ∀ c ∈ Ico j₁ j₂, N ∣ j - c → j = c

/-- The height of a strand of the window at a level. -/
theorem IsClassWindow.crossHeight_spec {j₁ j₂ : ℤ} (h : IsClassWindow F N L j₁ j₂)
    {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) (hxI : x ∈ Ico (F.s₀ - 2 * π) F.s₀)
    {j : ℤ} (hj : j ∈ Ico j₁ j₂) :
    (|crossHeight L x j| < 3 / 4 ∧ L j (crossHeight L x j) = x) ∧
      ∀ θ, |θ| < 3 / 4 → L j θ = x → θ = crossHeight L x j := by
  have hu := h.unique i x hx hxI j hj
  rw [crossHeight, dif_pos hu.exists]
  exact ⟨hu.exists.choose_spec, fun θ h1 h2 => hu.unique ⟨h1, h2⟩ hu.exists.choose_spec⟩

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)

include D

/-- **The crossings with a lower circle**: the points of strands at levels of the period, and
those between the windows. -/
theorem crossing_cases {u : Circle} {i : Fin (t + 1)} (hu : γ u ∈ range (F.lower i)) :
    (∃ (x : ℝ) (j : ℤ) (θ : ℝ), x ∈ F.level F.μ i ∧ x ∈ Ico (F.s₀ - 2 * π) F.s₀ ∧
        |θ| < 3 / 4 ∧ L j θ = x ∧ u = strandParam a₀ δ₀ q N j θ) ∨
      ∃ (n : ℤ) (x : ℝ), x ∈ gapInterval a₀ δ₀ ∧ u = Circle.exp ((x + n * (2 * π)) / q) := by
  rcases D.exists_window_or_gap u with ⟨n, θ, hθ, rfl⟩ | h
  swap
  · exact Or.inr h
  refine Or.inl ?_
  have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
  rw [D.curve.apply_exp_band D.strands D.frame D.injective n hθ.le] at hu
  have hs : L (N * n) θ ∈ F.level F.μ i := ((F.isRadial F.μ).mem_iff i (_, θ) hθ1).1 hu
  set m := toIcoDiv Real.two_pi_pos (F.s₀ - 2 * π) (L (N * n) θ)
  set x := toIcoMod Real.two_pi_pos (F.s₀ - 2 * π) (L (N * n) θ)
  have hxs : L (N * n) θ = x + m * (2 * π) := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have hxI : x ∈ Ico (F.s₀ - 2 * π) F.s₀ := by
    have := toIcoMod_mem_Ico Real.two_pi_pos (F.s₀ - 2 * π) (L (N * n) θ)
    rwa [sub_add_cancel] at this
  refine ⟨x, N * n + (-m) * q, θ,
    ((F.isRadial F.μ).add_int_mul_mem_iff (F.isBand _) i x m).1 (hxs ▸ hs), hxI, hθ, ?_,
    (by
      rw [strandParam, add_sub_right_comm a₀, add_sub_right_comm a₀]
      exact D.exp_window_eq rfl _)⟩
  rw [D.strands.add_mul, hxs]
  push_cast
  ring

/-- Points of different strands or levels differ. -/
theorem strandParam_inj {x x' θ θ' : ℝ} {j j' : ℤ} (hx : x ∈ Ico (F.s₀ - 2 * π) F.s₀)
    (hx' : x' ∈ Ico (F.s₀ - 2 * π) F.s₀) (hθ : |θ| ≤ 3 / 4) (hθ' : |θ'| ≤ 3 / 4)
    (he : L j θ = x) (he' : L j' θ' = x')
    (e : strandParam a₀ δ₀ q N j θ = strandParam a₀ δ₀ q N j' θ') :
    x = x' ∧ j = j' := by
  have hb := congrArg γ e
  rw [D.apply_strandParam _ hθ, D.apply_strandParam _ hθ', he, he'] at hb
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, _) (_, _) (hθ.trans_lt (by norm_num))
    (hθ'.trans_lt (by norm_num)) hb
  simp only at h2 hk
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hx'.1, hx'.2, Real.pi_pos]
    have h1' : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hx'.1, hx'.2, Real.pi_pos]
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h1'
    omega
  obtain rfl : x = x' := by rw [hk0] at hk; push_cast at hk; linarith
  subst h2
  exact ⟨rfl, (D.strands.strictMono θ).injective (he.trans he'.symm)⟩

end IsFractionalSystem

section Labels

variable {M R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}

/-- **The label at the point of a strand**, for a slope of either sign: `q` times it is `q` times
the turns of the meridian at the level less the strand. -/
theorem IsFractionalSystem.turnLabel_strandParam_natAbs
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ) (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = F.map (F.band F.μ p))
    (hM2 : ∀ s u, M (s + 2 * π, u) = M (s, u) + 2 * π)
    (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ M R Hw) {x θ : ℝ} {i : Fin (t + 1)}
    (hxi : x ∈ F.level F.μ i) (hθ : |θ| ≤ 3 / 4) {j : ℤ} (he : L j θ = x) :
    (q : ZMod N.natAbs) * turnLabel N.natAbs Hw (strandParam a₀ δ₀ q N j θ) =
      ((q * turns (fun s => M (s, 0)) x - j : ℤ) : ZMod N.natAbs) := by
  set n := strandWindow q N j
  set l := strandTurns q N j
  have hs := strandWindow_spec D.strands.coprime j
  have hN : ((N : ℤ) : ZMod N.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  have hfx : ∀ r, |r| < 1 → F.map (F.band F.μ (x, r)) = 1 := fun r hr => by
    obtain ⟨v, hv⟩ := ((F.isRadial F.μ).mem_iff i (x, r) hr).2 hxi
    rw [← hv, F.map_lower]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hMG (x, 0)).trans (hfx 0 (by simp)))
  have hper : Periodic (fun z => M (z, θ) - z) (2 * π) := fun z => by simp only [hM2]; ring
  have hL : L (N * n) θ = x - l * (2 * π) := by
    have := D.strands.add_mul (N * n) l θ
    rw [hs] at this
    linarith
  have hk : Hw ((a₀ + n * (2 * π) - δ₀ * θ) / q) = ((m - l : ℤ) : ℝ) * (2 * π) := by
    rw [hHw.window n θ hθ, hL]
    have h1 := hper.sub_int_mul_eq (x := x) l
    rw [bandLift_eq_core hM hMG hfx (hθ.trans_lt (by norm_num)), hm] at h1
    push_cast
    linarith
  rw [show strandParam a₀ δ₀ q N j θ = Circle.exp ((a₀ + n * (2 * π) - δ₀ * θ) / q) from rfl,
    turnLabel_exp hHw.degree hN hk, turns_eq (H := fun s => M (s, 0)) hm]
  have : (j : ZMod N.natAbs) = (l : ZMod N.natAbs) * q := by
    rw [← hs]
    push_cast
    rw [hN, zero_mul, zero_add]
  push_cast
  rw [this]
  ring

variable {N : ℕ}

/-- The same for a positive slope, modulo it. -/
theorem IsFractionalSystem.turnLabel_strandParam
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q (N : ℤ) ε b η L γ) (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = F.map (F.band F.μ p))
    (hM2 : ∀ s u, M (s + 2 * π, u) = M (s, u) + 2 * π)
    (hHw : IsFractionalLift F a₀ δ₀ q (N : ℤ) ε b L γ M R Hw) {x θ : ℝ} {i : Fin (t + 1)}
    (hxi : x ∈ F.level F.μ i) (hθ : |θ| ≤ 3 / 4) {j : ℤ} (he : L j θ = x) :
    (q : ZMod N) * turnLabel N Hw (strandParam a₀ δ₀ q N j θ) =
      ((q * turns (fun s => M (s, 0)) x - j : ℤ) : ZMod N) :=
  D.turnLabel_strandParam_natAbs hM hMG hM2 hHw hxi hθ he

/-- **The labels between the windows are bounded**, independently of the slope. -/
theorem IsGapLift.exists_bound {ι : S → Y} (hR : IsGapLift T ι F a₀ δ₀ σ η M R) :
    ∃ B : ℤ, ∀ {q N : ℕ} {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {Hw : ℝ → ℝ},
      0 < q → 0 < ε → |b - F.s₀| + ε * q ≤ η / 2 →
      IsFractionalLift F a₀ δ₀ q (N : ℤ) ε b L γ M R Hw →
      ∀ (n : ℤ) x, x ∈ gapInterval a₀ δ₀ → ∀ i,
        γ (Circle.exp ((x + n * (2 * π)) / q)) ∈ range (F.lower i) →
        ∃ k : ℤ, |k| ≤ q * B ∧
          (q : ZMod N) * turnLabel N Hw (Circle.exp ((x + n * (2 * π)) / q)) = k := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a₀ + δ₀ * (3 / 4)) (b := a₀ + 2 * π - δ₀ * (3 / 4))).prod
    (isCompact_Icc (a := -(η / 2)) (b := η / 2))).exists_bound_of_continuousOn
    hR.continuous.continuousOn
  refine ⟨⌈C / (2 * π)⌉ + 1, fun {q N ε b L γ Hw} hq hε hεη hHw n x hx i hi => ?_⟩
  obtain ⟨k, hk⟩ := hHw.isLift.exists_eq_int_mul (θ := (x + n * (2 * π)) / q) (by
    obtain ⟨v, hv⟩ := hi
    rw [← hv, F.map_lower])
  have hg := hHw.gap n x hx
  rw [hk] at hg
  set r := (N : ℤ) * n % q
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
  have hr1 : r < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
  have hru : |b - F.s₀ + ε * (r : ℝ)| ≤ η / 2 := by
    have h0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have h1 : (r : ℝ) ≤ q := by exact_mod_cast hr1.le
    refine (abs_add_le _ _).trans (le_trans ?_ hεη)
    rw [abs_of_nonneg (mul_nonneg hε.le h0)]
    gcongr
  set d := k - (N : ℤ) * n / q with hd
  have hd' : R (x, b - F.s₀ + ε * r) = (d : ℝ) * (2 * π) := by
    rw [hd]
    push_cast
    linarith
  have hdC : |d| ≤ ⌈C / (2 * π)⌉ := by
    have h1 : |(d : ℝ)| * (2 * π) ≤ C := by
      have := hC (x, b - F.s₀ + ε * r) ⟨hx, abs_le.1 hru⟩
      rwa [hd', Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at this
    have h2 : |(d : ℝ)| ≤ ⌈C / (2 * π)⌉ :=
      ((le_div_iff₀ Real.two_pi_pos).2 h1).trans (Int.le_ceil _)
    exact_mod_cast h2
  refine ⟨q * d - r, (abs_sub _ _).trans ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hr0, Nat.abs_cast, mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hdC (Nat.cast_nonneg q)) hr1.le
  · rw [turnLabel_exp hHw.degree (by push_cast; exact ZMod.natCast_self N) hk]
    have e : (q : ℤ) * k = q * d - r + N * n := by
      have := Int.mul_ediv_add_emod ((N : ℤ) * n) q
      rw [hd]
      linear_combination this
    have := congrArg (fun z : ℤ => (z : ZMod N)) e
    push_cast at this ⊢
    rw [this, ZMod.natCast_self, zero_mul, add_zero]

end Labels

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
