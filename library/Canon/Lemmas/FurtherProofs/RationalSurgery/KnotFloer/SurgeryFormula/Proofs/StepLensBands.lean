/-
Bands and graphs at a lens of the strands of two steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepBandPlaces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies

/-!
# Bands at a lens of two steps

In a step system let a strand of the second curve and one of the first bound a lens in the band of
the meridian, thinner than a band about the first curve, with the other strands further away.  In
that band, run forwards or backwards from a point over the lens, and in bands about the first wave
over the tunnels, the first family is the cores and the second is the graphs of two functions,
which near the lens are the angle between the two strands and elsewhere the difference of the
waves.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepLens`: the lens.
* `KnotFloer.SurgeryFormula.stepCorner`: its first corner with those over the tunnels.
* `KnotFloer.SurgeryFormula.lensBands`, `lensGraph`: the bands and the graph at the meridian.

## Main results

* `KnotFloer.SurgeryFormula.isBandFamily_lensBands`: the bands.
* `KnotFloer.SurgeryFormula.lensGraph_window`: the graph near the lens.
* `KnotFloer.SurgeryFormula.IsStepLens.eq_lensGraph`: near the lens there is only the graph.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy
  (IsBand IsPositiveAt IsBandFamily wave waveArg waveNorm abs_wave_le periodic_wave contDiff_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Two waves in general position differ by less than a half. -/
theorem IsStepWaves.waveNorm_lt_half {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    {F : WindingFrame S (t + 1)} {v' v : ℝ × ℝ} (h : IsStepWaves F v' v) :
    waveNorm v' v < 1 / 2 := by
  have hX : 0 < |v.1| + |v'.1| := by
    by_contra! hle
    exact h.det_ne (by
      rw [abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg v'.1]) (abs_nonneg v.1)),
        abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg v.1]) (abs_nonneg v'.1))]
      ring)
  have hZ : 0 < |v.2| + |v'.2| := by
    by_contra! hle
    exact h.det_ne (by
      rw [abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg v'.2]) (abs_nonneg v.2)),
        abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg v.2]) (abs_nonneg v'.2))]
      ring)
  have h1 : |(v - v').1| ≤ |v.1| + |v'.1| := abs_sub _ _
  have h2 : |(v - v').2| ≤ |v.2| + |v'.2| := abs_sub _ _
  have hs : (v - v').1 ^ 2 + (v - v').2 ^ 2 < (1 / 2) ^ 2 := by
    nlinarith [sq_abs (v - v').1, sq_abs (v - v').2, abs_nonneg (v - v').1,
      abs_nonneg (v - v').2, mul_pos hX hZ, h.small, h.small']
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [waveNorm, Complex.sq_norm, Complex.normSq_apply]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

/-- *A lens of two strands*: from `θ₁` to `θ₂` the strand `j` of the second curve lies beside the
strand `i` of the first on the side of `r`, outside on the other side, and no further than `δ`
all along, the other strands being `γ₀` away; a compact connected set off both families holds the
basepoint and, at the height of the first corner, a point on either side of the lens with no
strand between. -/
structure IsStepLens (F : WindingFrame S (t + 1)) (L' L : ℤ → ℝ → ℝ) (v' v : ℝ × ℝ)
    (γ' γ : Circle → S) (γ₀ δ : ℝ) (x : S) (i j : ℤ) (r : Bool) (θlo θ₁ θ₂ θhi : ℝ) : Prop where
  order : -(3 / 4) < θlo ∧ θlo < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θhi ∧ θhi < 3 / 4
  gaps : ∀ k θ, γ₀ ≤ L' (k + 1) θ - L' k θ
  near : ∀ θ ∈ Icc θlo θhi, |L j θ - L' i θ| ≤ δ
  zero : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ), L j θ = L' i θ
  sign : ∀ θ ∈ Ioo θ₁ θ₂, 0 < turnSign r * (L j θ - L' i θ)
  outside : ∀ θ ∈ Ioo θlo θ₁ ∪ Ioo θ₂ θhi, turnSign r * (L j θ - L' i θ) < 0
  apart : ∀ θ ∈ Icc θlo θhi, ∀ k ≠ j, γ₀ ≤ |L k θ - L' i θ|
  seen : ∃ (R : Set S) (sₗ sᵤ : ℝ), IsCompact R ∧ IsPreconnected R ∧ x ∈ R ∧
    Disjoint R (circleSet (waveFamily F v' γ')) ∧ Disjoint R (circleSet (waveFamily F v γ)) ∧
    F.band F.μ (sₗ, cond r θ₁ θ₂) ∈ R ∧ F.band F.μ (sᵤ, cond r θ₁ θ₂) ∈ R ∧
    L' i (cond r θ₁ θ₂) ∈ Ioo sₗ sᵤ ∧
    ∀ s ∈ Icc sₗ sᵤ, s ≠ L' i (cond r θ₁ θ₂) →
      ∀ k, s ≠ L' k (cond r θ₁ θ₂) ∧ s ≠ L k (cond r θ₁ θ₂)

/-- The first corner of the lens and the first crossings of the waves over the tunnels. -/
def stepCorner (F : WindingFrame S (t + 1)) (L' : ℤ → ℝ → ℝ) (v' v : ℝ × ℝ) (i : ℤ) (θ : ℝ)
    (k : Fin (t + 1)) : S :=
  if k = F.μ then F.band F.μ (L' i θ, θ) else F.band k (waveArg v' v, wave v' (waveArg v' v))

/-- Over a window the glued angles are those of the strand. -/
theorem stackedLevel_window (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hL : IsBandStrands q N ε b L)
    {θ : ℝ} (hθ : |θ| ≤ 3 / 4) (n l : ℤ) :
    stackedLevel N a₀ δ₀ (angleStrands σ L) (a₀ + n * (2 * π) - δ₀ * θ) + l * (2 * π) =
      σ (L (N * n + l * q) θ, θ) := by
  rw [IsAngleStrands.stackedLevel_band W.pos W.le_one n (hθ.trans (by norm_num)),
    angleStrands_middle hθ, hL.add_mul, angle_add_int_mul W]

/-- The height in the band of the meridian over the parameter `s` of a turned curve. -/
def lensAngle (q : ℕ) (δ₀ θm φ : ℝ) (r : Bool) (s : ℝ) : ℝ :=
  θm - turnSign r * ((q : ℝ) / δ₀) * (s - φ)

/-- The shift of the parameter in the window `n`. -/
def lensShift (q : ℕ) (a₀ δ₀ : ℝ) (n : ℤ) (θm φ : ℝ) (r : Bool) : ℝ :=
  (a₀ + n * (2 * π) - δ₀ * θm) / q - turnSign r * φ

/-- The turned parameter in the window `n` is over the height `lensAngle`. -/
theorem mul_lensShift_add (hq : 0 < q) (hδ : 0 < δ₀) (n : ℤ) (θm φ : ℝ) (r : Bool) (s : ℝ) :
    (q : ℝ) * (lensShift q a₀ δ₀ n θm φ r + turnSign r * s) =
      a₀ + n * (2 * π) - δ₀ * lensAngle q δ₀ θm φ r s := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [lensShift, lensAngle]
  field_simp [hδ.ne']
  ring

/-- The bands: sheared bands about the wave `v'` over the tunnels, the turned band `G₀` at the
meridian. -/
def lensBands (F : WindingFrame S (t + 1)) (v' : ℝ × ℝ) (G₀ : ℝ × ℝ → S) (c : ℝ) (r : Bool) :
    Fin (t + 1) → ℝ × ℝ → S :=
  update (fun k p => F.band k (p.1, wave v' p.1 + 1 / 2 * p.2)) F.μ
    fun p => G₀ (c + turnSign r * p.1, turnSign r * p.2)

/-- The band at the meridian. -/
theorem lensBands_self (G₀ : ℝ × ℝ → S) (c : ℝ) (r : Bool) (p : ℝ × ℝ) :
    lensBands F v' G₀ c r F.μ p = G₀ (c + turnSign r * p.1, turnSign r * p.2) := by
  simp [lensBands]

/-- The band at a tunnel. -/
theorem lensBands_of_ne (G₀ : ℝ × ℝ → S) (c : ℝ) (r : Bool) {k : Fin (t + 1)} (hk : k ≠ F.μ) :
    lensBands F v' G₀ c r k = fun p => F.band k (p.1, wave v' p.1 + 1 / 2 * p.2) :=
  update_of_ne hk ..

/-- A sign does not change absolute values. -/
theorem abs_turnSign_mul (r : Bool) (y : ℝ) : |turnSign r * y| = |y| := by
  cases r <;> simp [turnSign]

/-- The heights of a sheared band. -/
theorem abs_sheared_le (hv : |v'.1| + |v'.2| ≤ 1 / 4) {s y : ℝ} (hy : |y| < 1) :
    |wave v' s + 1 / 2 * y| ≤ 3 / 4 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (one_half_pos (α := ℝ))]
  linarith [(abs_wave_le v' s).trans hv]

/-- The graph at the meridian: the angle between the glued strands of two windows, in units of
the width and with the sign of the turn. -/
def lensGraph (q : ℕ) (N : ℤ) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (L' L : ℤ → ℝ → ℝ) (ρ : ℝ)
    (n₁ k₁ n₂ k₂ : ℤ) (θm φ : ℝ) (r : Bool) (s : ℝ) : ℝ :=
  turnSign r * (stackedLevel N a₀ δ₀ (angleStrands σ L)
      (q * (lensShift q a₀ δ₀ n₂ θm φ r + turnSign r * s)) + k₂ * (2 * π) -
    stackedLevel N a₀ δ₀ (angleStrands σ L')
      (q * (lensShift q a₀ δ₀ n₁ θm φ r + turnSign r * s)) - k₁ * (2 * π)) / ρ

/-- The graph is smooth. -/
theorem contDiff_lensGraph (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L) (ρ : ℝ)
    (n₁ k₁ n₂ k₂ : ℤ) (θm φ : ℝ) (r : Bool) :
    ContDiff ℝ ∞ (lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r) := by
  have h' := ((hL'.isAngleStrands W hι).isSlopeLevel W.pos W.le_one (a₀ := a₀)).contDiff
  have h := ((hL.isAngleStrands W hι).isSlopeLevel W.pos W.le_one (a₀ := a₀)).contDiff
  have hp : ∀ n, ContDiff ℝ ∞ fun s : ℝ =>
      (q : ℝ) * (lensShift q a₀ δ₀ n θm φ r + turnSign r * s) := fun n =>
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  exact (contDiff_const.mul ((((h.comp (hp n₂)).add contDiff_const).sub (h'.comp (hp n₁))).sub
    contDiff_const)).div_const ρ

variable {ρ : ℝ} {G₀ : ℝ × ℝ → S} {n₁ k₁ n₂ k₂ : ℤ} {θm φ : ℝ} {r : Bool}

/-- **Near the lens the graph is the angle between the two strands.** -/
theorem lensGraph_window (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hL' : IsBandStrands q N ε b' L')
    (hL : IsBandStrands q N ε b L) {i j : ℤ} (hi : i = N * n₁ + k₁ * q) (hj : j = N * n₂ + k₂ * q)
    {s : ℝ} (hs : |lensAngle q δ₀ θm φ r s| ≤ 3 / 4) :
    lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r s =
      turnSign r * (σ (L j (lensAngle q δ₀ θm φ r s), lensAngle q δ₀ θm φ r s) -
        σ (L' i (lensAngle q δ₀ θm φ r s), lensAngle q δ₀ θm φ r s)) / ρ := by
  rw [lensGraph, mul_lensShift_add hL.pos W.pos, mul_lensShift_add hL.pos W.pos, hi, hj,
    ← stackedLevel_window W hL hs, ← stackedLevel_window W hL' hs]
  ring

section Band

variable (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
  (hL' : IsBandStrands q N ε b' L')
  (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L')) ρ G₀)

include W hι hL' hG₀

/-- A point of the band over the window of the lens. -/
theorem exists_lens_point {i : ℤ} (hi : i = N * n₁ + k₁ * q) {θ y w : ℝ}
    (hy : (q : ℝ) * y = a₀ + n₁ * (2 * π) - δ₀ * θ) (hθ : |θ| ≤ 3 / 4) (hw : |w| < 1) :
    ∃ s, σ (s, θ) = σ (L' i θ, θ) + ρ * w ∧ G₀ (y, w) = F.band F.μ (s, θ) := by
  obtain ⟨s, hs, hGs⟩ := hG₀.exists_band_eq W hι hy (hθ.trans_lt (by norm_num)) hw
  refine ⟨s + k₁ * (2 * π), ?_, hGs.trans ((F.isBand F.μ).periodic_int k₁ s θ).symm⟩
  rw [angle_add_int_mul W, hs, hi, hL'.add_mul, angle_add_int_mul W, angleStrands_middle hθ]
  ring

omit hL' in
/-- **The second curve follows the graph** where that is in the band. -/
theorem apply_exp_lensGraph (hL : IsBandStrands q N ε b L)
    (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) {s : ℝ}
    (hs : |lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r s| < 1) :
    γ (Circle.exp (lensShift q a₀ δ₀ n₂ θm φ r + turnSign r * s)) =
      G₀ (lensShift q a₀ δ₀ n₁ θm φ r + turnSign r * s,
        turnSign r * lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r s) := by
  refine hG₀.eq_of_torusPoint hι (l := k₁ - k₂)
    (w := stackedLevel N a₀ δ₀ (angleStrands σ L)
      (q * (lensShift q a₀ δ₀ n₂ θm φ r + turnSign r * s))) (by rwa [abs_turnSign_mul]) ?_ ?_
  · rw [hγ.apply_eq, ((hL.isAngleStrands W hι).isSlopeLevel W.pos W.le_one).torusLoop_exp]
    refine torusPoint_eq_iff.2 ⟨⟨n₂ - n₁, ?_⟩, 0, by simp⟩
    rw [mul_lensShift_add hL.pos W.pos, mul_lensShift_add hL.pos W.pos]
    push_cast
    ring
  · rw [lensGraph]
    have e : ∀ z, ρ * (turnSign r * (turnSign r * z / ρ)) = z := fun z => by
      cases r <;> simp only [turnSign, cond_true, cond_false] <;> field_simp [hG₀.pos.ne']
    rw [e]
    push_cast
    ring

/-- **The bands** avoid a point off the middles of the tunnels' bands and the band of the curve. -/
theorem isBandFamily_lensBands [RiemannSurface S] (hv : |v'.1| + |v'.2| ≤ 1 / 4)
    (hgap : IsFamilyGap T φT ι F σ η)
    (hb : ∀ k, ∃ l : ℤ, |b' + slotLevel q ε k - l * (2 * π) - F.s₀| + ρ ≤ η) {x : S}
    (hxt : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → x ≠ F.band k p)
    (hxs : ∀ y w, |w| < ρ →
      ι x ≠ torusPoint T y (stackedLevel N a₀ δ₀ (angleStrands σ L') y + w)) (c : ℝ) (r : Bool) :
    IsBandFamily {x} (lensBands F v' G₀ c r) ∧
      ∀ k, IsPositiveAt (lensBands F v' G₀ c r k) 0 := by
  have hA' := hL'.isAngleStrands W hι
  have hsh : ∀ p : ℝ × ℝ, |p.2| < 1 → |wave v' p.1 + 1 / 2 * p.2| ≤ 3 / 4 :=
    fun p hp => abs_sheared_le hv hp
  have hband : ∀ k, IsBand (lensBands F v' G₀ c r k) ∧
      IsPositiveAt (lensBands F v' G₀ c r k) 0 := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [lensBands, update_self]
      obtain ⟨hb₁, hb₂⟩ := hG₀.isBand.turn c r
      exact ⟨hb₁, hb₂ (hG₀.bandArea_pos W hι hA' (p := (0, 0)) (by simp))⟩
    · rw [lensBands_of_ne G₀ c r hk]
      have hb : ∀ s, |wave v' s| + 1 / 2 ≤ 1 := fun s => by
        linarith [(abs_wave_le v' s).trans hv]
      exact ⟨(F.isBand k).shear (contDiff_wave v') (periodic_wave v') one_half_pos hb,
        (F.isBand k).isPositiveAt_shear (F.isPositiveAt_band k) (contDiff_wave v') one_half_pos
          hb⟩
  have hne : ∀ {k}, k ≠ F.μ → ∀ {p : ℝ × ℝ} {y w : ℝ}, |p.2| ≤ 3 / 4 → |w| < 1 →
      F.band k p ≠ G₀ (y, w) := fun hk p y w hp hw =>
    hG₀.band_ne W hι hA' hgap (fun l => by
      rw [angleStrands, heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
        hL'.left l (-1) (by norm_num)]
      ring) hb hk hp hw
  refine ⟨⟨fun k => (hband k).1, fun k l p p' hp hp' he => ?_, fun k p hp hxp => ?_⟩,
    fun k => (hband k).2⟩
  · rcases eq_or_ne k F.μ with rfl | hk <;> rcases eq_or_ne l F.μ with rfl | hl
    · rfl
    · rw [lensBands_self, lensBands_of_ne G₀ c r hl] at he
      exact absurd he.symm (hne hl (hsh p' hp') (by rwa [abs_turnSign_mul]))
    · rw [lensBands_self, lensBands_of_ne G₀ c r hk] at he
      exact absurd he (hne hk (hsh p hp) (by rwa [abs_turnSign_mul]))
    · rw [lensBands_of_ne G₀ c r hk, lensBands_of_ne G₀ c r hl] at he
      exact F.band_disjoint k l _ _ ((hsh p hp).trans_lt (by norm_num))
        ((hsh p' hp').trans_lt (by norm_num)) he
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [lensBands_self, mem_singleton_iff] at hxp
      refine hxs _ (ρ * (turnSign r * p.2)) ?_
        ((congrArg ι hxp.symm).trans (hG₀.apply_eq _ (by rwa [abs_turnSign_mul])))
      rw [abs_mul, abs_of_pos hG₀.pos, abs_turnSign_mul]
      exact mul_lt_of_lt_one_right hG₀.pos hp
    · rw [lensBands_of_ne G₀ c r hk, mem_singleton_iff] at hxp
      exact hxt k hk _ (hsh p hp) hxp.symm

end Band

namespace IsStepLens

variable {γ₀ δ : ℝ} {x : S} {i j : ℤ} {θlo θ₁ θ₂ θhi : ℝ}
  (H : IsStepLens F L' L v' v γ' γ γ₀ δ x i j r θlo θ₁ θ₂ θhi) (hW : IsBandWidth σ γ₀ ρ δ)

include H

/-- The heights of the lens are inside the middle three quarters. -/
theorem abs_lt_of_mem {θ : ℝ} (hθ : θ ∈ Icc θlo θhi) : |θ| < 3 / 4 :=
  abs_lt.2 ⟨by linarith [hθ.1, H.order.1], by linarith [hθ.2, H.order.2.2.2.2]⟩

include hW

/-- A point near the strand `i` on the first curve is on that strand. -/
theorem eq_first (hL' : IsBandStrands q N ε b' L') {θ s : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hs : |σ (s, θ) - σ (L' i θ, θ)| < 8 * ρ) {k : ℤ} (hk : s = L' k θ) : s = L' i θ := by
  by_contra hne
  have hki : k ≠ i := fun e => hne (e ▸ hk)
  have hm : Monotone fun l => L' l θ := (hL'.strictMono θ).monotone
  have hgap : γ₀ ≤ |L' k θ - L' i θ| := by
    rcases lt_or_gt_of_ne hki with h | h
    · refine le_trans ?_ (neg_le_abs _)
      have h1 : L' (k + 1) θ ≤ L' i θ := hm h
      linarith [H.gaps k θ]
    · refine le_trans ?_ (le_abs_self _)
      have h1 : L' (i + 1) θ ≤ L' k θ := hm h
      linarith [H.gaps i θ]
  exact hs.not_ge (hk ▸ hW.abs_apart (hθ.trans (by norm_num)) hgap)

/-- A point near it on the second curve is on the strand `j`. -/
theorem eq_second {θ s : ℝ} (hθ : θ ∈ Icc θlo θhi)
    (hs : |σ (s, θ) - σ (L' i θ, θ)| < 8 * ρ) {k : ℤ} (hk : s = L k θ) : s = L j θ := by
  by_contra hne
  exact hs.not_ge (hk ▸ hW.abs_apart ((H.abs_lt_of_mem hθ).le.trans (by norm_num))
    (H.apart θ hθ k fun e => hne (e ▸ hk)))

omit hW in
/-- The graph stays below one half over the lens. -/
theorem abs_lensGraph_le (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hW : IsBandWidth σ γ₀ ρ δ)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L)
    (hi : i = N * n₁ + k₁ * q) (hj : j = N * n₂ + k₂ * q) {s : ℝ}
    (hs : lensAngle q δ₀ θm φ r s ∈ Icc θlo θhi) :
    |lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r s| ≤ 1 / 2 := by
  rw [lensGraph_window W hL' hL hi hj (H.abs_lt_of_mem hs).le, abs_div, abs_turnSign_mul,
    abs_of_pos hW.pos, div_le_iff₀ hW.pos]
  exact (hW.near _ _ _ ((H.abs_lt_of_mem hs).le.trans (by norm_num)) (H.near _ hs)).trans_eq
    (by ring)

/-- **Near the lens there is only the graph.** -/
theorem eq_lensGraph
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L')) ρ G₀)
    (hi : i = N * n₁ + k₁ * q) (hj : j = N * n₂ + k₂ * q) {s y : ℝ}
    (hs : lensAngle q δ₀ θm φ r s ∈ Icc θlo θhi) (hy : |y| < 1)
    (hmem : G₀ (lensShift q a₀ δ₀ n₁ θm φ r + turnSign r * s, turnSign r * y) ∈
      circleSet (waveFamily F v γ)) :
    y = lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r s := by
  have W := D.upper.frame
  have hι := D.upper.injective
  have h34 := H.abs_lt_of_mem hs
  obtain ⟨s', hs', hG'⟩ := exists_lens_point W hι D.upper.strands hG₀ hi
    (mul_lensShift_add D.lower.strands.pos W.pos n₁ θm φ r s) h34.le
    (by rwa [abs_turnSign_mul] : |turnSign r * y| < 1)
  obtain ⟨l, o, ho⟩ := mem_iUnion.1 hmem
  rw [hG'] at ho
  rcases eq_or_ne l F.μ with rfl | hl
  swap
  · obtain ⟨o', rfl⟩ := Circle.exp_surjective o
    rw [waveFamily_exp v γ hl] at ho
    exact absurd (F.band_disjoint l F.μ _ _
      (((abs_wave_le v o').trans D.waves.small).trans_lt (by norm_num))
      (h34.trans (by norm_num)) ho) hl
  rw [waveFamily_self] at ho
  obtain ⟨l, hl⟩ := (D.lower.curve.band_mem_middle_iff D.lower.strands W hι h34.le).1 ⟨o, ho⟩
  have hlt : |σ (s', lensAngle q δ₀ θm φ r s) -
      σ (L' i (lensAngle q δ₀ θm φ r s), lensAngle q δ₀ θm φ r s)| < 8 * ρ := by
    rw [hs', add_sub_cancel_left, abs_mul, abs_of_pos hW.pos, abs_turnSign_mul]
    linarith [mul_lt_of_lt_one_right hW.pos hy, hW.pos]
  rw [H.eq_second hW hs hlt hl] at hs'
  rw [lensGraph_window W D.upper.strands D.lower.strands hi hj h34.le, hs', add_sub_cancel_left]
  cases r <;> simp only [turnSign, cond_true, cond_false] <;> field_simp [hW.pos.ne']

end IsStepLens

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
