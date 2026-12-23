/-
The basepoints of the knot in the triangles of a bridge.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProfileBand

/-!
# The basepoints in the triangles of a bridge

In the middle of the band two consecutive steps of a bridge are on the plateaus of neighbouring
slots, opposite to the longitude.  So between the two strands of a passage lies the radius of the
longitude exactly where the slots wrap around a turn, once in a period.  A triangle from the first
crossing to a passage therefore holds `zPoint` if such a passage is among those up to the last
one, and `wPoint` if one is among those before it.

## Main results

* `KnotFloer.SurgeryFormula.radius_mem_sweep_iff`: where the sweep holds the longitude.
* `KnotFloer.SurgeryFormula.band_quarter_mem_iff`, `band_neg_quarter_mem_iff`: the two heights.
* `KnotFloer.SurgeryFormula.zPoint_mem_bridgeStrip_iff`, `wPoint_mem_bridgeStrip_iff`: the
  basepoints, with `not_dvd_of_mem_Ioo`: one wrap in a period.
* `KnotFloer.SurgeryFormula.basepoints_notMem_lastStrip`: none in those of the last step.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **The sweep of a plateau holds the radius of the longitude exactly at a wrap** of the slots. -/
theorem radius_mem_sweep_iff {q : ℕ} {ε b ξ ζ s₀ : ℝ} {p : ℕ} (hq : 0 < q) (hε : 0 < ε)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hlo : s₀ - π < b - (p + 1) * ξ)
    (hhi : b + ε * q + (p + 1) * ζ ≤ s₀ + π) (j : ℤ) :
    (∃ l : ℤ, s₀ + l * (2 * π) ∈
      uIcc (b - p * ξ + stepPlateau q ε (fun _ => ζ) p j)
        (b - (p + 1 : ℕ) * ξ + stepPlateau q ε (fun _ => ζ) (p + 1) j)) ↔ (q : ℤ) ∣ j - p := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hres : ∀ s k : ℤ, 0 ≤ s → s < q → slotLevel q ε (s + k * q) = ε * s + k * (2 * π) :=
    fun s k h0 h1 => by
      rw [slotLevel_add_mul hq, slotLevel, Int.ediv_eq_zero_of_lt h0 h1, Int.emod_eq_of_lt h0 h1]
      simp
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpξ : (0 : ℝ) ≤ p * ξ := mul_nonneg hp hξ
  have hpζ : (0 : ℝ) ≤ p * ζ := mul_nonneg hp hζ
  obtain ⟨r, k, h0, h1, hj⟩ : ∃ r k : ℤ, 0 ≤ r ∧ r < q ∧ j - p = r + k * q :=
    ⟨(j - p) % q, (j - p) / q, Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz,
      by linarith [Int.emod_add_mul_ediv (j - p) q]⟩
  have hb : stepPlateau q ε (fun _ => ζ) p j = ε * r + k * (2 * π) - π + p * ζ := by
    rw [stepPlateau, hj, hres r k h0 h1]
  rcases h0.eq_or_lt with rfl | hr
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hb' : stepPlateau q ε (fun _ => ζ) (p + 1) j =
        ε * (q - 1) + (k - 1) * (2 * π) - π + (p + 1) * ζ := by
      rw [stepPlateau, show j - ((p + 1 : ℕ) : ℤ) = ((q : ℤ) - 1) + (k - 1) * q by
        push_cast; linarith, hres _ _ (by omega) (by omega)]
      push_cast
      ring
    refine iff_of_true ⟨k - 1, mem_uIcc.2 (Or.inr ?_)⟩ ⟨k, by rw [hj]; ring⟩
    rw [hb, hb']
    push_cast
    constructor <;> nlinarith
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrq : (r : ℝ) + 1 ≤ q := by exact_mod_cast h1
    have hb' : stepPlateau q ε (fun _ => ζ) (p + 1) j =
        ε * (r - 1) + k * (2 * π) - π + (p + 1) * ζ := by
      rw [stepPlateau, show j - ((p + 1 : ℕ) : ℤ) = (r - 1) + k * q by push_cast; linarith,
        hres _ _ (by omega) (by omega)]
      push_cast
      ring
    refine iff_of_false ?_ fun hd => ?_
    · rintro ⟨l, hl⟩
      rw [hb, hb'] at hl
      push_cast at hl
      have h2 : ε * r + ε ≤ ε * q := by nlinarith
      have h3 : ε ≤ ε * r := by nlinarith
      obtain ⟨hl1, hl2⟩ : (k : ℝ) - 1 < l ∧ (l : ℝ) < k := by
        rcases mem_uIcc.1 hl with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> constructor <;> nlinarith [Real.pi_pos]
      have : k - 1 < l := by exact_mod_cast hl1
      have : l < k := by exact_mod_cast hl2
      omega
    · rw [hj] at hd
      exact absurd (Int.le_of_dvd hr ((Int.dvd_add_left (dvd_mul_left _ _)).1 hd)) (not_le.2 h1)

/-- **One wrap in a period.** -/
theorem not_dvd_of_mem_Ioo {q : ℕ} {N : ℤ} (h : IsCoprime (q : ℤ) N) {n₀ i w c : ℤ}
    (hi : i ∈ Ioc n₀ (n₀ + q)) (hw : w ∈ Ioo n₀ i) (hc : (q : ℤ) ∣ N * i - c) :
    ¬(q : ℤ) ∣ N * w - c := by
  intro hd
  have := dvd_sub hc hd
  rw [show N * i - c - (N * w - c) = N * (i - w) by ring] at this
  have := Int.le_of_dvd (by linarith [hw.2]) (h.dvd_of_dvd_mul_left this)
  linarith [hw.1, hi.2]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}
  {L' L : ℤ → ℝ → ℝ} {n₀ i : ℤ} {θ₁ s : ℝ}

/-- **The height `1 / 4` on a strip** from a crossing left of the descent to the passage `i`: the
windows after the crossing up to `i`. -/
theorem band_quarter_mem_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hθ₁ : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) (hi : n₀ < i) :
    F.band F.μ (s, 1 / 4) ∈ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L'))
        (stackedLevel N a₀ δ₀ (angleStrands σ L)) (a₀ + n₀ * (2 * π) - δ₀ * θ₁)
        (a₀ + i * (2 * π)) ↔
      ∃ w ∈ Ioc n₀ i, ∃ l : ℤ,
        s + l * (2 * π) ∈ uIcc (L (N * w) (1 / 4)) (L' (N * w) (1 / 4)) := by
  have hπ := Real.pi_gt_three
  have hδ := W.pos
  have hδ1 := W.le_one
  have hi' : (n₀ : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have hd1 := mul_lt_mul_of_pos_left hθ₁.1 hδ
  have hd2 := mul_lt_mul_of_pos_left hθ₁.2 hδ
  rw [band_mem_stepStrip_iff W hι (by norm_num), uIcc_of_le (by nlinarith)]
  constructor
  · rintro ⟨w, l, ⟨h1, h2⟩, h3⟩
    refine ⟨w, ⟨?_, ?_⟩, l, h3⟩
    · have : (n₀ : ℝ) < w := by nlinarith
      exact_mod_cast this
    · have : (w : ℝ) < i + 1 := by nlinarith
      have : w < i + 1 := by exact_mod_cast this
      omega
  · rintro ⟨w, ⟨h1, h2⟩, l, h3⟩
    have h1' : (n₀ : ℝ) + 1 ≤ w := by exact_mod_cast h1
    have h2' : (w : ℝ) ≤ i := by exact_mod_cast h2
    exact ⟨w, l, ⟨by nlinarith, by nlinarith⟩, h3⟩

/-- **The height `-1 / 4`**: the windows after the crossing before `i`. -/
theorem band_neg_quarter_mem_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hθ₁ : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) (hi : n₀ < i) :
    F.band F.μ (s, -(1 / 4)) ∈ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L'))
        (stackedLevel N a₀ δ₀ (angleStrands σ L)) (a₀ + n₀ * (2 * π) - δ₀ * θ₁)
        (a₀ + i * (2 * π)) ↔
      ∃ w ∈ Ioo n₀ i, ∃ l : ℤ,
        s + l * (2 * π) ∈ uIcc (L (N * w) (-(1 / 4))) (L' (N * w) (-(1 / 4))) := by
  have hπ := Real.pi_gt_three
  have hδ := W.pos
  have hδ1 := W.le_one
  have hi' : (n₀ : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have hd1 := mul_lt_mul_of_pos_left hθ₁.1 hδ
  have hd2 := mul_lt_mul_of_pos_left hθ₁.2 hδ
  rw [band_mem_stepStrip_iff W hι (by norm_num), uIcc_of_le (by nlinarith)]
  constructor
  · rintro ⟨w, l, ⟨h1, h2⟩, h3⟩
    refine ⟨w, ⟨?_, ?_⟩, l, h3⟩
    · have : (n₀ : ℝ) < w := by nlinarith
      exact_mod_cast this
    · have : (w : ℝ) < i := by nlinarith
      exact_mod_cast this
  · rintro ⟨w, ⟨h1, h2⟩, l, h3⟩
    have h1' : (n₀ : ℝ) + 1 ≤ w := by exact_mod_cast h1
    have h2' : (w : ℝ) + 1 ≤ i := by exact_mod_cast h2
    exact ⟨w, l, ⟨by nlinarith, by nlinarith⟩, h3⟩

variable {n : ℤ} {m p : ℕ} {ε b ξ ζ : ℝ} {κ : ℤ → ℝ}

/-- **`zPoint` in the triangle of a bridge.** -/
theorem zPoint_mem_bridgeStrip_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hq : 0 < q) (hε : 0 < ε) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hlo : F.s₀ - π < b - (p + 1) * ξ)
    (hhi : b + ε * q + (p + 1) * ζ ≤ F.s₀ + π) (hθ₁ : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4)))
    (hi : n₀ < i) :
    F.zPoint ∈ pairStrip T ι
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ p)))
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1))))
        (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π)) ↔
      ∃ w ∈ Ioc n₀ i, (q : ℤ) ∣ N * w - p := by
  rw [WindingFrame.zPoint, band_quarter_mem_iff W hι hθ₁ hi]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [stepLevel_middle ⟨by norm_num, le_rfl⟩, stepLevel_middle ⟨by norm_num, le_rfl⟩]
  simp only [uIcc_comm (b - ((p + 1 : ℕ) : ℝ) * ξ + _) _]
  exact radius_mem_sweep_iff hq hε hξ hζ hlo hhi _

/-- **`wPoint` in the triangle of a bridge.** -/
theorem wPoint_mem_bridgeStrip_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hq : 0 < q) (hε : 0 < ε) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hlo : F.s₀ - π < b - (p + 1) * ξ)
    (hhi : b + ε * q + (p + 1) * ζ ≤ F.s₀ + π) (hθ₁ : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4)))
    (hi : n₀ < i) :
    F.wPoint ∈ pairStrip T ι
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ p)))
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1))))
        (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π)) ↔
      ∃ w ∈ Ioo n₀ i, (q : ℤ) ∣ N * w - p := by
  rw [WindingFrame.wPoint, band_neg_quarter_mem_iff W hι hθ₁ hi]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [stepLevel_middle ⟨le_rfl, by norm_num⟩, stepLevel_middle ⟨le_rfl, by norm_num⟩]
  simp only [uIcc_comm (b - ((p + 1 : ℕ) : ℝ) * ξ + _) _]
  exact radius_mem_sweep_iff hq hε hξ hζ hlo hhi _

/-- **The last step sweeps no radius of the longitude** on its plateau: in every strip of it and
the twisted curve with `a` left turns both basepoints are missing. -/
theorem basepoints_notMem_lastStrip (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hq : 0 < q) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ) {a : ℕ} (hp : p = a * q) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτε : τ < ε) (hlo : F.s₀ - π < b - p * ξ)
    (hhi : b + ε * q + p * ζ ≤ F.s₀ + π) (x₀ x₁ : ℝ) :
    F.zPoint ∉ pairStrip T ι
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ p)))
        (stackedLevel N a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b - p * ξ + τ)))) x₀ x₁ ∧
      F.wPoint ∉ pairStrip T ι
        (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ p)))
        (stackedLevel N a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b - p * ξ + τ)))) x₀ x₁ := by
  have key : ∀ (θ : ℝ), θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → ∀ j l : ℤ,
      F.s₀ + l * (2 * π) ∉ uIcc (twistLevel q n m a ε (b - p * ξ + τ) j θ)
        (stepLevel q n m ε b ξ (fun _ => ζ) κ p j θ) := by
    intro θ hθ j l hl
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    set r := j % q with hr
    set k := j / q with hk
    have h0 : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg j hqz.ne'
    have h1 : (r : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos j hqz
    have hs : slotLevel q ε j = ε * r + k * (2 * π) := by
      rw [slotLevel, ← hr, ← hk]
      ring
    have hs' : slotLevel q ε (j - p) = ε * r + (k - a) * (2 * π) := by
      rw [hp, show j - ((a * q : ℕ) : ℤ) = j + (-(a : ℤ)) * q by push_cast; ring,
        slotLevel_add_mul hq, hs]
      push_cast
      ring
    rw [twistLevel_middle hθ, stepLevel_middle hθ, stepPlateau, hs, hs'] at hl
    have h2 : ε * r + ε ≤ ε * q := by nlinarith
    have h3 : 0 ≤ ε * r := mul_nonneg hε.le h0
    have hpξ : (0 : ℝ) ≤ p * ξ := mul_nonneg (Nat.cast_nonneg p) hξ
    have hpζ : (0 : ℝ) ≤ p * ζ := mul_nonneg (Nat.cast_nonneg p) hζ
    obtain ⟨hl1, hl2⟩ : (k : ℝ) - a - 1 < l ∧ (l : ℝ) < k - a := by
      rcases mem_uIcc.1 hl with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> constructor <;> nlinarith [Real.pi_pos]
    have : k - a - 1 < l := by exact_mod_cast hl1
    have : l < k - a := by exact_mod_cast hl2
    omega
  constructor <;> intro h
  · rw [WindingFrame.zPoint, band_mem_stepStrip_iff W hι (by norm_num)] at h
    obtain ⟨w, l, -, hl⟩ := h
    exact key _ ⟨by norm_num, le_rfl⟩ _ l hl
  · rw [WindingFrame.wPoint, band_mem_stepStrip_iff W hι (by norm_num)] at h
    obtain ⟨w, l, -, hl⟩ := h
    exact key _ ⟨le_rfl, by norm_num⟩ _ l hl

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
