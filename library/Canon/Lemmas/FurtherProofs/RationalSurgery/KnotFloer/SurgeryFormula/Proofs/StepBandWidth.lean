/-
A width of bands that only depends on how far apart the strands are.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallBand

/-!
# Widths of bands about curves of band strands

Across the band of the meridian the torus angle increases with the level, periodically, so levels
at least `γ₀` apart have angles apart by a bound that does not depend on the height, and near
levels have near angles.  Hence one width serves all curves of band strands whose neighbours are
`γ₀` apart and whose slots are well inside the gap about the longitude.

## Main definitions

* `KnotFloer.SurgeryFormula.IsBandWidth`: the width.

## Main results

* `KnotFloer.SurgeryFormula.exists_isBandWidth`: it exists.
* `KnotFloer.SurgeryFormula.IsBandWidth.exists_isCurveBand`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The cut off height is at most `15 / 16`. -/
theorem abs_clampedHeight_le (θ : ℝ) : |clampedHeight θ| ≤ 15 / 16 := by
  rcases lt_or_ge |θ| (15 / 16 : ℝ) with h | h
  · rw [clampedHeight, abs_mul, abs_of_nonneg (heightCutoff_mem _ _ θ).1]
    exact (mul_le_of_le_one_right (abs_nonneg θ) (heightCutoff_mem _ _ θ).2).trans h.le
  · rw [clampedHeight, heightCutoff_of_ge (by norm_num) h, mul_zero, abs_zero]
    norm_num

/-- *A width for levels `γ₀` apart*: their angles are eight widths apart, while angles of levels
nearer than `δ` are at most half a width apart. -/
structure IsBandWidth (σ : ℝ × ℝ → ℝ) (γ₀ ρ δ : ℝ) : Prop where
  pos : 0 < ρ
  near_pos : 0 < δ
  le : 8 * ρ ≤ γ₀
  apart : ∀ θ s s', |θ| ≤ 15 / 16 → γ₀ ≤ s' - s → 8 * ρ ≤ σ (s', θ) - σ (s, θ)
  near : ∀ θ s s', |θ| ≤ 15 / 16 → |s' - s| ≤ δ → |σ (s', θ) - σ (s, θ)| ≤ ρ / 2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {q : ℕ} {N : ℤ}

/-- **A width exists.** -/
theorem exists_isBandWidth {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → Y}
    {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) {γ₀ : ℝ} (hγ : 0 < γ₀) :
    ∃ ρ δ, IsBandWidth σ γ₀ ρ δ := by
  have hπ := Real.two_pi_pos
  have hc := W.contDiff_angle.continuous
  set I : Set ℝ := Icc (-(15 / 16)) (15 / 16)
  obtain ⟨⟨s₁, θ₁⟩, hm, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := -(15 / 16 : ℝ)) (b := 15 / 16))).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, hπ.le⟩, by norm_num, by norm_num⟩
    (f := fun p : ℝ × ℝ => σ (p.1 + γ₀, p.2) - σ p)
    ((hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hc).continuousOn
  set M := σ (s₁ + γ₀, θ₁) - σ (s₁, θ₁) with hMdef
  have hM : 0 < M := sub_pos.2 (strictMono_angle W hι
    ((abs_le.2 ⟨hm.2.1, hm.2.2⟩).trans_lt (by norm_num)) (lt_add_of_pos_right s₁ hγ))
  set ρ := min γ₀ M / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2 * π + 1)).prod
      (isCompact_Icc (a := -(15 / 16 : ℝ)) (b := 15 / 16)) |>.uniformContinuousOn_of_continuous
      hc.continuousOn) (ρ / 2) (by positivity)
  refine ⟨ρ, min (δ / 2) 1, hρ, lt_min (half_pos hδ) one_pos,
    by linarith [min_le_left γ₀ M], fun θ s s' hθ hs => ?_, fun θ s s' hθ hs => ?_⟩
  all_goals
    have hθI : θ ∈ I := abs_le.1 hθ
    set k := toIcoDiv hπ 0 s
    have hk := toIcoMod_mem_Ico hπ 0 s
    have he : s = toIcoMod hπ 0 s + k * (2 * π) := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
    set s₀ := toIcoMod hπ 0 s
    have e1 := angle_add_int_mul W s₀ θ k
    rw [← he] at e1
    have e2 := angle_add_int_mul W (s' - k * (2 * π)) θ k
    rw [sub_add_cancel] at e2
  · have h1 : M ≤ σ (s₀ + γ₀, θ) - σ (s₀, θ) :=
      hmin (show (s₀, θ) ∈ Icc 0 (2 * π) ×ˢ I from ⟨⟨hk.1, by linarith [hk.2]⟩, hθI⟩)
    have h2 := (strictMono_angle W hι (hθ.trans_lt (by norm_num))).monotone
      (show s₀ + γ₀ ≤ s' - k * (2 * π) by linarith)
    linarith [min_le_right γ₀ M]
  · obtain ⟨h1, h2⟩ := abs_le.1 (hs.trans (min_le_right _ _))
    have hd := hunif (s' - k * (2 * π), θ) ⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, hθI⟩
      (s₀, θ) ⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, hθI⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
          show s' - k * (2 * π) - s₀ = s' - s by linarith]
        exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq] at hd
    rw [e1, e2, add_sub_add_right_eq_sub]
    exact hd.le

namespace IsBandWidth

variable {σ : ℝ × ℝ → ℝ} {γ₀ ρ δ : ℝ} (hW : IsBandWidth σ γ₀ ρ δ)

include hW

/-- Strands with neighbours `γ₀` apart have angles eight widths apart. -/
theorem angleStrands_apart {L : ℤ → ℝ → ℝ} (hsep : ∀ j θ, γ₀ ≤ L (j + 1) θ - L j θ) {i j : ℤ}
    (hij : i < j) (θ : ℝ) : 8 * ρ ≤ angleStrands σ L j θ - angleStrands σ L i θ := by
  have hgap : γ₀ ≤ L j θ - L i θ := by
    have hm : Monotone fun k => L k θ := monotone_int_of_le_succ fun k => by
      linarith [hsep k θ, hW.le, hW.pos]
    linarith [hsep i θ, hm (show i + 1 ≤ j by omega)]
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  have h1 := hW.apart (clampedHeight θ) _ _ (abs_clampedHeight_le θ) hgap
  have h2 : 8 * ρ ≤ L j θ - L i θ := hW.le.trans hgap
  simp only [angleStrands]
  nlinarith [mul_le_mul_of_nonneg_left h1 hw0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw1)]

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}

omit [T2Space X] in
/-- **The band about a curve of band strands** has this width. -/
theorem exists_isCurveBand (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ) {ε b η : ℝ} {L : ℤ → ℝ → ℝ}
    (hL : IsBandStrands q N ε b L) (hgap : IsSlotGap T φ F σ η)
    (hsep : ∀ j θ, γ₀ ≤ L (j + 1) θ - L j θ)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| + 4 * ρ ≤ η) :
    ∃ G, IsCurveBand T (level C ∘ Φ) q (stackedLevel N a₀ δ₀ (angleStrands σ L)) ρ G := by
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have hA := hL.isAngleStrands W hι
  refine exists_isCurveBand_of_tube h hφ (hA.isSlopeLevel W.pos W.le_one) hW.pos
    (g := 4 * ρ) (by linarith) fun x d hd => ⟨?_, fun k l e => ?_⟩
  · by_cases hout : ∀ n : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - n * (2 * π)|
    · obtain ⟨j, hj⟩ := hA.stackedLevel_outside W.pos hout
      obtain ⟨k, hk⟩ := hb j
      rw [hj, angleStrands, heightCutoff_of_ge (by norm_num)
        (show (7 / 8 : ℝ) ≤ |-1| by norm_num), hL.left j (-1) (by norm_num)]
      rw [show torusPoint T x (0 * σ (b + slotLevel q ε j, clampedHeight (-1)) +
          (1 - 0) * (b + slotLevel q ε j) + d) =
          torusPoint T x (b + slotLevel q ε j + d - k * (2 * π)) from
        torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩]
      refine hgap.parallel x _ (lt_of_le_of_lt ?_
        (show |b + slotLevel q ε j - k * (2 * π) - F.s₀| + |d| < η by linarith))
      exact (congrArg (|·|) (by ring : b + slotLevel q ε j + d - k * (2 * π) - F.s₀ =
        b + slotLevel q ε j - k * (2 * π) - F.s₀ + d)).trans_le (abs_add_le _ _)
    · push Not at hout
      obtain ⟨n, hn⟩ := hout
      set w := stackedLevel N a₀ δ₀ (angleStrands σ L) x + d
      rw [show torusPoint T x w = torusPoint T (x - n * (2 * π)) w from
        torusPoint_eq_iff.2 ⟨⟨n, by ring⟩, 0, by simp⟩]
      refine W.band_notMem_feet _ _ ?_
      rw [show x - n * (2 * π) - a₀ = x - a₀ - n * (2 * π) by ring]
      linarith [W.pos]
  · rw [stackedLevel, stackedLevel, windowIndex_add_int_mul] at e
    set i := windowIndex a₀ x
    rw [show -(x + k * (2 * π) - a₀ - ((i + k : ℤ) : ℝ) * (2 * π)) =
      -(x - a₀ - i * (2 * π)) by push_cast; ring, add_right_comm, ← hA.add_mul] at e
    set θ := -(x - a₀ - i * (2 * π)) / δ₀
    rcases lt_trichotomy (N * (i + k)) (N * i + l * q) with hlt | heq | hgt
    · linarith [hW.angleStrands_apart hsep hlt θ, abs_lt.1 hd, hW.pos]
    · obtain ⟨c, hc⟩ := hA.coprime.dvd_of_dvd_mul_left
        (show (q : ℤ) ∣ N * k from ⟨l, by linarith⟩)
      exact ⟨by rw [heq] at e; linarith, c, by rw [hc, mul_comm]⟩
    · linarith [hW.angleStrands_apart hsep hgt θ, abs_lt.1 hd, hW.pos]

end IsBandWidth

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
