/-
The triangles in the tunnels of the product of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.RegionFactor
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductClasses

/-!
# The triangles in the tunnels

Over the core of a tunnel the wave of the first family, the translate and the core bound the
triangle of three waves between the tops of their pairs.  Inside it each family is only that
wave, so it is a factor of the products of triangles at the three kinds of corners.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_tunnelFactors`: the factors.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave topPoint waveArg)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **The triangles in the tunnels** are factors with their vertices at the tops, below the height
`1 / 4` and between the waves. -/
theorem exists_tunnelFactors : ∃ Ψ : Fin (t + 1) → ℂ → S, ∀ j, j ≠ F.μ →
    IsTriangleFactor (circleSet (shiftedFamily F φ γ)) (circleSet (fractionalFamily F δ))
        (circleSet F.core) (Ψ j) ∧
      HasFactorTurns (shiftedFamily F φ γ j) (fractionalFamily F δ j) (F.core j) (Ψ j) ∧
      Ψ j '' closedBall 0 1 ⊆ F.band j '' {r | |r.2| ≤ 1 / 4 ∧
        r.2 ∈ uIcc (wave (shiftWave φ) r.1) (wave (1 / 4, 0) r.1) ∧
        r.2 ∈ uIcc (wave (1 / 4, 0) r.1) (wave 0 r.1)} ∧
      Ψ j (-Complex.I) = topPoint (tunnelBand F) (firstWave φ) secondWave j ∧
      Ψ j (-1) = topPoint (tunnelBand F) secondWave 0 j ∧
      Ψ j Complex.I = topPoint (tunnelBand F) (firstWave φ) 0 j := by
  classical
  have : PreconnectedSpace S := F.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨hφ0, hφ1⟩ := D.phase.mem
  have hc0 : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hs0 : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hs1 := Real.sin_le_one φ
  have hc1 := Real.cos_le_one φ
  have hcs : Real.cos φ + Real.sin φ ≤ 3 / 2 := by
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ - Real.sin φ)]
  have hva : |(shiftWave φ).1| + |(shiftWave φ).2| ≤ 1 / 4 := by
    simp only [shiftWave, abs_div, abs_of_pos hc0, abs_of_pos hs0,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hvb : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have hab : |(((1 / 4 : ℝ), (0 : ℝ)) - shiftWave φ).1| +
      |(((1 / 4 : ℝ), (0 : ℝ)) - shiftWave φ).2| < 1 / 2 := by
    simp only [shiftWave, Prod.fst_sub, Prod.snd_sub, zero_sub, abs_neg]
    rw [abs_of_pos (show 0 < Real.sin φ / 8 by linarith),
      abs_of_pos (show 0 < 1 / 4 - Real.cos φ / 8 by linarith)]
    linarith
  have hac : |((0 : ℝ × ℝ) - shiftWave φ).1| + |((0 : ℝ × ℝ) - shiftWave φ).2| < 1 / 3 := by
    simp only [shiftWave, zero_sub, Prod.fst_neg, Prod.snd_neg, abs_neg, abs_div,
      abs_of_pos hc0, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hind : (((1 / 4 : ℝ), (0 : ℝ)) - shiftWave φ).1 * ((0 : ℝ × ℝ) - shiftWave φ).2 -
      (((1 / 4 : ℝ), (0 : ℝ)) - shiftWave φ).2 * ((0 : ℝ × ℝ) - shiftWave φ).1 ≠ 0 := by
    simp only [shiftWave, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    intro h
    linarith
  have hma : MissesTunnels F γ := D.first.missesTunnels
  have hmb : MissesTunnels F δ := D.second.missesTunnels
  have hmc : MissesTunnels F (F.core F.μ) :=
    missesTunnels_graphCircle (F := F) (h := fun _ => (0 : ℝ)) fun _ => by norm_num
  choose Kf Φ Ψ χ σa σb σc La Lb Lc hedge hχ hsrc hturns hsub hx hy hv honlyV
    using fun k : {k // k ≠ F.μ} =>
      exists_waveEdgeRegion (F.isBand k) (F.isPositiveAt_band k) hva hvb
        ((Complex.norm_le_abs_re_add_abs_im _).trans_lt
          (by simpa [abs_sub_comm (shiftWave φ).2] using hab)) hac hind
  refine ⟨fun j => if h : j ≠ F.μ then Ψ ⟨j, h⟩ else fun _ => F.band j 0, fun j hj => ?_⟩
  simp only [dif_pos hj]
  have hK := (hedge ⟨j, hj⟩).image_eq
  -- a family in the region is its wave there
  have honly : ∀ {v : ℝ × ℝ} {ξ : Circle → S}, |v.1| + |v.2| ≤ 1 / 4 → MissesTunnels F ξ →
      circleSet (waveFamily F v ξ) ∩ Kf ⟨j, hj⟩ ⊆
        range (graphCircle (F.band j) (wave v)) := by
    rintro v ξ hv' hξ _ ⟨hp, hpK⟩
    obtain ⟨r, hr, rfl⟩ := hsub _ hpK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨rfl, -⟩ := eq_wave_of_mem_waveFamily (hv'.trans (by norm_num)) hξ hj
      (hr.1.trans (by norm_num)) hi
    rwa [waveFamily_of_ne _ _ hj] at hi
  have hβ : fractionalFamily F δ j = graphCircle (F.band j) (wave (1 / 4, 0)) := by
    rw [← waveFamily_translate, waveFamily_of_ne _ _ hj]
  have hγ : F.core j = graphCircle (F.band j) (wave 0) := by
    conv_lhs => rw [← waveFamily_core, waveFamily_of_ne _ _ hj]
  have hα : shiftedFamily F φ γ j = graphCircle (F.band j) (wave (shiftWave φ)) := by
    rw [← waveFamily_shifted, waveFamily_of_ne _ _ hj]
  set W := graphCircle (F.band j) (wave (shiftWave φ))
  have hWA : range W ⊆ circleSet (shiftedFamily F φ γ) := fun p hp =>
    mem_iUnion.2 ⟨j, by rwa [hα]⟩
  have hAK : circleSet (shiftedFamily F φ γ) ∩ Kf ⟨j, hj⟩ ⊆ range W := fun p hp =>
    honly hva hma ⟨by rw [waveFamily_shifted]; exact hp.1, hp.2⟩
  have hR := HS.IsTranslateRegion.of_edgeTurns (A := circleSet (shiftedFamily F φ γ))
    { hedge ⟨j, hj⟩ with
      side_right := fun p hp hpA => (hedge ⟨j, hj⟩).side_right p hp (hAK ⟨hpA, hp⟩) }
    (hχ ⟨j, hj⟩) (hsrc ⟨j, hj⟩)
    ((F.isBand j).isSmoothEmbedding_graph (Isotopy.contDiff_wave _) (Isotopy.periodic_wave _)
      fun s => (Isotopy.abs_wave_le _ s).trans_lt (by linarith)).isEmbedding.continuous
    hAK hWA (hturns ⟨j, hj⟩)
  have hfin : (range (fractionalFamily F δ j) ∩ range (F.core j)).Finite :=
    (finite_curves_inter (D.isCurveFamily 2) F.isCurveFamily_core
      D.isWavePair_second_core.crosses).subset fun p hp =>
      ⟨mem_iUnion.2 ⟨j, hp.1⟩, mem_iUnion.2 ⟨j, hp.2⟩⟩
  have h2 : firstWave φ = (2 : ℝ) • shiftWave φ := by
    ext <;> simp [firstWave, shiftWave] <;> ring
  have h2' : secondWave = (2 : ℝ) • ((1 / 4 : ℝ), (0 : ℝ)) := by
    ext <;> simp [secondWave]
    norm_num
  have h0 : ∀ v, topPoint (tunnelBand F) ((2 : ℝ) • v) 0 j = topPoint F.band v 0 j := fun v => by
    simpa using IsMovePair.topPoint_tunnelBand (F := F) v 0 j
  have htop : ∀ v v', topPoint F.band v v' j =
      F.band j (waveArg v v', wave v (waveArg v v')) :=
    fun v v' => by simp [topPoint, Isotopy.topAngle, F.isPositiveAt_band j]
  refine ⟨hR.isTriangleFactor (fun p hp => ⟨hAK hp, hp.2⟩) ?_ ?_ ?_, ?_, hK ▸ hsub _, ?_, ?_,
    ?_⟩
  · intro p hp
    exact honly hvb hmb ⟨by rw [waveFamily_translate]; exact hp.1, hp.2⟩
  · intro p hp
    exact honly (by norm_num) hmc ⟨by rw [waveFamily_core]; exact hp.1, hp.2⟩
  · rwa [hβ, hγ] at hfin
  · rw [hα, hβ, hγ]
    exact hR.hasFactorTurns
  · rw [hx ⟨j, hj⟩, h2, h2', IsMovePair.topPoint_tunnelBand, htop]
  · rw [hy ⟨j, hj⟩, h2', h0, htop]
  · rw [hv ⟨j, hj⟩, h2, h0, htop]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
