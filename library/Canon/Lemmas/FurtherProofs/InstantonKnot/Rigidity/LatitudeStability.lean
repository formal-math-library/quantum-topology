/-
Stability of the standard connection for the metrics which are flat near a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Frozen
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Stretched
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermVariation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Stability near a circle of latitude

The projective plane with a metric which is flat near a circle of latitude, and the term of the
circles parallel to it: a connection which almost solves the perturbed equation is close to the
standard solution, after a gauge transformation.  The bounds depend neither on the circle nor on the
size of the flat tube, as long as this is small.

## Main results

* `FurtherProofs.InstantonKnot.exists_gaugeTransform_near_latitude`: the stability.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold MeasureTheory Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {t R : ℝ} {G G' : latitudeFrame.Stretch}

/-- The metric which is flat near a circle of latitude is determined. -/
theorem IsFrozen.toFun_eq (hG : IsFrozen t R G) (hG' : IsFrozen t R G') (x : ProjectivePlane) :
    G.toFun x = G'.toFun x := by
  by_cases hx : x ∈ latitudeTube t (4 * R)
  · obtain ⟨k, hk⟩ : ∃ k : latitudeFrame.Index, G.turned k x = G'.turned k x :=
      ⟨_, (hG.turned_eq hx).trans (hG'.turned_eq hx).symm⟩
    have h (G : latitudeFrame.Stretch) : G.toFun x = (latitudeFrame.turn k x)ᵀ *
        (G.turned k x * latitudeFrame.turn k x) := by
      rw [G.turned_mul_turn, ← Matrix.mul_assoc, transpose_mul_of_mem (latitudeFrame.turn_mem k x),
        Matrix.one_mul]
    rw [h G, h G', hk]
  · rw [hG.eq_one hx, hG'.eq_one hx]

/-- The scale of the coordinates about a circle of latitude is bounded by the rotation of the
standard connection along it. -/
theorem latitudeScale_le (ht : t ∈ Ioo 0 1) :
    0 < latitudeScale t ∧ latitudeScale t ≤ 1 ∧ latitudeScale t ≤ 2 * Real.sin (Real.pi * t) := by
  have key (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1 / 2) : 2 * t * (1 - t) ≤ Real.sin (Real.pi * t) := by
    have h2 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
    have h3 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    nlinarith
  have h1 : 2 * t * (1 - t) ≤ Real.sin (Real.pi * t) := by
    rcases le_total t (1 / 2) with h | h
    · exact key t ht.1 h
    · have h2 := key (1 - t) (by linarith [ht.2]) (by linarith)
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at h2
      linarith
  rw [latitudeScale]
  exact ⟨mul_pos (by linarith [ht.1]) (by linarith [ht.2]), by nlinarith [sq_nonneg (2 * t - 1)],
    by linarith⟩

variable [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

/-- **A connection which almost solves the perturbed equation is close to the standard one**, up to
a gauge transformation, with bounds which do not depend on the circle of latitude. -/
theorem exists_gaugeTransform_near_latitude :
    ∃ R₀ > 0, ∃ η > 0, ∃ C : ℝ, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ G : latitudeFrame.Stretch, IsFrozen t R G →
    ∀ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) → U.map = latitudeMap t →
      ∀ r ∈ Ioc 0 (Real.sin (Real.pi * t) / 2),
      let F := latitudeBundle.stretch G
      let B := latitudeConnection G t R
      ∀ A, F.IsConnection A → ∀ ε ≤ η, ∫ x, ∑ i, ‖F.selfDualCurvature A i x +
          U.circleTerm F R r A x i.succ‖ ^ 2 ∂(latitudeFrame.stretch G).volume ≤ ε →
        ∃ u ∈ F.gaugeGroup,
          ∫ x, ∑ i, ∑ j, ‖F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x‖ ^ 2
            ∂(latitudeFrame.stretch G).volume ≤ C * ε ∧
          ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 2 ∂(latitudeFrame.stretch G).volume ≤ C * ε ∧
          ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂(latitudeFrame.stretch G).volume ≤
            C * ε ^ 2 := by
  have : ConnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } := Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex])) 0)
  have : PreconnectedSpace ProjectivePlane :=
    (ProjectivePlane.surjective_mk.connectedSpace ProjectivePlane.continuous_mk).toPreconnectedSpace
  obtain ⟨η, hη, C, h⟩ := QuaternionBundle.exists_gaugeTransform_near_of_stretch
    (F := latitudeBundle) isFubiniStudy_latitudeCover exists_isCosineSq_latitudeCover
    (ProjectiveCover.isKaehler_line _ _)
  obtain ⟨N, hN⟩ := FlatTube.exists_integral_circleTerm_le (I := 𝓡 4) (M := ProjectivePlane)
    Real.pi_pos
  obtain ⟨D, hD⟩ := exists_tubePotential_le
  obtain ⟨R₁, hR₁, h₁⟩ := exists_isFrozen hη
  obtain ⟨R₂, hR₂, h₂⟩ := exists_le_norm_holonomy
  obtain ⟨R₃, hR₃, h₃⟩ := exists_selfDualCurvature_add_eq_zero
  set V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hπ := Real.pi_pos
  refine ⟨min (min R₁ (min R₂ R₃)) (min (1 / 32) (min (η / (2 * (D ^ 2 * (Real.pi * V)) + 1))
    (η / (16 * |N| + 1)))), by positivity, η, hη, C, ?_⟩
  intro R hR t ht G hG U hU hU' r hr F B A hA ε hε hAε
  obtain ⟨hR0, hR⟩ := hR
  simp only [lt_min_iff] at hR
  obtain ⟨⟨hRR₁, hRR₂, hRR₃⟩, hR32, hR4, hR5⟩ := hR
  rw [lt_div_iff₀ (by positivity)] at hR4 hR5
  obtain ⟨G', hG', hG'1⟩ := h₁ R ⟨hR0, hRR₁⟩ t ht
  obtain ⟨hl0, hl1, hl2⟩ := latitudeScale_le ht
  have hB : F.IsConnection B := isConnection_latitudeConnection ht ⟨hR0, hR32⟩
  have hc : 0 < √(latitudeScale t) := Real.sqrt_pos.2 hl0
  have hσ : -1 < R / 2 := by linarith
  have hρ : R < 2 * R := by linarith
  have hs {A} (hA : F.IsConnection A) := U.isSmooth_circleTerm hπ hR0 hσ hρ hr.1 hA
  have hi {A} (hA : F.IsConnection A) :
      ∫ x, ‖U.circleTerm F R r A x‖ ^ 2 ∂(latitudeFrame.stretch G).volume ≤ η / 2 := by
    have h4 : √(latitudeScale t) ^ 4 ≤ 1 := pow_le_one₀ hc.le (Real.sqrt_le_one.2 hl1)
    have h5 : R ^ 3 ≤ R := pow_le_of_le_one hR0.le (by linarith) three_ne_zero
    refine (U.integral_norm_circleTerm_sq_le hπ hc hR0 hσ hρ hr.1 hA
      fun y => (hD R hR0 y).2).trans ?_
    calc _ ≤ D ^ 2 * (1 * (Real.pi * (R * V))) := by gcongr
      _ ≤ η / 2 := by linarith
  refine h G (fun x i j => ?_) (fun x => hG.det_eq_one ht hR32 x) hA hB (hs hA) (hs hB) ?_
    (fun f hf => ?_) (fun i x => h₃ R ⟨hR0, hRR₃⟩ t ht G hG U hU hU' r hr i x) ε hε hAε
  · rw [hG.toFun_eq hG']
    exact hG'1 x i j
  · have hI {A} (hA : F.IsConnection A) :
        Integrable (fun x => ‖U.circleTerm F R r A x‖ ^ 2) (latitudeFrame.stretch G).volume :=
      (hs hA).contMDiff_norm_sq.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (hI hA) (hI hB)]
    linarith [hi hA, hi hB]
  · refine (hN U F hc hR0 hσ hρ hr.1 hr.2 A B hA hB
      (h₂ R ⟨hR0, hRR₂⟩ t ht G hG U hU hU') f hf).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h4 : √(R ^ 3) ≤ R := Real.sqrt_le_iff.2
      ⟨hR0.le, pow_le_pow_of_le_one hR0.le (by linarith) (by norm_num)⟩
    have h5 : 0 < Real.sin (Real.pi * t) / 2 := hr.1.trans_le hr.2
    have h6 : √(latitudeScale t) ^ 2 / (Real.sin (Real.pi * t) / 2) ≤ 4 := by
      rw [Real.sq_sqrt hl0.le, div_le_iff₀ h5]
      linarith
    calc _ ≤ |N| * 4 ^ 2 * R := by
          gcongr
          exact le_abs_self N
      _ ≤ η := by linarith

end FurtherProofs.InstantonKnot
