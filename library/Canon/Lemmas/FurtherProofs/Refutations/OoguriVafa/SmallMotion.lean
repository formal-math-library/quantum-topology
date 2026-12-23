/-
Short motions of the fibres of the resolved conifold change its complex structure little.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.FibreMotion
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Short motions of the fibres

A motion of the fibres of the resolved conifold by a short vector with compact support changes the
complex structure little.

## Main results

* `FurtherProofs.OoguriVafa.eventually_pairing_le`: the bound, in coordinates.
-/

open ConifoldTransition Filter Function Set SkeinCount SkeinCount.ConifoldProduct Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The vectors tangent to the resolved conifold form a closed set. -/
theorem isClosed_tangent : IsClosed {p : Coord × Coord | p.2 ∈ resolvedConifoldTangent p.1} := by
  have hM : Continuous fun y : Coord => Matrix.of y.2 := continuous_snd
  have hP : Continuous fun y : Coord => lineProjection y.1 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [lineProjection] <;> fun_prop
  have hP' : Continuous fun y : Coord => lineProjectionDeriv y.1 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [lineProjectionDeriv] <;> fun_prop
  have h1 : IsClosed {p : Coord × Coord | p.1 ∈ resolvedConifold} :=
    ((isClosed_eq (continuous_fst.dotProduct continuous_fst) continuous_const).inter
      (isClosed_eq (hP.matrix_mul hM) hM)).preimage continuous_fst
  have h2 : IsClosed {p : Coord × Coord | p.1.1 ⬝ᵥ p.2.1 = 0} :=
    isClosed_eq ((continuous_fst.comp continuous_fst).dotProduct
      (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsClosed {p : Coord × Coord | lineProjectionDeriv p.2.1 * Matrix.of p.1.2 +
      lineProjection p.1.1 * Matrix.of p.2.2 = Matrix.of p.2.2} :=
    isClosed_eq (((hP'.comp continuous_snd).matrix_mul (hM.comp continuous_fst)).add
      ((hP.comp continuous_fst).matrix_mul (hM.comp continuous_snd))) (hM.comp continuous_snd)
  exact h1.inter (h2.inter h3)

/-- The unit tangent vectors at the points over a ball of quaternions form a compact set. -/
theorem isCompact_tangent (R : ℝ) : IsCompact {p : Coord × Coord |
    ‖(readQuaternion p.1).2‖ ≤ R ∧ p.2 ∈ resolvedConifoldTangent p.1 ∧ ‖p.2‖ = 1} := by
  have hc : IsCompact ((joinQuaternion '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 R)) ×ˢ
      Metric.closedBall (0 : Coord) 1) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      contDiff_joinQuaternion.continuous).prod (isCompact_closedBall _ _)
  refine hc.of_isClosed_subset ?_ ?_
  · exact (isClosed_le ((continuous_snd.comp readQuaternion.continuous).comp continuous_fst).norm
      continuous_const).inter (isClosed_tangent.inter
        (isClosed_eq continuous_snd.norm continuous_const))
  · rintro ⟨y, w⟩ ⟨h1, h2, h3⟩
    refine ⟨⟨readQuaternion y, ⟨?_, by simpa using h1⟩, joinQuaternion_readQuaternion h2.1⟩,
      by simpa using h3.le⟩
    obtain ⟨x, rfl⟩ := range_embed.ge h2.1
    rw [readQuaternion_embed]
    exact Metric.sphere_subset_closedBall x.1.2

/-- A map that fixes the resolved conifold fixes its tangent vectors. -/
theorem fderiv_apply_of_tangent {F : Coord → Coord} (hF : ∀ y ∈ resolvedConifold, F y = y)
    {y w : Coord} (hd : DifferentiableAt ℝ F y) (hw : w ∈ resolvedConifoldTangent y) :
    fderiv ℝ F y w = w := by
  obtain ⟨x, rfl⟩ := range_embed.ge hw.1
  obtain ⟨v, rfl⟩ := (range_mfderiv_eq isSmoothEmbedding_embed range_embed x).ge hw
  have h := mfderiv_comp x hd.mdifferentiableAt
    ((contMDiff_embed x).mdifferentiableAt (by simp))
  rw [show F ∘ embed = embed from funext fun z => hF _ (range_embed.le (mem_range_self z)),
    mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

variable {χ : (Fin 2 → ℂ) → ℝ}

/-- The motion of the fibres by a short vector is smooth in the vector too. -/
theorem contDiff_uncurry_motion (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞
    (uncurry fun (τ : Fin 2 → ℂ) (y : Coord) => moveFibre (fun q => q + χ q • τ) y) := by
  have hq : ContDiff ℝ ∞ fun p : (Fin 2 → ℂ) × Coord => readQuaternion p.2 :=
    readQuaternion.contDiff.comp contDiff_snd
  exact contDiff_joinQuaternion.comp (hq.fst.prodMk
    (hq.snd.add ((hχ.comp hq.snd).smul contDiff_fst)))

/-- The error of the motion `F` in the equation of a holomorphic map. -/
def motionError (χ : (Fin 2 → ℂ) → ℝ) (τ : Fin 2 → ℂ) (y w : Coord) : Coord :=
  fderiv ℝ (moveFibre fun q => q + χ q • τ) y (complexLinear y w) -
    complexLinear (moveFibre (fun q => q + χ q • τ) y)
      (fderiv ℝ (moveFibre fun q => q + χ q • τ) y w)

/-- **Short motions are almost holomorphic.** -/
theorem eventually_pairing_le {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hχ : ContDiff ℝ ∞ χ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ τ in 𝓝 (0 : Fin 2 → ℂ),
      ∀ y w : Coord, ‖(readQuaternion y).2‖ ≤ R → w ∈ resolvedConifoldTangent y →
        pairing η (moveFibre (fun q => q + χ q • τ) y) (motionError χ τ y w)
            (complexLinear (moveFibre (fun q => q + χ q • τ) y) (motionError χ τ y w)) ≤
          ε ^ 2 * pairing η (moveFibre (fun q => q + χ q • τ) y)
            (fderiv ℝ (moveFibre fun q => q + χ q • τ) y w)
            (complexLinear (moveFibre (fun q => q + χ q • τ) y)
              (fderiv ℝ (moveFibre fun q => q + χ q • τ) y w)) := by
  have hF := contDiff_uncurry_motion hχ
  have hFc : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord =>
      moveFibre (fun q => q + χ q • p.1) p.2.1 :=
    hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hD : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord =>
      fderiv ℝ (moveFibre fun q => q + χ q • p.1) p.2.1 :=
    (ContDiff.fderiv (m := ∞) (n := 0) (f := fun (p : (Fin 2 → ℂ) × Coord × Coord) =>
      moveFibre fun q => q + χ q • p.1) (g := fun p => p.2.1)
      (hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      (contDiff_fst.comp contDiff_snd) (by simp)).continuous
  have hC : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord =>
      complexLinear (moveFibre (fun q => q + χ q • p.1) p.2.1) :=
    contDiff_complexLinear.continuous.comp hFc
  have hη' : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord =>
      pairing η (moveFibre (fun q => q + χ q • p.1) p.2.1) :=
    (contDiff_pairing hη.1).continuous.comp hFc
  have hw : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord => p.2.2 :=
    continuous_snd.comp continuous_snd
  have hE : Continuous fun p : (Fin 2 → ℂ) × Coord × Coord => motionError χ p.1 p.2.1 p.2.2 :=
    (hD.clm_apply ((contDiff_complexLinear.continuous.comp
      (continuous_fst.comp continuous_snd)).clm_apply hw)).sub (hC.clm_apply (hD.clm_apply hw))
  let P : (Fin 2 → ℂ) → Coord × Coord → Prop := fun τ p =>
    pairing η (moveFibre (fun q => q + χ q • τ) p.1) (motionError χ τ p.1 p.2)
        (complexLinear (moveFibre (fun q => q + χ q • τ) p.1) (motionError χ τ p.1 p.2)) <
      ε ^ 2 * pairing η (moveFibre (fun q => q + χ q • τ) p.1)
        (fderiv ℝ (moveFibre fun q => q + χ q • τ) p.1 p.2)
        (complexLinear (moveFibre (fun q => q + χ q • τ) p.1)
          (fderiv ℝ (moveFibre fun q => q + χ q • τ) p.1 p.2))
  have hP : IsOpen {p : (Fin 2 → ℂ) × Coord × Coord | P p.1 p.2} :=
    isOpen_lt ((hη'.clm_apply hE).clm_apply (hC.clm_apply hE))
      (continuous_const.mul ((hη'.clm_apply (hD.clm_apply hw)).clm_apply
        (hC.clm_apply (hD.clm_apply hw))))
  have h0 := (isCompact_tangent R).eventually_forall_of_forall_eventually
    (x₀ := (0 : Fin 2 → ℂ)) (P := P) fun p hp => by
    refine hP.mem_nhds ?_
    obtain ⟨-, hp1, hp2⟩ := hp
    have hfix : ∀ y ∈ resolvedConifold,
        moveFibre (fun q => q + χ q • (0 : Fin 2 → ℂ)) y = y := fun y hy => by
      simpa [moveFibre] using joinQuaternion_readQuaternion hy
    have hd : ∀ w ∈ resolvedConifoldTangent p.1,
        fderiv ℝ (moveFibre fun q => q + χ q • (0 : Fin 2 → ℂ)) p.1 w = w := fun w hw =>
      fderiv_apply_of_tangent hfix ((contDiff_moveFibre
        (contDiff_id.add (hχ.smul contDiff_const))).differentiable (by simp) _) hw
    have herr : motionError χ 0 p.1 p.2 = 0 := by
      rw [motionError, hd _ hp1, hfix _ hp1.1,
        hd (complexLinear p.1 p.2) (complexStructure_mem_tangent hp1), sub_self]
    show P 0 p
    simp only [P]
    rw [herr, map_zero, zero_apply, hd _ hp1, hfix _ hp1.1]
    refine mul_pos (by positivity) (pairing_pos hη hp1 fun h => ?_)
    rw [h, norm_zero] at hp2
    exact zero_ne_one hp2
  filter_upwards [h0] with τ hτ y w hy hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [motionError]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h00 : (0 : Coord) ∈ resolvedConifoldTangent y := by
    simpa using add_smul_mem_tangent hw hw (-1)
  have h1 := (hτ (y, ‖w‖⁻¹ • w) ⟨hy, by simpa using add_smul_mem_tangent h00 hw ‖w‖⁻¹,
    by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩).le
  have h2 : motionError χ τ y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • motionError χ τ y w := by
    simp only [motionError, map_smul, smul_sub]
  simp only [h2, map_smul, smul_apply, smul_eq_mul] at h1
  have h3 : 0 < ‖w‖⁻¹ * ‖w‖⁻¹ := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  linarith

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
