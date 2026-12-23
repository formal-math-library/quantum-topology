/-
The framing of a chart, stretched at the saddle of a bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendNeck
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StretchPath

/-!
# The framing at the saddle of a bend

A Heegaard surface is bent in a chart in which the framing is constant. The framing can be stretched
in such a way that it becomes constant in the coordinates at the saddle of the bend.

## Main definitions

* `bendFrame ψ F`: the stretched framing.

## Main results

* `bendFrame_apply`: this framing in the coordinates at the saddle.
* `isSideHomotopic_bendFrame`: the path of framings.
-/

open Set Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The coordinates at the saddle of a bend are smooth. -/
theorem bendMorse_mem_contDiffGroupoid : bendMorse ∈ contDiffGroupoid ∞ (𝓡 3) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using contDiffOn_bendMorse
  · simpa [contDiffPregroupoid] using contDiffOn_bendMorse_symm

/-- The factor by which the third vector of a framing is stretched at the saddle of a bend. -/
def saddleFactor (y : Space) : ℝ :=
  4 * √((max (y 0) (-(1 / 2)) + 2) / 2) / (3 * (max (y 0) (-(1 / 2)) + 1))

theorem saddleFactor_pos (y : Space) : 0 < saddleFactor y := by
  have h1 : -(1 / 2) ≤ max (y 0) (-(1 / 2)) := le_max_right _ _
  have h2 : 0 < √((max (y 0) (-(1 / 2)) + 2) / 2) := Real.sqrt_pos.2 (by linarith)
  exact div_pos (by linarith) (by linarith)

theorem continuous_saddleFactor : Continuous saddleFactor := by
  have h0 : Continuous fun y : Space => y 0 := by fun_prop
  have h1 : ∀ y : Space, 3 * (max (y 0) (-(1 / 2)) + 1) ≠ 0 := fun y => by
    have : -(1 / 2) ≤ max (y 0) (-(1 / 2)) := le_max_right _ _
    linarith
  unfold saddleFactor
  fun_prop (disch := exact h1 _)

/-- The differential of the inverse of the coordinates at the saddle. -/
theorem fderiv_bendMorse_symm {q : Space} (hq : q ∈ bendMorse.target)
    (h0 : -(1 / 2) ≤ bendMorse.symm q 0) (w : Space) : fderiv ℝ bendMorse.symm q w =
      !₂[saddleFactor (bendMorse.symm q) * w 0, (√(3 / 2))⁻¹ * w 1, (√(3 / 2))⁻¹ * w 2] := by
  have hy := bendMorse.map_target hq
  have hq' := bendMorse.right_inv hq
  set y := bendMorse.symm q
  have h1 : HasFDerivAt bendMorse (fderiv ℝ bendMorse y) y :=
    ((contDiffOn_bendMorse.contDiffAt (bendMorse.open_source.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt bendMorse.symm (fderiv ℝ bendMorse.symm q) (bendMorse y) := by
    rw [hq']
    exact ((contDiffOn_bendMorse_symm.contDiffAt
      (bendMorse.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h3 : (fderiv ℝ bendMorse.symm q).comp (fderiv ℝ bendMorse y) = ContinuousLinearMap.id ℝ _ :=
    ((h2.comp y h1).congr_of_eventuallyEq ((bendMorse.open_source.eventually_mem hy).mono
      fun z hz => (bendMorse.left_inv hz).symm)).unique (hasFDerivAt_id y)
  have h4 : fderiv ℝ bendMorse y
      !₂[saddleFactor y * w 0, (√(3 / 2))⁻¹ * w 1, (√(3 / 2))⁻¹ * w 2] = w := by
    have h32 : √(3 / 2) ≠ (0 : ℝ) := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h5 : √((y 0 + 2) / 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have h6 : y 0 + 1 ≠ 0 := by linarith
    rw [fderiv_bendMorse (by linarith), saddleFactor, max_eq_left h0]
    generalize √((y 0 + 2) / 2) = s at h5 ⊢
    generalize √(3 / 2 : ℝ) = t at h32 ⊢
    ext i
    fin_cases i
    · simp
      field_simp
    · simp [h32]
    · simp [h32]
  conv_lhs => rw [← h4]
  exact congrArg (fun L : Space →L[ℝ] Space => L _) h3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {ψ : OpenPartialHomeomorph M Space}
  {u : Space → ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A positive function put into the function `1` is positive. -/
theorem bendMix_pos (hu : ∀ y, 0 < u y) (p : M) : 0 < bendMix ψ u (fun _ => 1) p := by
  rw [bendMix, chartMix]
  split_ifs with h1
  · have h2 : 0 ≤ bendBump (ψ p) := bendBump.nonneg
    have h3 : bendBump (ψ p) ≤ 1 := bendBump.le_one
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]
      norm_num
    · linarith [mul_pos h4 (hu (ψ p))]
  · exact one_pos

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem bendMix_symm {h : M → ℝ} (hball : closedBall 0 128 ⊆ ψ.target) {y : Space}
    (hy : ‖y‖ ≤ 50) : bendMix ψ u h (ψ.symm y) = u y := by
  rw [bendMix, chartMix_symm (hball (mem_closedBall_zero_iff.2 (by linarith))), bendBump_eq_one hy]
  ring

/-- The framing `F`, stretched in such a way that it is constant in the coordinates at the saddle of
a bend. -/
def bendFrame (ψ : OpenPartialHomeomorph M Space)
    (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  frameMul F fun p => axisStretch (bendMix ψ (fun _ => (√(3 / 2))⁻¹) (fun _ => 1) p)
    (bendMix ψ saddleFactor (fun _ => 1) p)

/-- The stretched framing in the coordinates at the saddle. -/
theorem bendFrame_apply [IsManifold (𝓡 3) ∞ M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hF : ∀ y ∈ closedBall (0 : Space) 60, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    {q : Space} (hq : q ∈ neckBox) (v : VecThree) :
    bendFrame ψ F ((ψ.trans bendMorse).symm q) v =
      mfderiv (𝓡 3) (𝓡 3) (ψ.trans bendMorse).symm q (!₂[v 2, v 0, v 1] : VecThree) := by
  obtain ⟨h1, h2, h3⟩ := bendMorse_symm_spec hq
  have h32 : (0 : ℝ) < (√(3 / 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hy : bendMorse.symm q ∈ closedBall (0 : Space) 60 :=
    mem_closedBall_zero_iff.2 (by linarith)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) bendMorse.symm q :=
    ((contDiffOn_bendMorse_symm.contDiffAt
      (bendMorse.open_target.mem_nhds h1)).differentiableAt (by simp)).mdifferentiableAt
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (bendMorse.symm q) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds
        (hball (closedBall_subset_closedBall (by norm_num) hy)))).mdifferentiableAt (by simp)
  have ha : bendMix ψ (fun _ => (√(3 / 2))⁻¹) (fun _ => 1) (ψ.symm (bendMorse.symm q)) =
      (√(3 / 2))⁻¹ := bendMix_symm hball (by linarith)
  have hb : bendMix ψ saddleFactor (fun _ => 1) (ψ.symm (bendMorse.symm q)) =
      saddleFactor (bendMorse.symm q) := bendMix_symm hball (by linarith)
  have hv : (!₂[axisStretch (√(3 / 2))⁻¹ (saddleFactor (bendMorse.symm q)) v 2,
      axisStretch (√(3 / 2))⁻¹ (saddleFactor (bendMorse.symm q)) v 0,
      axisStretch (√(3 / 2))⁻¹ (saddleFactor (bendMorse.symm q)) v 1] : VecThree) =
      fderiv ℝ bendMorse.symm q !₂[v 2, v 0, v 1] := by
    rw [fderiv_bendMorse_symm h1 h2.le, axisStretch_apply]
    rfl
  refine (frameMul_apply F _ ?_ v).trans ?_
  · rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, ha, hb]
    refine bijective_of_det_pos ?_
    rw [det_axisStretch]
    exact mul_pos (mul_pos h32 h32) (saddleFactor_pos _)
  · rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, ha, hb, hF _ hy, hv]
    refine Eq.trans ?_ (mfderiv_comp_apply q hψd hd _).symm
    rw [mfderiv_eq_fderiv]
    rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ}
  {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- The path to the stretched framing. -/
theorem isSideHomotopic_bendFrame [T2Space M] (hF : IsFraming o F)
    (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F) (hball : closedBall 0 128 ⊆ ψ.target)
    (hχ : ∀ v ∈ startBall σ, χ v ∉ ψ.symm '' closedBall 0 60) :
    IsSideHomotopic o h σ γ χ F (bendFrame ψ F) := by
  have h32 : (0 : ℝ) < (√(3 / 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hc : ∀ {u : Space → ℝ}, Continuous u → Continuous (bendMix ψ u fun _ => 1) := fun hu =>
    continuous_chartMix (isCompact_closedBall (0 : Space) 60)
      ((closedBall_subset_closedBall (by norm_num)).trans hball) bendBump.continuous
      (fun _ => bendBump_eq_zero) hu continuous_const
  exact isSideHomotopic_axisStretch hF hδ hp (hc continuous_const) (hc continuous_saddleFactor)
    (bendMix_pos fun _ => h32) (bendMix_pos saddleFactor_pos) fun v hv =>
      ⟨bendMix_of_notMem (hχ v hv), bendMix_of_notMem (hχ v hv)⟩

end FurtherProofs.KuperbergFramed

end
