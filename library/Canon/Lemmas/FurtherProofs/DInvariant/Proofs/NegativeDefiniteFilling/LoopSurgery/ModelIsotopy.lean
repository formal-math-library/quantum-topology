import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.BeltModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.PositivePath
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Deformations on the model tube

A continuous field `M` of positive complex structures on `ℝ³ × S¹` is deformed, on the part off
the loop and fixed where `2 ≤ |a|`, to one which for `|a| < 1` is the field of squeezed structures,
which the exchange carries to the structure about the sphere: the first half of the time runs a
path to a constant structure, cut off at `|a| = 2`, and the second half squeezes.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_collapsedIsotopy`: the deformation.
-/

open Set Filter

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis.LoopSurgery

variable {Z : Type*} [TopologicalSpace Z] {s : Set Z} {ρ : Z → ℝ} {u : Z → Vec3}

/-- Squeezes depend continuously on a non-zero ratio and the direction. -/
theorem continuousOn_squeeze (hρ : ContinuousOn ρ s) (hρ0 : ∀ z ∈ s, ρ z ≠ 0)
    (hu : ContinuousOn u s) : ContinuousOn (fun z => squeeze (ρ z) (u z)) s := by
  refine continuousOn_clm_apply.2 fun v => ?_
  simp only [squeeze_apply]
  exact ((hρ.smul continuousOn_const).add (((continuousOn_const.sub hρ).mul
    (hu.inner continuousOn_const)).smul hu)).prodMk ((hρ.inv₀ hρ0).mul continuousOn_const)

/-- Squeezed structures depend continuously on a positive ratio and a unit direction. -/
theorem continuousOn_collapsedStructure {e₀ : Vec3} (he : ‖e₀‖ = 1) (hρ : ContinuousOn ρ s)
    (hρ0 : ∀ z ∈ s, 0 < ρ z) (hu : ContinuousOn u s) (hu1 : ∀ z ∈ s, ‖u z‖ = 1) :
    ContinuousOn (fun z => collapsedStructure e₀ (ρ z) (u z)) s := by
  have hi : ContinuousOn (fun z => ⟪u z, e₀⟫) s := hu.inner continuousOn_const
  have hm : ContinuousOn (fun z => ρ z ^ 2) s := hρ.pow 2
  have hden : ContinuousOn (fun z => tiltDen e₀ (ρ z ^ 2) (u z)) s :=
    (hm.mul (continuousOn_const.add hi)).add (continuousOn_const.sub hi)
  have hd0 : ∀ z ∈ s, tiltDen e₀ (ρ z ^ 2) (u z) ≠ 0 := fun z hz =>
    (tiltDen_pos he (hu1 z hz) (sq_nonneg _) (Or.inl (pow_ne_zero 2 (hρ0 z hz).ne'))).ne'
  have htilt : ContinuousOn (fun z => tilt e₀ (ρ z) (u z)) s :=
    ((((hm.mul (continuousOn_const.add hi)).sub (continuousOn_const.sub hi)).div hden hd0).smul
      hu).add (hρ.smul (((continuousOn_const (c := (2 : ℝ))).div hden hd0).smul
        (continuousOn_const.sub (hi.smul hu))))
  exact (continuousOn_squeeze hρ (fun z hz => (hρ0 z hz).ne') hu).clm_comp
    ((continuous_standardStructure.comp_continuousOn htilt).clm_comp
      (continuousOn_squeeze (hρ.inv₀ fun z hz => (hρ0 z hz).ne')
        (fun z hz => inv_ne_zero (hρ0 z hz).ne') hu))

/-- **A positive field of complex structures about a loop is deformed, off the loop and staying
put away from it, to the squeezed structures near it.** -/
theorem exists_collapsedIsotopy {M : LoopModel → (TubeVector →L[ℝ] TubeVector)}
    (hM : Continuous M) (hMsq : ∀ p v, M p (M p v) = -v) (hpos : ∀ p, IsPositiveTubeMap (M p)) :
    ∃ e₀ : Vec3, ‖e₀‖ = 1 ∧ ∃ H : ℝ → LoopModel → TubeVector →L[ℝ] TubeVector,
      ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ {p : LoopModel | p.1 ≠ 0}) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p : LoopModel, p.1 ≠ 0 → ∀ v, H t p (H t p v) = -v) ∧
      (∀ p : LoopModel, p.1 ≠ 0 → H 0 p = M p) ∧
      (∀ t (p : LoopModel), 2 ≤ ‖p.1‖ → H t p = M p) ∧
      ∀ p : LoopModel, p.1 ≠ 0 → ‖p.1‖ < 1 →
        H 1 p = collapsedStructure e₀ ‖p.1‖ (‖p.1‖⁻¹ • p.1) := by
  obtain ⟨e₀, G, he, hG, hsq, h0, h1⟩ := exists_path_to_standardStructure hM hMsq hpos
  -- the time left for squeezing, the time of the deformation and the ratio
  let g : ℝ × LoopModel → ℝ := fun q => min (2 * q.1 - 1) (1 - ‖q.2.1‖)
  let σ : ℝ × LoopModel → ℝ := fun q => max 0 (min 1 (2 * q.1)) * max 0 (min 1 (2 - ‖q.2.1‖))
  let ρ : ℝ × LoopModel → ℝ := fun q => 1 - (2 * q.1 - 1) * (1 - ‖q.2.1‖)
  let u : ℝ × LoopModel → Vec3 := fun q => ‖q.2.1‖⁻¹ • q.2.1
  let H : ℝ → LoopModel → TubeVector →L[ℝ] TubeVector := fun t p =>
    if g (t, p) ≤ 0 then G (σ (t, p)) p else collapsedStructure e₀ (ρ (t, p)) (u (t, p))
  have hρ0 : ∀ q : ℝ × LoopModel, q.1 ≤ 1 → q.2.1 ≠ 0 → 0 ≤ g q → 0 < ρ q := fun q ht hq hg => by
    have ha : 0 < ‖q.2.1‖ := norm_pos_iff.2 hq
    obtain ⟨hg1, hg2⟩ := le_min_iff.1 hg
    simp only [ρ]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 * q.1) hg2]
  have hgc : Continuous g := by fun_prop
  refine ⟨e₀, he, H, ?_, fun t ht p hp v => ?_, fun p hp => ?_, fun t p hp => ?_,
    fun p hp hp1 => ?_⟩
  · show ContinuousOn (fun q => if g q ≤ 0 then G (σ q) q.2
      else collapsedStructure e₀ (ρ q) (u q)) _
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hg : g q = 0 := frontier_le_subset_eq hgc continuous_const hq.2
      have ha : ‖q.2.1‖ ≤ 1 := by have := min_le_right (2 * q.1 - 1) (1 - ‖q.2.1‖); grind
      have ht : 1 ≤ 2 * q.1 := by have := min_le_left (2 * q.1 - 1) (1 - ‖q.2.1‖); grind
      have hσ : σ q = 1 := by
        simp [σ, min_eq_left ht, min_eq_left (by linarith : (1 : ℝ) ≤ 2 - ‖q.2.1‖)]
      have hρ : ρ q = 1 := by
        rcases min_choice (2 * q.1 - 1) (1 - ‖q.2.1‖) with h | h <;>
          rw [show min _ _ = g q from rfl, hg] at h <;> simp [ρ, ← h]
      rw [hσ, h1, hρ, collapsedStructure_one]
    · exact (hG.comp ((show Continuous σ by fun_prop).prodMk continuous_snd)).continuousOn
    · have hcl : closure {q | ¬g q ≤ 0} ⊆ {q | 0 ≤ g q} :=
        closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const hgc)
      refine continuousOn_collapsedStructure he (by fun_prop)
        (fun q hq => hρ0 q hq.1.1.2 hq.1.2 (hcl hq.2)) ?_ fun q hq => norm_smul_inv_norm hq.1.2
      exact ((continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousOn.inv₀
        fun q hq => norm_ne_zero_iff.2 hq.1.2).smul
          (continuous_fst.comp continuous_snd).continuousOn
  · by_cases hg : g (t, p) ≤ 0
    · simp only [H, if_pos hg, hsq]
    · simp only [H, if_neg hg]
      exact collapsedStructure_sq he (norm_smul_inv_norm hp)
        (hρ0 _ ht.2 hp (not_le.1 hg).le) v
  · simp [H, g, σ, h0]
  · have hg : g (t, p) ≤ 0 := min_le_of_right_le (by show 1 - ‖p.1‖ ≤ 0; linarith)
    simp [H, if_pos hg, σ, max_eq_left (min_le_of_right_le (by linarith : 2 - ‖p.1‖ ≤ 0)), h0]
  · have hg : ¬g (1, p) ≤ 0 := not_le.2 (lt_min (by norm_num) (sub_pos.2 hp1))
    simp only [H, if_neg hg, ρ, u]
    norm_num

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

end
