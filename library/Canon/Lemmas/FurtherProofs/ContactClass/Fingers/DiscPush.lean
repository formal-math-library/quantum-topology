/-
The boundary of an overtwisted disc is pushed off the disc.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.GrayStability.Field
import Canon.Lemmas.FurtherProofs.ContactClass.NullPush
import Canon.Manifold3.Contact

/-!
# Pushing the boundary of an overtwisted disc

A flow that is transverse to the contact planes pushes the boundary of an overtwisted disc off the
disc, and the pushed disc misses the boundary.

## Main results

* `FurtherProofs.ContactClass.hasNullPush_of_isDisc`: the push.
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

/-- **The push of an overtwisted disc.**  A family of maps that starts at the identity transversally
to the contact planes pushes the boundary of an overtwisted disc along a null push. -/
theorem hasNullPush_of_isDisc {H : ℝ → M → M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2) (hH0 : ∀ x, H 0 x = x)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : ℂ → M}
    (hD : IsOvertwisted.IsDisc α D) (hα : ∀ z, ‖z‖ = 1 →
      α (D z) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (D z)) 0 (1 : ℝ)] ≠ 0) :
    HasNullPush fun p : ℝ × ℝ => H p.2 (D (Complex.exp (p.1 * Complex.I))) := by
  let F : ℝ × ℂ → M := fun p => H p.1 (D p.2)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F :=
    hH.comp (contDiff_fst.contMDiff.prodMk (hD.1.comp contDiff_snd.contMDiff))
  have hinj : ∀ z, ‖z‖ = 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (0, z)) := fun z hz => by
    let v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (D z)) 0 (1 : ℝ)
    have h1 : ∀ (a : ℝ) (b : ℂ), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (0, z) (a, b) =
        a • v + (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D z b) := fun a b => by
      let A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (0, z)
      have h2 := (hF (0, z)).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have h3 : v = A (1, 0) := DFunLike.congr_fun (h2.comp (0 : ℝ)
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const z 0)).hasMFDerivAt).mfderiv 1
      have h4 : F ∘ (fun w : ℂ => ((0 : ℝ), w)) = D := funext fun w => hH0 _
      have h5 := (h2.comp z
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id z)).hasMFDerivAt).mfderiv
      rw [h4] at h5
      have h6 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D z b) = A (0, b) :=
        DFunLike.congr_fun h5 b
      rw [h3, h6, ← map_smul, ← map_add]
      exact congrArg A (by simp)
    refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (0, z))).2 ?_
    rintro ⟨a, b⟩ h2
    let ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α (D z)
    have h3 : ζ ![-(a • v)] = 0 := by
      have h4 := (hD.2.2.2 z hz (-(a • v))).2
        ⟨b, eq_neg_of_add_eq_zero_right ((h1 a b).symm.trans h2)⟩
      refine Eq.trans (congrArg _ (funext fun i => by fin_cases i; rfl)) h4
    rw [← GrayTrick.toLinear_apply, map_neg, map_smul, GrayTrick.toLinear_apply, neg_eq_zero] at h3
    obtain rfl : a = 0 := (smul_eq_zero.1 h3).resolve_right (hα z hz)
    have h5 := (h1 0 b).symm.trans h2
    rw [zero_smul, zero_add] at h5
    rw [(injective_iff_map_eq_zero _).1 (hD.2.2.1 z (by simp [hz])) b h5]
    rfl
  have key : ∀ᶠ s : ℝ in 𝓝 0, ∀ y ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1,
      H s (D y.1) = D y.2 → s = 0 := by
    refine ((isCompact_closedBall 0 1).prod
      (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases h : D y.1 = D y.2
    · have h1 : y.1 = y.2 := hD.2.1 hy.1 (Metric.sphere_subset_closedBall hy.2) h
      obtain ⟨U, hU, hUinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
        ((hF (0, y.2)).of_le (by simp)) (hinj y.2 (mem_sphere_zero_iff_norm.1 hy.2))
      have h2 : Tendsto (fun x : ℝ × ℂ × ℂ => (x.1, x.2.1)) (𝓝 (0, y)) (𝓝 (0, y.2)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp [h1])
      have h3 : Tendsto (fun x : ℝ × ℂ × ℂ => ((0 : ℝ), x.2.2)) (𝓝 (0, y)) (𝓝 (0, y.2)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [h2 hU, h3 hU] with x hx hx' hxy
      exact congrArg Prod.fst (hUinj hx hx' (hxy.trans (hH0 _).symm))
    · have h1 : Tendsto (fun x : ℝ × ℂ × ℂ => (H x.1 (D x.2.1), D x.2.2)) (𝓝 (0, y))
          (𝓝 (D y.1, D y.2)) := Continuous.tendsto' ((hH.continuous.comp (continuous_fst.prodMk
            (hD.1.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
              (hD.1.continuous.comp (continuous_snd.comp continuous_snd))) _ _ (by simp [hH0])
      filter_upwards [h1 (isOpen_compl_iff.2 isClosed_diagonal |>.mem_nhds h)] with x hx hxy
      exact absurd hxy hx
  filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with s hs hs0
  refine ⟨fun z => H s (D (((max 1 ‖z‖)⁻¹ : ℝ) • z)), ?_, fun u => ?_, fun z u h => ?_⟩
  · exact (hH.continuous.comp (continuous_const.prodMk hD.1.continuous)).comp
      (((continuous_const.max continuous_norm).inv₀ fun z => (lt_max_of_lt_left one_pos).ne').smul
        continuous_id)
  · simp
  · refine hs0.ne' (hs (_, Complex.exp (u * Complex.I)) ⟨?_, by simp⟩ (h.trans (hH0 _)))
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
    exact le_max_right _ _

end FurtherProofs.ContactClass
