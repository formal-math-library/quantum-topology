/-
Flat connections on the slice of the example have a twist along the tube over the ball.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.ChangedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Parallel
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice

/-!
# The twist of flat connections

## Main result

* `FurtherProofs.SkeinTriangle.hasTwist_torusSlice`
-/

open scoped Manifold ContDiff Quaternion
open Manifold Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot

/-- **Flat connections of the slice have a twist along the tube**: their holonomy along its core is
neither `1` nor `-1`, since the core goes an odd number of times round the second direction and the
bundle is odd over the tori in the first two directions. -/
theorem hasTwist_torusSlice {σ : Circle × ℂ → FlatTorus 3} (hσ : InstantonKnot.IsTube σ)
    {l : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℤ} (hl : Continuous l) (hm : Odd m)
    (hlσ : ∀ t, FlatTorus.proj (l t) = σ (Circle.exp t, 0))
    (hlm : ∀ t, l (t + 2 * Real.pi) = l t + EuclideanSpace.single 1 (m : ℝ))
    {B : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => Quaternion ℝ}
    (hB : torusSlice.onCover.term.IsCritical B) {δ : ℝ} (hδ : 0 < δ) :
    torusSlice.onCover.bundle.HasTwist (σ '' {p | ‖p.2‖ < δ}) B := by
  by_contra h
  have hφ := FlatTorus.contMDiff_proj (d := 3) ∞
  have hφe (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
      FlatTorus.proj (z + EuclideanSpace.single i 1) = FlatTorus.proj z :=
    (FlatTorus.proj_eq_proj_iff.2 fun j => ⟨if j = i then 1 else 0, by simp⟩).symm
  obtain ⟨V₀, hV₀⟩ := exists_isFrameAlong_torusSlice
  obtain ⟨V, hV, h0⟩ := hV₀.exists_isFormAt_zero hB.1 hφ fun z => hB.curvature_eq_zero rfl
  obtain ⟨p, hp, hpV⟩ := hV.exists_conj_const h0 (hφ.mdifferentiable (by simp)) (hφe 0)
  obtain ⟨r, hr, hrV⟩ := hV.exists_conj_const h0 (hφ.mdifferentiable (by simp)) (hφe 1)
  -- the changes of the frame anticommute
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    z.2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + 0 := by fun_prop
  have hpr : p * r = -(r * p) :=
    (isOddTorus_torusSlice (FlatTorus.proj 0)).mul_eq_neg (hV.comp hg) (p := fun _ => p)
      (q := fun _ => r) continuous_const (fun z => ⟨hp, fun u => by
        rw [← hpV]
        simp [add_smul, add_right_comm]⟩) continuous_const (fun z => ⟨hr, fun u => by
          rw [← hrV]
          simp [add_smul, add_assoc]⟩) 0
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have ha : Function.Antiperiodic (fun z => V z p) (EuclideanSpace.single 1 1) := fun z => by
    have h1 : r * p * r⁻¹ = -p := (mul_inv_eq_iff_eq_mul₀ hr0).2 (by rw [neg_mul, hpr, neg_neg])
    exact (hrV z p).trans (by rw [h1, map_neg])
  -- a parallel section over the tube
  have hls (t : ℝ) : FlatTorus.proj (l t) ∈ σ '' {p | ‖p.2‖ < δ} :=
    ⟨(Circle.exp t, 0), by simpa using hδ, (hlσ t).symm⟩
  obtain ⟨f, hf, hf0⟩ := QuaternionBundle.exists_parallel_of_not_hasTwist
    (F := torusSlice.onCover.bundle) (hσ.isOpen_image δ) (hσ.isPreconnected_image hδ) hB.1 h (hls 0)
      (V (l 0) p)
  have h1 := QuaternionBundle.symm_apply_eq_of_covForm_eq_zero h0 hφ.continuous (hσ.isOpen_image δ)
    (fun x hx => ⟨(hf x hx).1.isDiffAt, (hf x hx).2⟩) hl hls (0 + 2 * Real.pi) 0
  have h2 : FlatTorus.proj (l (0 + 2 * Real.pi)) = FlatTorus.proj (l 0) := by
    rw [hlσ, hlσ, zero_add, Circle.exp_two_pi, Circle.exp_zero]
  rw [h2, hf0, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_eq, hlm] at h1
  obtain ⟨k, rfl⟩ := hm
  have h3 : EuclideanSpace.single (1 : Fin 3) ((2 * k + 1 : ℤ) : ℝ) =
      (2 * k + 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    simp
  rw [h3] at h1
  have h4 := eq_neg_iff_add_eq_zero.1 (h1.trans (ha.odd_zsmul_antiperiodic k (l 0)))
  rw [← two_smul ℝ] at h4
  simpa [norm_smul, hp] using congrArg norm h4

end FurtherProofs.SkeinTriangle
