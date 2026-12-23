/-
Tubes of a link with the radius of the solid tori changed.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeTopology

/-!
# Thinner and thicker tubes

A tube `T` of a link parametrizes solid tori by `ℝ × ℂ`, the solid torus being the image of the
unit disc.  Composing with the dilation `(t, w) ↦ (t, c w)` of `ℝ × ℂ` by a non-zero real number
`c` gives a tube of the same link whose solid tori are the images of the discs of radius `|c|`.

## Main definitions and results

* `Knot.Tube.scale`: the tube `(t, w) ↦ T i (t, c w)`.
* `Knot.Tube.mfderiv_scale`: its differential.
* `Knot.Tube.closedTube_scale_subset_openTube`: for `|c| < 1` its solid tori lie in the open
  solid tori of `T`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The dilation `(t, w) ↦ (t, c w)` of `ℝ × ℂ` by a non-zero real number `c`, as a linear
automorphism. -/
def discScale (c : ℝ) (hc : c ≠ 0) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))

/-- The dilation of `ℝ × ℂ` by `c` sends `(t, w)` to `(t, c w)`. -/
theorem discScale_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × ℂ) :
    discScale c hc p = (p.1, (c : ℂ) * p.2) := by
  refine Prod.ext rfl ?_
  change (Units.mk0 c hc) • p.2 = (c : ℂ) * p.2
  rw [Units.smul_def, Units.val_mk0, Complex.real_smul]

/-- The tube `(t, w) ↦ T i (t, c w)` of the same link, for a non-zero real number `c`: its solid
tori are the images under `T` of the discs of radius `|c|`. -/
def scale (T : Tube L) (c : ℝ) (hc : c ≠ 0) : Tube L where
  toFun i p := T i (p.1, (c : ℂ) * p.2)
  contMDiff' i := by
    have h := contMDiff_comp_cle (T.contMDiff i) (discScale c hc)
    simpa only [discScale_apply] using h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    have h := mfderiv_comp_cle_injective (T.contMDiff i) (discScale c hc) p
      (T.mfderiv_injective i _)
    have hfun : (fun q => T i (discScale c hc q)) = fun q : ℝ × ℂ => T i (q.1, (c : ℂ) * q.2) :=
      funext fun q => congrArg (T i) (discScale_apply c hc q)
    rw [hfun] at h
    exact h
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, hk⟩ := T.injective h
    exact ⟨hij, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc) hw, hk⟩
  core' i t := by
    change T i (t, (c : ℂ) * 0) = L i t
    rw [mul_zero]
    exact T.core i t

/-- The point `(t, w)` of the tube `T.scale c` is the point `(t, c w)` of `T`. -/
theorem scale_apply (T : Tube L) (c : ℝ) (hc : c ≠ 0) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.scale c hc i (t, w) = T i (t, (c : ℂ) * w) :=
  rfl

/-- The differential of the tube `T.scale c` at `(t, w)` is the differential of `T` at
`(t, c w)` after the dilation. -/
theorem mfderiv_scale (T : Tube L) (c : ℝ) (hc : c ≠ 0) (i : Fin n) (p v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T.scale c hc i) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (p.1, (c : ℂ) * p.2)
        (v.1, (c : ℂ) * v.2) := by
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (discScale c hc p) :=
    ((T.contMDiff i).mdifferentiable (by simp)) _
  have hed : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (discScale c hc) p := ((contMDiff_cle (discScale c hc)).mdifferentiable (by simp)) _
  have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ discScale c hc) p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (discScale c hc p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (discScale c hc) p) :=
    mfderiv_comp p hfd hed
  have hfun : T i ∘ discScale c hc = T.scale c hc i := by
    funext q
    exact congrArg (T i) (discScale_apply c hc q)
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ discScale c hc) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (discScale c hc p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (discScale c hc) p v) :=
    congrArg (fun φ => φ v) hcomp
  rw [mfderiv_cle, discScale_apply, discScale_apply, hfun] at h2
  exact h2

/-- For `|c| < 1` the solid tori of the tube `T.scale c` lie in the open solid tori of `T`. -/
theorem closedTube_scale_subset_openTube (T : Tube L) {c : ℝ} (hc : c ≠ 0) (h1 : |c| < 1) :
    (T.scale c hc).closedTube ⊆ T.openTube := by
  intro x hx
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, (t, (c : ℂ) * w), ⟨mem_univ _, ?_⟩, (T.scale_apply c hc i t w).symm⟩
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |c| * ‖w‖ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg c)
    _ < 1 := by rwa [mul_one]

/-- A point of `T` at a disc coordinate of modulus at most `|c|` lies in the solid tori of the
tube `T.scale c`. -/
theorem apply_mem_closedTube_scale (T : Tube L) {c : ℝ} (hc : c ≠ 0) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ |c|) : T i (t, w) ∈ (T.scale c hc).closedTube := by
  refine mem_iUnion.2 ⟨i, (t, (c : ℂ)⁻¹ * w), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ (abs_pos.2 hc), mul_one]
    exact hw
  · rw [T.scale_apply c hc i t, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc)]

end Knot.Tube
