/-
The position on a line along a curve for a cylindrical structure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ConeLines
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfCircles
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The position on a line is nearly harmonic

Along a curve for a cylindrical structure, the position of the points on a given line and the
logarithm of the length of the covector satisfy the Cauchy-Riemann equations up to a term that is
quadratic in the distance of the lines through the points from the given one.

## Main results

* `KnotContact.IsCylindrical.fderivWithin_inner_line`: the equations.
* `KnotContact.IsCylindrical.abs_laplacian_inner_line_le`: the Laplacian of the position.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace KnotContact.IsCylindrical

open Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {S D : Set ℂ} {u : ℂ → Phase} {T : Target}
  {z : ℂ} (hJ : IsCylindrical J) (hT : T ∈ cylindricalTargets J) (hu : IsCurve T.acs L S D u)
include hJ hT hu

/-- **The position on a line and the length of the covector** are conjugate up to the motion of the
line. -/
theorem fderivWithin_inner_line (hS : UniqueDiffOn ℝ S) (hz : z ∈ D ∩ S) (y : Phase) (v : ℂ) :
    fderivWithin ℝ (fun w => ⟪(u w).1 - y.1, ‖(u w).2‖⁻¹ • (u w).2⟫) S z v =
      ⟪(orientedLine (u z)).1 - y.1, (fderivWithin ℝ (fun w => orientedLine (u w)) S z v).2⟫ -
        fderivWithin ℝ (fun w => Real.log ‖(u w).2‖) S z (v * Complex.I) := by
  have hx : (u z).2 ≠ 0 := hu.mapsTo hz
  have hn : ‖(u z).2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs := hS z hz.2
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u S z) S z := by
    have h1 := hu.contDiffOn.differentiableOn (by simp) z hz
    rw [inter_comm, differentiableWithinAt_inter (hu.isOpen.mem_nhds hz.1)] at h1
    exact h1.hasFDerivWithinAt
  set A := fderivWithin ℝ u S z
  obtain ⟨E, hE, hEv⟩ := hasFDerivAt_direction hx
  obtain ⟨O, hO, hOv⟩ := hasFDerivAt_orientedLine hx
  have h1 := ((hd.fst.sub_const y.1).inner ℝ (hE.comp_hasFDerivWithinAt z hd)).fderivWithin hs
  have h2 := (hO.comp_hasFDerivWithinAt z hd).fderivWithin hs
  have h3 := (((hasFDerivAt_norm_snd hx).comp_hasFDerivWithinAt z hd).log hn).fderivWithin hs
  refine (DFunLike.congr_fun h1 v).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun (B : ℂ →L[ℝ] Phase) (l : ℂ →L[ℝ] ℝ) =>
    ⟪(orientedLine (u z)).1 - y.1, (B v).2⟫ - l (v * Complex.I)) h2 h3).symm
  have h4 : A v = -J (u z) (A (v * Complex.I)) := by
    have h5 := hu.fderivWithin_apply (fun x hx v => by rw [hT.1 hx, hJ.apply_apply x hx]) hz v
    rwa [hT.1 hx] at h5
  have h5 : ⟪(A v).1, ‖(u z).2‖⁻¹ • (u z).2⟫ =
      -(‖(u z).2‖⁻¹ * (‖(u z).2‖⁻¹ * ⟪(u z).2, (A (v * Complex.I)).2⟫)) := by
    rw [h4, real_inner_smul_right, real_inner_comm, Prod.fst_neg, inner_neg_right,
      hJ.inner_apply_fst hx, mul_neg]
  simp [hEv, hOv, h5, inner_orientedLine_fst_sub _ _ (inner_contactPart_snd hx _), ← sub_eq_add_neg]

/-- **The position on a line is nearly harmonic** when the lines through the points are near the
given one. -/
theorem abs_laplacian_inner_line_le (hS : UniqueDiffOn ℝ S) (hz : z ∈ D) (hzS : S ∈ 𝓝 z)
    (y : Phase) : |Δ (fun w => ⟪(u w).1 - y.1, ‖(u w).2‖⁻¹ • (u w).2⟫) z| ≤
      2 * (‖iteratedFDerivWithin ℝ 1 (fun w => orientedLine (u w) - y) S z‖ ^ 2 +
        ‖orientedLine (u z) - y‖ *
          ‖iteratedFDerivWithin ℝ 2 (fun w => orientedLine (u w) - y) S z‖) := by
  set P : ℂ → ℝ := fun w => ⟪(u w).1 - y.1, ‖(u w).2‖⁻¹ • (u w).2⟫
  set l : ℂ → ℝ := fun w => Real.log ‖(u w).2‖
  set ψ : ℂ → Phase := fun w => orientedLine (u w) - y
  have hmem : z ∈ S := mem_of_mem_nhds hzS
  have hx : (u z).2 ≠ 0 := hu.mapsTo ⟨hz, hmem⟩
  have hU : ContDiffAt ℝ ∞ u z :=
    hu.contDiffOn.contDiffAt (inter_mem (hu.isOpen.mem_nhds hz) hzS)
  have hn : ContDiffAt ℝ ∞ (fun w => ‖(u w).2‖) z := hU.snd.norm ℝ hx
  have hl : ContDiffAt ℝ ∞ l z := hn.log (norm_ne_zero_iff.2 hx)
  have hP : ContDiffAt ℝ ∞ P z := (hU.fst.sub contDiffAt_const).inner ℝ
    ((hn.inv (norm_ne_zero_iff.2 hx)).smul hU.snd)
  have hψ : ContDiffAt ℝ ∞ ψ z := ((contDiffAt_orientedLine hx).comp z hU).sub contDiffAt_const
  have h2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} (hf : ContDiffAt ℝ ∞ f z)
      (a : ℂ) : HasFDerivAt (fun w => fderiv ℝ f w a) ((fderiv ℝ (fderiv ℝ f) z).flip a) z := by
    simpa using ((hf.fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const a z)
  have heq : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ P w v =
      ⟪(ψ w).1, (fderiv ℝ ψ w v).2⟫ - fderiv ℝ l w (v * Complex.I) := by
    filter_upwards [hu.isOpen.mem_nhds hz, eventually_mem_nhds_iff.2 hzS] with w hw hwS v
    have h3 := hJ.fderivWithin_inner_line hT hu hS ⟨hw, mem_of_mem_nhds hwS⟩ y v
    simp only [fderivWithin_of_mem_nhds hwS] at h3
    rw [h3, fderiv_sub_const]
    rfl
  -- the derivatives of the two terms
  have h3 (a : ℂ) := ((hψ.differentiableAt (by simp)).hasFDerivAt.fst.inner ℝ (h2 hψ a).snd).sub
    (h2 hl (a * Complex.I))
  have h4 (a : ℂ) := (h2 hP a).unique ((h3 a).congr_of_eventuallyEq (heq.mono fun w hw => hw a))
  have h5 := DFunLike.congr_fun (h4 1) 1
  have h6 := DFunLike.congr_fun (h4 Complex.I) Complex.I
  have h7 := ((hl.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
    (by simp)).eq 1 Complex.I
  have h8 {k : ℕ} : iteratedFDerivWithin ℝ k ψ S z = iteratedFDeriv ℝ k ψ z :=
    iteratedFDerivWithin_eq_iteratedFDeriv hS (hψ.of_le (by exact_mod_cast le_top)) hmem
  have h9 (a b : Phase) : |⟪a.1, b.2⟫| ≤ ‖a‖ * ‖b‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (_root_.norm_fst_le a) (_root_.norm_snd_le b) (norm_nonneg _) (norm_nonneg _))
  have h10 {a : ℂ} (ha : ‖a‖ = 1) : |⟪(ψ z).1, (fderiv ℝ (fderiv ℝ ψ) z a a).2⟫ +
      ⟪(fderiv ℝ ψ z a).1, (fderiv ℝ ψ z a).2⟫| ≤
        ‖fderiv ℝ ψ z‖ ^ 2 + ‖ψ z‖ * ‖fderiv ℝ (fderiv ℝ ψ) z‖ := by
    have h11 := (fderiv ℝ ψ z).le_opNorm a
    have h12 := (fderiv ℝ (fderiv ℝ ψ) z).le_opNorm₂ a a
    rw [ha, mul_one] at h11 h12
    rw [mul_one] at h12
    refine (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ((h9 _ _).trans ?_)
      ((h9 _ _).trans (mul_le_mul_of_nonneg_left h12 (norm_nonneg _)))))
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h11 2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, h8, h8, norm_iteratedFDeriv_one,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, two_mul]
  simp only [iteratedFDeriv_two_apply]
  simp at h5 h6
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h10 norm_one)
    (h10 Complex.norm_I)))
  congr 1
  simp [h5, h6, h7]

end KnotContact.IsCylindrical
