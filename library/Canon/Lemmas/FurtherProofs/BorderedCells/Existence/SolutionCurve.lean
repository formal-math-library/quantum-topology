/-
The curve of a solution on the disc of a cell.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.DiscStructure
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.DiscSolutions
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.ImageCorners
import Canon.Lemmas.RiemannSurface.Similarity.InjectiveImmersion

/-!
# The curve of a solution

A homeomorphism of the closed disc whose inverse solves the equation of the structures on the disc
of a cell, at the edge cover for the images of the corners, gives another parametrisation of the
cell that solves the equation of the structures on the surface.  So it gives a curve.

## Main results

* `FurtherProofs.BorderedCells.nonempty_moduliSpace_of_equation`: the curve.
-/

open Set Filter Metric HeegaardFloer BorderedFloer FloerTheory.BorderedNice
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {J : H.StructureFamily} {V : Set H.Surface}

/-- The structures on the disc are positively oriented. -/
theorem im_conj_mul_discStructure_pos {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {v : ℂ} (hv : v ≠ 0) :
    0 < ((starRingEnd ℂ) v * discStructure Φ J r z v).im := by
  have hd := mfderiv_param_ne_zero hΦ hz
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  set L : ℂ →L[ℝ] ℂ := J r (Φ z)
  have hpos : 0 < ((starRingEnd ℂ) (d * v) * L (d * v)).im :=
    (hJ.2 r hr).1 (Φ z) (d * v) (mul_ne_zero hd hv)
  have h : (starRingEnd ℂ) v * discStructure Φ J r z v =
      ((Complex.normSq d)⁻¹ : ℝ) * ((starRingEnd ℂ) (d * v) * L (d * v)) := by
    show (starRingEnd ℂ) v * (d⁻¹ * L (d * v)) = _
    rw [Complex.inv_def, (starRingEnd ℂ).map_mul]
    push_cast
    ring
  rw [h, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 (Complex.normSq_pos.2 hd)) hpos

/-- The derivative of a parametrisation takes the structures on the disc to those on the
surface. -/
theorem mfderiv_discStructure {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ) (J : H.StructureFamily)
    (r : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
    let K : ℂ →L[ℝ] ℂ := J r (Φ z)
    L (discStructure Φ J r z v) = K (L v) := by
  intro L K
  have hL : ∀ v, L v = L 1 * v := mfderiv_param_apply hΦ hz
  have hne : L 1 ≠ 0 := mfderiv_param_ne_zero hΦ hz
  rw [hL, hL v]
  exact mul_inv_cancel_left₀ hne _

/-- A solution on the disc of a cell is a curve of the plane for the structures on the disc. -/
theorem isCurveAt_of_equation {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {G η : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hre : ∀ z ∈ ball (0 : ℂ) 1, (G z).re ∈ Ioo (0 : ℝ) 1)
    (hη : ContDiffOn ℝ ∞ η (ball 0 1)) (hm : MapsTo η (ball 0 1) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ η z Complex.I =
      discStructure Φ J (G z).re (η z) (fderiv ℝ η z 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    CauchyTransform.IsCurveAt (fun p => discStructure Φ J (G p.1).re p.2) η z₀ := by
  have hn := isOpen_ball.mem_nhds hz₀
  have hp : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∈ 𝓝 (z₀, η z₀) :=
    prod_mem_nhds hn (isOpen_ball.mem_nhds (hm hz₀))
  have hGr : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (G p.1).re) (ball 0 1 ×ˢ ball 0 1) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (((hG.contDiffOn isOpen_ball).restrict_scalars ℝ).comp contDiffOn_fst fun p hp => hp.1)
  have hF : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => discStructure Φ J (G p.1).re p.2)
      (ball 0 1 ×ˢ ball 0 1) :=
    ContDiffOn.comp (g := fun p : ℝ × ℂ => discStructure Φ J p.1 p.2)
      (f := fun p : ℂ × ℂ => ((G p.1).re, p.2)) (contDiffOn_discStructure hΦ hJ)
      (hGr.prodMk contDiffOn_snd) fun p hp => ⟨Ioo_subset_Icc_self (hre _ hp.1), hp.2⟩
  exact {
    smooth := (hη.contDiffAt hn).of_le (WithTop.coe_le_coe.2 (le_top (a := (3 : ℕ∞))))
    field := (hF.contDiffAt hp).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
    sq := by
      filter_upwards [hp] with p hp a
      exact (discStructure_sq hΦ hJ (Ioo_subset_Icc_self (hre _ hp.1)) hp.2 a).1
    positive := fun a ha =>
      im_conj_mul_discStructure_pos hΦ hJ (Ioo_subset_Icc_self (hre _ hz₀)) (hm hz₀) ha
    equation := by
      filter_upwards [hn] with z hz
      exact heq z hz }

/-- **The curve of a solution** on the disc of a cell. -/
theorem nonempty_moduliSpace_of_equation (hΦ : C.IsDiscParam C.param) (h0 : C.corner 0 = 0)
    (hn : Boundedness.IsPositiveDomain H x y n)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {g : ℂ ≃ₜ ℂ}
    (hg : IsUpperMap g) (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    (hη : ContDiffOn ℝ ∞ (discMap g.symm) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (discMap g.symm) z Complex.I =
      discStructure C.param J (imageCover C (discMap g) z).re (discMap g.symm z)
        (fderiv ℝ (discMap g.symm) z 1)) :
    (H.imageModuliSpace J x y n ρs).Nonempty := by
  have hθ := hg.isDiscHomeo
  obtain ⟨C', hC', hs, -, hcov⟩ := exists_cell_imageCover h0 hθ (discMap_one hg0) (discMap_I hg1)
    (discMap_neg_one g)
  set η := discMap g.symm
  set G := imageCover C (discMap g)
  have hm : MapsTo η (ball 0 1) (ball 0 1) := fun z hz =>
    (hθ.symm.mem_ball_iff z (ball_subset_closedBall hz)).2 hz
  have hinj : InjOn η (ball 0 1) := hθ.invOn.2.injOn.mono ball_subset_closedBall
  have hG : ∀ z ∈ ball (0 : ℂ) 1, (G z).re ∈ Ioo (0 : ℝ) 1 := hcov.re_mem
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.param (ball 0 1) :=
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball hΦ.holomorphic
  -- the derivative of the new parametrisation
  have hd : ∀ z ∈ ball (0 : ℂ) 1, ∃ D : ℂ →L[ℝ] ℂ, (∀ v, D v = D 1 * v) ∧ D 1 ≠ 0 ∧
      D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.param (η z) ∧
      ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C'.param z v : ℂ) = D (fderiv ℝ η z v) := fun z hz => by
    refine ⟨_, mfderiv_param_apply hΦ (hm hz), mfderiv_param_ne_zero hΦ (hm hz), rfl, fun v => ?_⟩
    have h1 := ((hsm.contMDiffAt (isOpen_ball.mem_nhds (hm hz))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h2 := ((hη.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
    rw [hC']
    exact DFunLike.congr_fun (h1.comp z h2).mfderiv v
  have hsol : SolvesEquation C' J G := by
    refine ⟨hC' ▸ hsm.comp hη.contMDiffOn hm, fun z hz => ?_, fun z hz => ?_⟩ <;>
      obtain ⟨D, hD, hD1, hDe, hDv⟩ := hd z hz
    · exact fun h => mul_ne_zero hD1 (CauchyTransform.fderiv_ne_zero_of_injOn
        (isCurveAt_of_equation hΦ hJ hcov.differentiableOn hG hη hm heq hz)
        (isOpen_ball.mem_nhds hz) hinj) ((hD _).symm.trans ((hDv 1).symm.trans h))
    · have h1 := mfderiv_discStructure hΦ J (G z).re (hm hz) (fderiv ℝ η z 1)
      rw [← heq z hz] at h1
      have h2 : ∀ w : ℂ, (J (G z).re (C'.param z) w : ℂ) = J (G z).re (C.param (η z)) w := fun w =>
        congrArg (fun a => (J (G z).re a w : ℂ)) (congrFun hC' z)
      refine (hDv _).trans ((hDe ▸ h1).trans ((h2 _).symm.trans ?_))
      exact congrArg (fun w : ℂ => (J (G z).re (C'.param z) w : ℂ)) (hDe ▸ (hDv 1).symm)
  obtain ⟨hcurve, hdom⟩ := isCurve_of_solvesEquation C' hcov hsol hn.eq_on_regions hJ.1.1
  exact ⟨_, _, ⟨_, _, _, _, _, _, _, _, hcurve, hdom, rfl⟩, rfl⟩

end FurtherProofs.BorderedCells
