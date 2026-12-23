/-
The side of the cross field of a band on an oriented surface.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Reading
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sides of bands

On an oriented surface the frame made of the velocity and of the cross field of an immersed band
keeps its orientation along the core.  So two bands which pass two common points have their cross
fields on the same side at both or at neither; in any coordinates at such a point the two ratios of
cross field and velocity then lie in one half plane.

## Main results

* `FurtherTheory.ColouredRelUnique.frameSide_mul_pos`,
  `FurtherTheory.ColouredRelUnique.im_div_mul_pos`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- The determinant of a frame of the plane. -/
def frameDet (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A (1, 0) 0 * A (0, 1) 1 - A (1, 0) 1 * A (0, 1) 0

/-- A linear map multiplies the determinant of frames, read in `ℂ`, by a constant. -/
theorem cross_map (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (B (A (1, 0))).re * (B (A (0, 1))).im - (B (A (1, 0))).im * (B (A (0, 1))).re =
      ((B (EuclideanSpace.single 0 1)).re * (B (EuclideanSpace.single 1 1)).im -
        (B (EuclideanSpace.single 0 1)).im * (B (EuclideanSpace.single 1 1)).re) * frameDet A := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 2), B w =
      w 0 • B (EuclideanSpace.single 0 1) + w 1 • B (EuclideanSpace.single 1 1) := fun w => by
    rw [← B.map_smul, ← B.map_smul, ← B.map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [h (A (1, 0)), h (A (0, 1)), frameDet]
  simp
  ring

/-- The imaginary part of a ratio has the sign of the determinant. -/
theorem im_div_eq (X v : ℂ) :
    (X / v).im = (v.re * X.im - v.im * X.re) / Complex.normSq v := by
  rw [Complex.div_im]; ring

/-- A frame is independent exactly when its determinant does not vanish. -/
theorem frameDet_ne_zero {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hA : Function.Injective A) :
    frameDet A ≠ 0 := by
  intro h
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : _ →L[ℝ] ℂ)
  have he : Function.Injective e :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.injective
  refine (injective_iff_im_div_ne_zero (e.comp A)).1 (he.comp hA) ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, im_div_eq, cross_map e A,
    h, mul_zero, zero_div]

/-- An endomorphism of the plane multiplies determinants of frames by its determinant. -/
theorem frameDet_comp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : frameDet (L.comp A) = L.det * frameDet A := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hL : L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [b, LinearMap.toMatrix_apply]
  have h : ∀ w : EuclideanSpace ℝ (Fin 2), L w =
      w 0 • L (EuclideanSpace.single 0 1) + w 1 • L (EuclideanSpace.single 1 1) := fun w => by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  simp only [frameDet, ContinuousLinearMap.comp_apply, hL]
  rw [h (A (1, 0)), h (A (0, 1))]
  simp
  ring

/-- The determinant of a frame read in `ℂ`. -/
theorem cross_repr (v X : EuclideanSpace ℝ (Fin 2)) :
    (Complex.orthonormalBasisOneI.repr.symm v).re * (Complex.orthonormalBasisOneI.repr.symm X).im -
      (Complex.orthonormalBasisOneI.repr.symm v).im * (Complex.orthonormalBasisOneI.repr.symm X).re =
      v 0 * X 1 - v 1 * X 0 := by
  simp [Complex.orthonormalBasisOneI_repr_symm_apply]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The determinant of the frame of a band at a point of its core. -/
def coreDet (f : ℝ × ℝ → F) (J : Set ℝ) (s : ℝ) : ℝ :=
  frameDet (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0))

omit [IsManifold (𝓡 2) ∞ F] in
/-- **In any coordinates two frames on one side have their ratios in one half plane.** -/
theorem im_div_mul_pos {ψ : OpenPartialHomeomorph F ℂ}
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source) {f g : ℝ × ℝ → F} {J : Set ℝ} {s : ℝ}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0))
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (J ×ˢ Icc (-1) 1) (s, 0)) (hs : s ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J s) (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hx : f (s, 0) ∈ ψ.source) (hfg : f (s, 0) = g (s, 0))
    (h : 0 < coreDet f J s * coreDet g J s) :
    0 < (derivWithin (fun t => ψ (f (s, t))) (Icc (-1) 1) 0 /
        derivWithin (fun r => ψ (f (r, 0))) J s).im *
      (derivWithin (fun t => ψ (g (s, t))) (Icc (-1) 1) 0 /
        derivWithin (fun r => ψ (g (r, 0))) J s).im := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 0 := uniqueDiffOn_Icc (by norm_num) 0 h0
  have hgx : g (s, 0) ∈ ψ.source := hfg ▸ hx
  obtain ⟨f1, f2⟩ := derivs_reading hψ hf hs h0 hJ hT hx
  obtain ⟨g1, g2⟩ := derivs_reading hψ hg hs h0 hJ hT hgx
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (f (s, 0))
  let Af : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0)
  let Ag : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (J ×ˢ Icc (-1) 1) (s, 0)
  have hBg : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (g (s, 0)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = B := by
    simp only [B]
    rw [hfg]
  rw [f1, f2, g1, g2, hBg]
  change 0 < (B (Af (0, 1)) / B (Af (1, 0))).im * (B (Ag (0, 1)) / B (Ag (1, 0))).im
  have hB : Function.Injective B := injective_mfderiv_chart hψ hψ' hx
  have hp : 0 < frameDet Af * frameDet Ag := h
  have hv : ∀ A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), frameDet A ≠ 0 → B (A (1, 0)) ≠ 0 :=
    fun A hA hb => hA (by
      have hz : A (1, 0) = 0 := hB (hb.trans (map_zero B).symm)
      simp [frameDet, hz])
  rw [im_div_eq, im_div_eq, cross_map B Af, cross_map B Ag, div_mul_div_comm]
  refine div_pos ?_ (mul_pos (Complex.normSq_pos.2 (hv _ (left_ne_zero_of_mul hp.ne')))
    (Complex.normSq_pos.2 (hv _ (right_ne_zero_of_mul hp.ne'))))
  rw [mul_mul_mul_comm]
  refine mul_pos (mul_self_pos.2 fun h0 => ?_) hp
  refine (injective_iff_im_div_ne_zero (B.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ])))).1 ?_ ?_
  · refine hB.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.injective.comp fun p q hpq => ?_)
    exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  · have h1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), 0] = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp
    have h2 : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(0 : ℝ), 1] = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    have e1 : ∀ p : ℝ × ℝ, ContinuousLinearMap.pi
        ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] p = ![p.1, p.2] := fun p => by
      ext i; fin_cases i <;> simp
    simp only [ContinuousLinearMap.comp_apply, e1, ContinuousLinearEquiv.coe_coe, h1, h2]
    rw [im_div_eq, h0, zero_div]

/-- **The side of a band is constant along its core.** -/
theorem frameSide_mul_pos (o : Manifold.Orientation (𝓡 2) F)
    (w₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {f : ℝ × ℝ → F} {p q : ℝ} (hpq : p < q)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (Icc p q ×ˢ Icc (-1) 1))
    (hi : ∀ s ∈ Icc p q, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (Icc p q ×ˢ Icc (-1) 1) (s, 0)))
    {s s' : ℝ} (hs : s ∈ Icc p q) (hs' : s' ∈ Icc p q) :
    0 < o.sign w₀ (f (s, 0)) * coreDet f (Icc p q) s *
      (o.sign w₀ (f (s', 0)) * coreDet f (Icc p q) s') := by
  let J : Set ℝ := Icc p q
  let T : Set ℝ := Icc (-1) 1
  have h0 : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hpq
  let S : ℝ → ℝ := fun r => o.sign w₀ (f (r, 0)) * coreDet f J r
  have hsgn : ∀ x, o.sign w₀ x = 1 ∨ o.sign w₀ x = -1 := fun x => by
    unfold Manifold.Orientation.sign; split_ifs <;> simp
  have hS : ∀ r ∈ J, S r ≠ 0 := fun r hr => mul_ne_zero
    (by rcases hsgn (f (r, 0)) with h | h <;> rw [h] <;> norm_num) (frameDet_ne_zero (hi r hr))
  have hloc : ∀ r ∈ J, ∀ᶠ r' in 𝓝[J] r, 0 < S r' * S r := by
    intro r hr
    set x₀ := f (r, 0)
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    let ψ : OpenPartialHomeomorph F ℂ :=
      (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).transHomeomorph e.toHomeomorph
    have hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source :=
      e.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := x₀))
    have hcore : ContinuousWithinAt (fun r' => f (r', 0)) J r :=
      (hf.continuousOn.comp (f := fun r' : ℝ => (r', (0 : ℝ))) (by fun_prop)
        fun a ha => ⟨ha, h0⟩) r hr
    have hnear : ∀ᶠ r' in 𝓝[J] r, f (r', 0) ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source :=
      hcore.tendsto.eventually ((chartAt _ x₀).open_source.mem_nhds (mem_chart_source _ x₀))
    -- the frame read in the fixed chart
    obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hf.continuousOn) ψ.source ψ.open_source
    have hrO : ((r, 0) : ℝ × ℝ) ∈ O := by
      have h : ((r, 0) : ℝ × ℝ) ∈ f ⁻¹' ψ.source ∩ J ×ˢ T := ⟨mem_chart_source _ x₀, hr, h0⟩
      exact (hOeq ▸ h : ((r, 0) : ℝ × ℝ) ∈ O ∩ J ×ˢ T).1
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hrO
    let J' : Set ℝ := J ∩ Icc (r - ε / 2) (r + ε / 2)
    let T' : Set ℝ := T ∩ Icc (-(ε / 2)) (ε / 2)
    have hJ' : UniqueDiffOn ℝ J' := by
      simp only [J', J, Icc_inter_Icc]
      exact uniqueDiffOn_Icc (max_lt (lt_min hpq (by linarith [hr.1]))
        (lt_min (by linarith [hr.2]) (by linarith)))
    have hT' : UniqueDiffOn ℝ T' := by
      simp only [T', T, Icc_inter_Icc]
      exact uniqueDiffOn_Icc (max_lt (lt_min (by norm_num) (by linarith))
        (lt_min (by linarith) (by linarith)))
    have h0' : (0 : ℝ) ∈ T' := ⟨h0, by linarith, by linarith⟩
    have hmaps : MapsTo f (J' ×ˢ T') ψ.source := by
      rintro ⟨a, b⟩ ⟨⟨ha, ha1, ha2⟩, hb, hb1, hb2⟩
      have hmem : ((a, b) : ℝ × ℝ) ∈ O := hεO (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by show -ε < a - r; linarith, by show a - r < ε; linarith⟩,
          by show -ε < b - 0; linarith, by show b - 0 < ε; linarith⟩)
      exact (hOeq.symm ▸ (⟨hmem, ha, hb⟩ : ((a, b) : ℝ × ℝ) ∈ O ∩ J ×ˢ T) :
        ((a, b) : ℝ × ℝ) ∈ f ⁻¹' ψ.source ∩ J ×ˢ T).1
    have hg : ContDiffOn ℝ ∞ (fun z => ψ (f z)) (J' ×ˢ T') := contMDiffOn_iff_contDiffOn.1
      (hψ.comp (hf.mono (prod_mono inter_subset_left inter_subset_left)) hmaps)
    have hv : ContinuousOn (fun a => derivWithin (fun c => ψ (f (c, 0))) J' a) J' :=
      ((hg.comp (f := fun c : ℝ => (c, (0 : ℝ))) (by fun_prop) fun c hc => ⟨hc, h0'⟩).derivWithin
        hJ' (by simp) : ContDiffOn ℝ ∞ _ J').continuousOn
    have hX : ContinuousOn (fun a => derivWithin (fun b => ψ (f (a, b))) T' 0) J' :=
      (contDiffOn_derivWithin_fiber hJ' hT' hg).1.continuousOn.comp
        (f := fun a : ℝ => (a, (0 : ℝ))) (by fun_prop) fun a ha => ⟨ha, h0'⟩
    let d : ℝ → ℝ := fun a => frameDet (((tangentCoordChange (𝓡 2) (f (a, 0)) x₀ (f (a, 0))) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (a, 0) :
        ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    have hd : ∀ a ∈ J', d a = (derivWithin (fun c => ψ (f (c, 0))) J' a).re *
        (derivWithin (fun b => ψ (f (a, b))) T' 0).im -
        (derivWithin (fun c => ψ (f (c, 0))) J' a).im *
          (derivWithin (fun b => ψ (f (a, b))) T' 0).re := by
      intro a ha
      have hm : f (a, 0) ∈ ψ.source := hmaps ⟨ha, h0'⟩
      have hfd := (hf (a, 0) ⟨ha.1, h0⟩).mdifferentiableWithinAt (by simp)
      obtain ⟨r1, r2⟩ := derivs_reading hψ
        (hfd.mono (prod_mono inter_subset_left inter_subset_left)) ha h0' (hJ' a ha) (hT' 0 h0') hm
      rw [mfderivWithin_subset (prod_mono inter_subset_left inter_subset_left)
        ((hJ'.prod hT') (a, 0) ⟨ha, h0'⟩).uniqueMDiffWithinAt hfd] at r1 r2
      have hB : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (f (a, 0)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) =
          (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
            (tangentCoordChange (𝓡 2) (f (a, 0)) x₀ (f (a, 0))) := by
        have h1 := (mdifferentiableAt_atlas (I := 𝓡 2)
          (chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x₀) hm).hasMFDerivAt
        rw [mfderiv_chartAt_eq_tangentCoordChange hm] at h1
        exact ((e.hasFDerivAt.hasMFDerivAt).comp (f (a, 0)) h1).mfderiv
      rw [r1, r2, hB]
      exact (cross_repr _ _).symm
    have hdc : ContinuousWithinAt d J r := by
      have hr' : r ∈ J' := ⟨hr, by linarith, by linarith⟩
      have hc : ContinuousOn d J' := ContinuousOn.congr
        (((Complex.continuous_re.comp_continuousOn hv).mul
          (Complex.continuous_im.comp_continuousOn hX)).sub
          ((Complex.continuous_im.comp_continuousOn hv).mul
          (Complex.continuous_re.comp_continuousOn hX))) hd
      exact (hc r hr').mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))))
    have hdet : ∀ a, d a = (tangentCoordChange (𝓡 2) (f (a, 0)) x₀ (f (a, 0))).det *
        coreDet f J a := fun a => frameDet_comp _ _
    have hd0 : d r ≠ 0 := by
      rw [hdet, show f (r, 0) = x₀ from rfl, show (tangentCoordChange (𝓡 2) x₀ x₀ x₀).det = 1 from ?_,
        one_mul]
      · exact frameDet_ne_zero (hi r hr)
      · rw [show tangentCoordChange (𝓡 2) x₀ x₀ x₀ = ContinuousLinearMap.id ℝ _ from
          ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)]
        exact LinearMap.det_id
    filter_upwards [hcore.tendsto.eventually (o.eventually_sign_mul_det_pos w₀ x₀),
      (hdc.mul_const (d r)).tendsto.eventually (lt_mem_nhds (mul_self_pos.2 hd0)),
      hnear] with a h1 h2 _
    rw [hdet a] at h2
    have h3 : d r = coreDet f J r := by
      rw [hdet, show f (r, 0) = x₀ from rfl,
        show tangentCoordChange (𝓡 2) x₀ x₀ x₀ = ContinuousLinearMap.id ℝ _ from
          ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)]
      simp [ContinuousLinearMap.det]
    rw [h3] at h2
    set D := (tangentCoordChange (𝓡 2) (f (a, 0)) x₀ (f (a, 0))).det
    have hD : 0 < D * D := mul_self_pos.2 fun hD0 => by simp [hD0] at h1
    have key : 0 < (S a * S r) * (D * D) := by
      have := mul_pos h1 h2
      have he : (S a * S r) * (D * D) =
          (o.sign w₀ (f (a, 0)) * o.sign w₀ x₀ * D) * (D * coreDet f J a * coreDet f J r) := by
        simp only [S]; ring
      rw [he]; exact this
    exact pos_of_mul_pos_left key hD.le
  have hpre := isPreconnected_Icc (a := p) (b := q)
  by_contra hneg
  have hind := hpre.induction₂ (fun a b => (0 < S s * S a ↔ 0 < S s * S b))
    (fun r hr => by
      filter_upwards [hloc r hr, self_mem_nhdsWithin] with a ha haJ
      constructor <;> intro h
      · rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_pos h1 (pos_of_mul_pos_left ha h2.le)
        · exact mul_pos_of_neg_of_neg h1 (neg_of_mul_pos_left ha h2.le)
      · rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_pos h1 (pos_of_mul_pos_right ha h2.le)
        · exact mul_pos_of_neg_of_neg h1 (neg_of_mul_pos_right ha h2.le))
    (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm) hs hs'
  exact hneg (hind.1 (mul_self_pos.2 (hS s hs)))

end FurtherTheory.ColouredRelUnique
