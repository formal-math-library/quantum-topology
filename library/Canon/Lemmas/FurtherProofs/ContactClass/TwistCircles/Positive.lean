/-
The bands of the strips are positive on the double of a page.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.PageSurface

/-!
# The bands on the double of a page are positive

The double of a page is oriented as the boundary of the lower half of the book, in the manifold with
the opposite orientation.  The strips run against the binding where they start, so the angle along a
strip, followed by the height across it, is positive.

## Main results

* `FurtherProofs.ContactClass.IsPageSurface.isPositiveAt`
-/

open Set Function Filter Topology Module FarFloer.Contact HeegaardFloer FloerAnalysis Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis.Isotopy (IsBand bandDeriv IsPositiveAt)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- The band coordinates of a surface, with the angle as the real part and the height as the line,
times the imaginary part. -/
def bandBox (G : ℝ × ℝ → S) (v : ℝ × ℂ) : S × ℝ :=
  (G (v.2.re, v.1), v.2.im)

omit [RiemannSurface S] in
/-- The differential of the coordinates of a band times a line. -/
theorem hasMFDerivAt_bandBox {G : ℝ × ℝ → S} (hG : IsBand G) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (bandBox G) 0
      ((((bandDeriv G 0).comp ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) : ℝ × ℂ →L[ℝ] ℂ × ℝ)) := by
  set A : ℝ × ℂ →L[ℝ] ℝ × ℝ := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℂ) with hA
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (G ∘ A) 0 ((bandDeriv G 0).comp A) := by
    refine HasMFDerivAt.comp (0 : ℝ × ℂ) ?_ A.hasMFDerivAt
    rw [map_zero]
    exact (hG.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  exact h1.prodMk (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasMFDerivAt

/-- If a band is negative, its coordinates times a line are positive in this order. -/
theorem preservesAt_bandBox
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {G : ℝ × ℝ → S} (hG : IsBand G)
    (hneg : signedArea (bandDeriv G 0 (1, 0)) (bandDeriv G 0 (0, 1)) < 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (oS.prod Diag.lineOrientation) (bandBox G) 0 := by
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  set b : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hb
  set A : ℝ × ℂ →L[ℝ] ℂ × ℝ := ((bandDeriv G 0).comp ((Complex.reCLM.comp
    (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) with hA
  have key : 0 < b.det fun i => A (realComplexBasis i) := by
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [hb, Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, e0, e1,
      e2, Basis.prod_repr_inl, Basis.prod_repr_inr, realComplexBasis_zero, realComplexBasis_one,
      realComplexBasis_two]
    simp [signedArea, hA] at hneg ⊢
    linarith
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_real_prod_complex hn
    realComplexBasis b stdOrientationRealComplex_eq
      (Diag.prod_orientation_eq hoS (fun _ => rfl) hn _) ?_
  rw [(hasMFDerivAt_bandBox hG).mfderiv]
  exact key

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L} {ρ : M → ℂ} {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- **The bands on the double of a page are positive**, if in a positive tube the height and the
angle both grow with the coordinates of the tube, or both fall. -/
theorem IsPageSurface.isPositiveAt (hC : IsPageSurface o L ρ oX C) (hT : T.PreservesOrientation o)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {G : ℝ × ℝ → S} (hG : IsBand G) {j : Fin n} {t c k : ℝ}
    (hck : 0 < c * k) (he : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Diag.level C (Φ (G p)) =
      T j (t + c * stripHeight p.2, ((k * p.1 : ℝ) : ℂ))) : IsPositiveAt G 0 := by
  set st := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex with hst
  -- the collar of the Riemann surface
  set D : S × ℝ → M := fun p => C (Φ p.1, p.2) with hD
  have hDs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ D := hC.isLocalDiffeomorph.contMDiff.comp
    ((Φ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hDo : (oS.prod Diag.lineOrientation).PreservesAt (-o) D (bandBox G 0) :=
    Manifold.Orientation.PreservesAt.comp (hC.preserves _)
      ((hΦ _).prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (hC.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) _)
  have hB := hasMFDerivAt_bandBox hG
  -- the coordinates of the tube
  set f : ℝ × ℝ → ℝ × ℂ := fun p => (t + c * stripHeight p.2, ((k * p.1 : ℝ) : ℂ)) with hf
  have hTl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T j) (f 0) := by
    have := isLocalDiffeomorphAt_tube T j (f 0)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  have h0 : D (bandBox G 0) = T j (f 0) := he.self_of_nhds
  set Ψ : ℝ × ℂ → ℝ × ℂ := hTl.localInverse ∘ D ∘ bandBox G with hΨ
  have hDB : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (D ∘ bandBox G) 0 :=
    (hDs.mdifferentiable (by simp) _).comp 0 hB.mdifferentiableAt
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Ψ 0 :=
    MDifferentiableAt.comp (0 : ℝ × ℂ) (g := hTl.localInverse) (f := D ∘ bandBox G) (by
      rw [comp_apply, h0]
      exact hTl.localInverse_mdifferentiableAt (by simp)) hDB
  set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Ψ 0 with hA
  have hΨf : HasFDerivAt Ψ A 0 := hΨd.hasMFDerivAt.hasFDerivAt
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (Ψ 0) :=
    (contMDiff_tube_self T j _).mdifferentiableAt (by simp)
  have hTΨ : T j ∘ Ψ =ᶠ[𝓝 0] D ∘ bandBox G := by
    have h1 : Tendsto (D ∘ bandBox G) (𝓝 0) (𝓝 (T j (f 0))) := h0 ▸ hDB.continuousAt
    exact h1.eventually hTl.localInverse_eventuallyEq_right
  -- along the surface
  obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_stripHeight 0
  have hreal : ∀ s x : ℝ, A (s, (x : ℂ)) = (c * b * s, ((k * x : ℝ) : ℂ)) := fun s x => by
    set J : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) with hJ
    have h1 : HasFDerivAt (Ψ ∘ J) (A.comp J) 0 :=
      HasFDerivAt.comp 0 (by rwa [map_zero]) J.hasFDerivAt
    have hfc : ContinuousAt f 0 := by
      have := contDiff_stripHeight.continuous
      exact Continuous.continuousAt (by fun_prop)
    have h2 : Ψ ∘ J =ᶠ[𝓝 0] f := by
      filter_upwards [he, hfc.tendsto.eventually hTl.localInverse_eventuallyEq_left] with p hp hp'
      refine Eq.trans ?_ hp'
      refine congrArg hTl.localInverse (Eq.trans ?_ hp)
      simp [hD, hJ, bandBox, Diag.level]
    have h3 : HasFDerivAt f (((c * b) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (k • ContinuousLinearMap.fst ℝ ℝ ℝ))) 0 := by
      refine HasFDerivAt.prodMk ?_ (Complex.ofRealCLM.hasFDerivAt.comp 0
        (hasFDerivAt_fst.const_mul k))
      have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
        hasFDerivAt_snd
      have := ((HasDerivAt.comp_hasFDerivAt (0 : ℝ × ℝ) (h₂ := stripHeight) hbd hs).const_mul
        c).const_add t
      rwa [smul_smul] at this
    have h4 := congrArg (fun B : ℝ × ℝ →L[ℝ] ℝ × ℂ => B (x, s))
      ((h1.congr_of_eventuallyEq h2.symm).unique h3)
    simpa [hJ] using h4
  -- across the surface
  have him : 0 ≤ (A (0, Complex.I)).2.im := by
    have h1 : HasDerivAt (fun τ : ℝ => ((0 : ℝ), (τ : ℂ) * Complex.I)) ((0 : ℝ), Complex.I) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have h2 : HasDerivAt (fun τ : ℝ => Ψ (0, (τ : ℂ) * Complex.I)) (A (0, Complex.I)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [Complex.ofReal_zero, zero_mul]) h1
    have h3 : HasDerivAt (fun τ : ℝ => (Ψ (0, (τ : ℂ) * Complex.I)).2.im)
        (A (0, Complex.I)).2.im 0 :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have hcont : Tendsto (fun τ : ℝ => ((0 : ℝ), (τ : ℂ) * Complex.I)) (𝓝 0) (𝓝 0) := by
      have := h1.continuousAt.tendsto
      rwa [Complex.ofReal_zero, zero_mul] at this
    have hB0 : ∀ (s : ℝ) {w : ℂ}, w ≠ 0 → T j (s, w) ∉ ⋃ i, range (L i) := fun s w hw hm => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
      rw [← T.core] at hu
      exact hw (T.injective hu).2.1.symm
    have key := mul_deriv_nonneg_of_eventually_mul_nonneg (c := 1) h3 ?_ ?_
    · simpa using key
    · have : Ψ 0 = f 0 := (congrArg hTl.localInverse h0).trans
        hTl.localInverse_eventuallyEq_left.self_of_nhds
      rw [Complex.ofReal_zero, zero_mul]
      exact (congrArg (fun x : ℝ × ℂ => x.2.im) this).trans (by simp [hf])
    · filter_upwards [hcont.eventually hTΨ] with τ hτ
      set z := Ψ (0, (τ : ℂ) * Complex.I) with hz
      replace hτ : T j z = C (Φ (G (((τ : ℂ) * Complex.I).re, 0)), ((τ : ℂ) * Complex.I).im) := hτ
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at hτ
      rcases eq_or_ne z.2 0 with hz0 | hz0
      · simp [hz0]
      · have h4 := hρ j z.1 z.2 hz0
        have h5 := hB0 z.1 hz0
        have h6 : (ρ (T j z)).im = z.2.im / ‖z.2‖ := by
          rw [h4, Complex.div_ofReal_im]
        have hn := norm_pos_iff.2 hz0
        rcases le_total 0 τ with h | h
        · have h7 := ((hC.mem_upper_iff (Φ (G (((τ : ℂ) * Complex.I).re, 0))) τ).2 h)
          rw [← hτ] at h7
          have h8 := h7.resolve_left h5
          rw [h6, le_div_iff₀ hn, zero_mul] at h8
          rw [one_mul]
          exact mul_nonneg h h8
        · have h7 := ((hC.mem_lower_iff (Φ (G (((τ : ℂ) * Complex.I).re, 0))) τ).2 h)
          rw [← hτ] at h7
          have h8 := h7.resolve_left h5
          rw [h6, div_le_iff₀ hn, zero_mul] at h8
          rw [one_mul]
          exact mul_nonneg_of_nonpos_of_nonpos h h8
  have hAi : Injective A := by
    obtain ⟨D', hD', -⟩ := hDo
    intro v w hvw
    have h1 : ∀ v, D' (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (bandBox G) 0 v) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (Ψ 0) (A v) := fun v =>
      (hD' _).trans ((mfderiv_comp_apply (0 : ℝ × ℂ) (g := D) (f := bandBox G)
        (hDs.mdifferentiable (by simp) _) hB.mdifferentiableAt v).symm.trans
          ((congrArg (fun B : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B v)
            hTΨ.mfderiv_eq.symm).trans (mfderiv_comp_apply (0 : ℝ × ℂ) (g := T j) (f := Ψ)
              hTd hΨd v)))
    have h2 := D'.injective ((h1 v).trans ((congrArg _ hvw).trans (h1 w).symm))
    rw [hB.mfderiv] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    have h5 := hG.bandDeriv_injective (p := 0) (by simp) h3
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    exact Prod.ext h7 (Complex.ext h6 h4)
  have him' : 0 < (A (0, Complex.I)).2.im := by
    refine lt_of_le_of_ne him fun h => ?_
    have hcb : c * b ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hck.ne') hb.ne'
    have hk := right_ne_zero_of_mul hck.ne'
    have h1 := hreal ((A (0, Complex.I)).1 / (c * b)) ((A (0, Complex.I)).2.re / k)
    rw [mul_div_cancel₀ _ hcb, mul_div_cancel₀ _ hk] at h1
    have h2 := hAi (h1.trans (Prod.ext rfl (Complex.ext rfl (by simpa using h))) :
      A _ = A (0, Complex.I))
    simpa using congrArg (fun x : ℝ × ℂ => x.2.im) h2
  have hΨo : st.PreservesAt st Ψ 0 := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_real_prod_complex
      finrank_real_prod_complex realComplexBasis realComplexBasis stdOrientationRealComplex_eq
        stdOrientationRealComplex_eq ?_
    have h1 := hreal 1 0
    have h2 := hreal 0 1
    rw [Complex.ofReal_zero] at h1
    rw [Complex.ofReal_one] at h2
    have key : 0 < realComplexBasis.det fun i => A (realComplexBasis i) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp only [Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
        realComplexBasis_repr_two, realComplexBasis_zero, realComplexBasis_one,
        realComplexBasis_two, h1, h2]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, sub_zero, zero_mul,
        add_zero]
      exact lt_of_lt_of_eq (mul_pos (mul_pos hck hb) him') (by ring)
    exact key
  have hpos := ((hT j _).comp hΨo hTd hΨd).congr_of_eventuallyEq hTΨ
  -- the band is not negative
  have harea : HS.bandArea G (G (0, 0)) (0, 0) =
      signedArea (bandDeriv G 0 (1, 0)) (bandDeriv G 0 (0, 1)) := by
    have e : fderiv ℝ (fun r => chartAt ℂ (G (0, 0)) (G r)) (0, 0) = bandDeriv G (0, 0) := by
      rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
      simp [mfld_simps, Function.comp_def]
      rfl
    rw [HS.bandArea, e]
    rfl
  rw [IsPositiveAt, harea]
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (Isotopy.signedArea_unit_ne_zero
    (hG.bandDeriv_injective (p := 0) (by simp))).symm
  exact hpos.not_neg (hDo.comp (preservesAt_bandBox hoS hG hneg) (hDs.mdifferentiable (by simp) _)
    hB.mdifferentiableAt)

end FurtherProofs.ContactClass
