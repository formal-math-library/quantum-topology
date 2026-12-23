import Canon.Lemmas.Links2.Analysis.MorsePalais

/-!
# The Morse lemma with parameters

A smooth family of functions with non-degenerate critical points at the origin is a constant plus a
fixed quadratic form, after a change of coordinates that depends smoothly on the parameter.
-/

open Filter Set Topology
open scoped ContDiff

namespace Published2.Morse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The mean differential of a smooth family is smooth in the parameter and the point together. -/
theorem contDiff_meanFDeriv_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : X → W → G} (hF : ContDiff ℝ ∞ fun p : X × W => F p.1 p.2) :
    ContDiff ℝ ∞ fun p : X × W => Hadamard.meanFDeriv (F p.1) p.2 := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : X × W) s => fderiv ℝ (F p.1) (s • p.2)) ?_
  exact ContDiff.fderiv (n := ∞) (m := ∞) (f := fun q : (X × W) × ℝ => F q.1.1)
    (hF.comp (contDiff_fst.fst.fst.prodMk contDiff_snd)) (contDiff_snd.smul contDiff_fst.snd)
    (by simp)

/-- Near half of a symmetric isomorphism `Q` every symmetric form is half of `P Q⁻¹ P` for a
symmetric form `P` that depends smoothly on it. -/
theorem exists_symmetric_sqrt {Q : W ≃L[ℝ] (W →L[ℝ] ℝ)} (hQ : ∀ u v, Q u v = Q v u) :
    ∃ (O : Set (W →L[ℝ] W →L[ℝ] ℝ)) (R : (W →L[ℝ] W →L[ℝ] ℝ) → W →L[ℝ] W →L[ℝ] ℝ), IsOpen O ∧
      (1 / 2 : ℝ) • (Q : W →L[ℝ] W →L[ℝ] ℝ) ∈ O ∧ ContDiffOn ℝ ∞ R O ∧
      R ((1 / 2 : ℝ) • (Q : W →L[ℝ] W →L[ℝ] ℝ)) = Q ∧ ∀ T ∈ O, T.flip = T →
        (R T).flip = R T ∧ MorseLemma.halfSquare Q (R T) = T := by
  have h1 : MorseLemma.halfSquare Q (Q : W →L[ℝ] W →L[ℝ] ℝ) = (1 / 2 : ℝ) • ↑Q := by
    ext u v
    simp [MorseLemma.halfSquare_apply]
  have h2 : (Q : W →L[ℝ] W →L[ℝ] ℝ).flip = Q := by
    ext u v
    exact hQ v u
  obtain ⟨ψ, hψQ, -, hψ, -, hψs⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ
    (mem_univ (Q : W →L[ℝ] W →L[ℝ] ℝ)) (MorseLemma.contDiff_halfSquare Q).contDiffOn
    (MorseLemma.hasFDerivAt_halfSquare Q)
  have h3 : (1 / 2 : ℝ) • (Q : W →L[ℝ] W →L[ℝ] ℝ) ∈ ψ.target := by
    rw [← h1, ← hψ]
    exact ψ.map_source hψQ
  have h4 : ψ.symm ((1 / 2 : ℝ) • (Q : W →L[ℝ] W →L[ℝ] ℝ)) = Q := by
    rw [← h1, ← hψ, ψ.left_inv hψQ]
  have h5 : Continuous fun R : W →L[ℝ] W →L[ℝ] ℝ => R.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ W W ℝ).continuous
  refine ⟨ψ.target ∩ ψ.symm ⁻¹' ((fun R => R.flip) ⁻¹' ψ.source), ψ.symm,
    ψ.symm.continuousOn.isOpen_inter_preimage ψ.open_target (ψ.open_source.preimage h5),
    ⟨h3, ?_⟩, hψs.mono inter_subset_left, h4, fun T hT hT' => ?_⟩
  · show (ψ.symm _).flip ∈ ψ.source
    rwa [h4, h2]
  · have h6 : MorseLemma.halfSquare Q (ψ.symm T) = T := by rw [← hψ, ψ.right_inv hT.1]
    refine ⟨ψ.injOn hT.2 (ψ.map_target hT.1) ?_, h6⟩
    rw [ψ.right_inv hT.1, hψ, ← MorseLemma.flip_halfSquare hQ, h6, hT']

/-- **The Morse lemma with parameters.**  The functions `F x` of a smooth family have a critical
point at the origin for `x` near `x₀`, and half of the second differential of `F x₀` is an
isomorphism `Q`.  Then `F x w` is `F x 0 + Q y y` for a smooth function `y` of `x` and `w` that is
`w` to first order. -/
theorem exists_family_coordinates {F : X → W → ℝ} (hF : ContDiff ℝ ∞ fun p : X × W => F p.1 p.2)
    {x₀ : X} (h1 : ∀ᶠ x in 𝓝 x₀, fderiv ℝ (F x) 0 = 0) {Q : W ≃L[ℝ] (W →L[ℝ] ℝ)}
    (hQ : (Q : W →L[ℝ] W →L[ℝ] ℝ) = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (F x₀)) 0) :
    ∃ (U : Set (X × W)) (Y : X × W → W), IsOpen U ∧ (x₀, 0) ∈ U ∧ ContDiffOn ℝ ∞ Y U ∧
      Y (x₀, 0) = 0 ∧ HasFDerivAt Y (ContinuousLinearMap.snd ℝ X W) (x₀, 0) ∧
      ∀ p ∈ U, F p.1 p.2 = F p.1 0 + Q (Y p) (Y p) := by
  -- the family as a quadratic form with smooth coefficients
  have h2 : ContDiff ℝ ∞ fun p : X × W => Hadamard.meanFDeriv (F p.1) p.2 :=
    contDiff_meanFDeriv_family hF
  set B : X × W → W →L[ℝ] W →L[ℝ] ℝ := fun p =>
    Hadamard.meanFDeriv (Hadamard.meanFDeriv (F p.1)) p.2
  have hB : ContDiff ℝ ∞ B :=
    contDiff_meanFDeriv_family (F := fun x => Hadamard.meanFDeriv (F x)) h2
  have hFx (x : X) : ContDiff ℝ ∞ (F x) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hFB (p : X × W) (hp : fderiv ℝ (F p.1) 0 = 0) : F p.1 p.2 = F p.1 0 + B p p.2 p.2 := by
    rw [Hadamard.meanFDeriv_apply (Hadamard.contDiff_meanFDeriv (hFx p.1)),
      Hadamard.meanFDeriv_zero, hp, sub_zero, Hadamard.meanFDeriv_apply (hFx p.1)]
    ring
  have hB0 : B (x₀, 0) = Q := by
    rw [hQ]
    exact (Hadamard.meanFDeriv_zero _).trans (MorseLemma.fderiv_meanFDeriv_zero (hFx x₀))
  have hQs (u v : W) : Q u v = Q v u := by
    have := ((hFx x₀).contDiffAt (x := (0 : W))).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    have h3 (u v : W) : Q u v = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (F x₀)) 0 u v :=
      DFunLike.congr_fun (DFunLike.congr_fun hQ u) v
    rw [h3, h3, this.eq v u]
  -- its symmetric part and the root of the latter
  set T : X × W → W →L[ℝ] W →L[ℝ] ℝ := fun p => (1 / 4 : ℝ) • (B p + (B p).flip) with hT
  have hTs : ContDiff ℝ ∞ T :=
    (hB.add ((ContinuousLinearMap.flipₗᵢ ℝ W W ℝ).contDiff.comp hB)).const_smul (1 / 4 : ℝ)
  have hT0 : T (x₀, 0) = (1 / 2 : ℝ) • (Q : W →L[ℝ] W →L[ℝ] ℝ) := by
    ext u v
    simp [hT, hB0, hQs v u]
    ring
  have hTf (p : X × W) : (T p).flip = T p := by
    ext u v
    simp [hT, add_comm]
  obtain ⟨O, R, hO, hQO, hR, hRQ, hRT⟩ := exists_symmetric_sqrt hQs
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 h1
  have hP : ContDiffOn ℝ ∞ (fun p => R (T p)) (T ⁻¹' O ∩ Prod.fst ⁻¹' N) :=
    hR.comp hTs.contDiffOn fun p hp => hp.1
  have hU : IsOpen (T ⁻¹' O ∩ Prod.fst ⁻¹' N) :=
    (hO.preimage hTs.continuous).inter (hNo.preimage continuous_fst)
  have h0U : (x₀, (0 : W)) ∈ T ⁻¹' O ∩ Prod.fst ⁻¹' N := ⟨by rwa [mem_preimage, hT0], hxN⟩
  refine ⟨_, fun p => Q.symm (R (T p) p.2), hU, h0U,
    Q.symm.contDiff.comp_contDiffOn (hP.clm_apply contDiffOn_snd), by simp, ?_, fun p hp => ?_⟩
  · have h3 := ((hP.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    refine ((Q.symm : (W →L[ℝ] ℝ) →L[ℝ] W).hasFDerivAt.comp (x₀, (0 : W))
      (h3.clm_apply hasFDerivAt_snd)).congr_fderiv ?_
    have h4 : R (T (x₀, 0)) = Q := by rw [hT0, hRQ]
    ext u <;> simp [h4]
  · obtain ⟨h3, h4⟩ := hRT (T p) hp.1 (hTf p)
    have h5 := DFunLike.congr_fun (DFunLike.congr_fun h4 p.2) p.2
    have h6 := DFunLike.congr_fun (DFunLike.congr_fun h3 (Q.symm (R (T p) p.2))) p.2
    rw [MorseLemma.halfSquare_apply] at h5
    rw [hFB p (hN hp.2), Q.apply_symm_apply]
    simp [hT] at h5 h6
    linarith

end Published2.Morse
