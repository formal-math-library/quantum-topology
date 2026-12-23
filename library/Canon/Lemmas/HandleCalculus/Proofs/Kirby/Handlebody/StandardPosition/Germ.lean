/-
Balls of the 3-sphere around the centre of a disc.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Germs of discs in the 3-sphere

A disc of the 3-sphere that is immersed at its centre is, near the centre, the horizontal plane of
a parametrised ball: a small circle about the centre is the unit circle of this plane.

## Main results

* `HandleCalculus.exists_discGerm`: the ball.
-/

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The 3-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism of the sphere that moves a given point off the pole of the projection. -/
private theorem exists_diffeomorph_ne_spherePole (x : S3) :
    ∃ A : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, A x ≠ Knot.spherePole := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  by_cases h : x = Knot.spherePole
  · refine ⟨{ toEquiv := Equiv.neg S3
              contMDiff_toFun := contMDiff_neg_sphere
              contMDiff_invFun := contMDiff_neg_sphere }, fun h' => ?_⟩
    have h'' : (-x : S3) = Knot.spherePole := h'
    rw [h] at h''
    have h3 : -(Knot.spherePole : EuclideanSpace ℝ (Fin 4)) = Knot.spherePole :=
      congrArg Subtype.val h''
    have h4 : ‖(Knot.spherePole : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 Knot.spherePole.2
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · norm_num at h3
    · simp [h3] at h4
  · exact ⟨Diffeomorph.refl (𝓡 3) S3 ∞, h⟩

/-- **Germ of a disc.** A disc that is immersed at its centre meets an open set around the centre
in the horizontal plane of a ball in the set, a small circle of the disc being the unit circle of
the plane. -/
theorem exists_discGerm {Δ : ℂ → S3} (hΔ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ Δ)
    (himm : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ 0)) {V : Set S3} (hV : IsOpen V)
    (h0 : Δ 0 ∈ V) :
    ∃ (φ : E3 → S3) (r : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧ range φ ⊆ V ∧
      0 < r ∧ r ≤ 1 ∧
      ∀ t : ℝ, φ !₂[Real.cos t, Real.sin t, 0] = Δ (r • Complex.exp (t * Complex.I)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA⟩ := exists_diffeomorph_ne_spherePole (Δ 0)
  -- a disc about the centre that misses the pole
  have hW : IsOpen {z : ℂ | A (Δ z) ≠ Knot.spherePole} :=
    isOpen_ne.preimage (A.continuous.comp hΔ.continuous)
  obtain ⟨b, hb, hbW⟩ := isOpen_iff.1 hW 0 hA
  let L : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hL : ∀ w : E2, L w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := fun w => by
    rw [← L.symm.apply_symm_apply w]
    generalize L.symm.symm w = z
    apply Complex.ext <;> simp [L]
  set c : ℝ := min b 1 with hcdef
  have hc : 0 < c := lt_min hb one_pos
  set k : E2 → ℂ := fun w => c • Knot.radialShrink 1 (L w) with hk
  have hks : ContDiff ℝ ∞ k :=
    (Knot.contDiff_radialShrink (g := fun _ : E2 => (1 : ℝ)) contDiff_const
      L.toContinuousLinearEquiv.contDiff fun _ => zero_le_one).const_smul c
  have hk0 : k 0 = 0 := by simp [hk, Knot.radialShrink]
  have hkW : ∀ w, A (Δ (k w)) ≠ Knot.spherePole := fun w => hbW (by
    rw [mem_ball_zero_iff, hk, norm_smul_of_nonneg hc.le]
    have h1 : ‖Knot.radialShrink 1 (L w)‖ < 1 := by
      have h2 := Knot.mul_normSq_radialShrink_lt zero_le_one (L w)
      rw [one_mul, Complex.normSq_eq_norm_sq] at h2
      nlinarith [norm_nonneg (Knot.radialShrink 1 (L w))]
    calc c * ‖Knot.radialShrink 1 (L w)‖ < c * 1 := by gcongr
      _ ≤ b := (mul_one c).trans_le (min_le_left _ _))
  -- the disc read in space
  set f₀ : E2 → E3 := fun w => Knot.stereoProj (A (Δ (k w)) : EuclideanSpace ℝ (Fin 4)) with hf₀
  have hf₀s : ContDiff ℝ ∞ f₀ := contMDiff_iff_contDiff.1
    (Knot.contMDiffOn_stereoProj_coe.comp_contMDiff
      (A.contMDiff.comp (hΔ.comp hks.contMDiff)) hkW)
  have hback : Knot.stereoInv ∘ f₀ = A ∘ Δ ∘ k :=
    funext fun w => Knot.stereoInv_stereoProj_of_ne_spherePole (hkW w)
  have hkd : Injective (fderiv ℝ k 0) := by
    have h1 : HasFDerivAt (fun w : E2 => Knot.radialShrink 1 (L w))
        ((fderiv ℝ (Knot.radialShrink 1) 0).comp (L.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)) 0 := by
      have hd : DifferentiableAt ℝ (Knot.radialShrink 1) (L 0) :=
        (Knot.contDiff_radialShrink (g := fun _ : ℂ => (1 : ℝ)) contDiff_const contDiff_id
          fun _ => zero_le_one).differentiable (by simp) _
      have h := hd.hasFDerivAt.comp (0 : E2) L.toContinuousLinearEquiv.hasFDerivAt
      rwa [map_zero] at h
    rw [(show HasFDerivAt k _ 0 from h1.const_smul c).fderiv]
    intro u v e
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply] at e
    exact L.injective (Knot.fderiv_radialShrink_injective zero_le_one 0
      (smul_right_injective ℂ hc.ne' e))
  have hf₀d : Injective (fderiv ℝ f₀ 0) := by
    have hlhs : Injective (mfderiv (𝓡 2) (𝓡 3) (A ∘ Δ ∘ k) 0) := by
      have hkm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) k 0 :=
        hks.contMDiff.mdifferentiableAt (by simp)
      rw [mfderiv_comp (I' := 𝓡 3) (0 : E2) (A.contMDiff.mdifferentiableAt (by simp))
          ((hΔ.comp hks.contMDiff).mdifferentiableAt (by simp)),
        mfderiv_comp (0 : E2) (hΔ.mdifferentiableAt (by simp)) hkm, mfderiv_eq_fderiv]
      have hΔk : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ (k 0)) := by rwa [hk0]
      intro u v e
      exact hkd (hΔk ((A.mfderivToContinuousLinearEquiv (by simp) _).injective e))
    have hc' := mfderiv_comp (I' := 𝓡 3) (0 : E2)
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hf₀s.contMDiff.mdifferentiableAt (by simp))
    rw [hback, mfderiv_eq_fderiv] at hc'
    intro u v e
    apply hlhs
    rw [hc']
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (f₀ 0)) e
  -- a small disc on which the map is injective and immersive
  obtain ⟨O, hO, hCO, hinjO, hbij, -⟩ := Canon.DiscThickening.exists_isOpen_injOn_thicken hf₀s
    (isCompact_singleton (x := (0 : E2))) (injOn_singleton _ _)
    (fun w hw => by rwa [mem_singleton_iff.1 hw]) isOpen_univ (mapsTo_univ _ _)
  let U : TopologicalSpace.Opens E3 :=
    ⟨(fun x => A.symm (Knot.stereoInv x)) ⁻¹' V,
      hV.preimage (A.symm.continuous.comp Knot.contMDiff_stereoInv.continuous)⟩
  have hU0 : f₀ 0 ∈ (U : Set E3) := by
    show A.symm (Knot.stereoInv (f₀ 0)) ∈ V
    rw [show Knot.stereoInv (f₀ 0) = A (Δ (k 0)) from congrFun hback 0, A.symm_apply_apply, hk0]
    exact h0
  have hN : IsOpen {w : E2 | (w, (0 : ℝ)) ∈ O ∧ f₀ w ∈ (U : Set E3)} :=
    (hO.preimage (continuous_id.prodMk continuous_const)).inter
      (U.isOpen.preimage hf₀s.continuous)
  obtain ⟨δ, hδ, hδN⟩ := isOpen_iff.1 hN 0 ⟨hCO ⟨rfl, rfl⟩, hU0⟩
  set η : ℝ := min (δ / 2) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hmem : ∀ w ∈ closedBall (0 : E2) 1, (η • w, (0 : ℝ)) ∈ O ∧ f₀ (η • w) ∈ (U : Set E3) := by
    intro w hw
    refine hδN ?_
    rw [mem_ball_zero_iff, norm_smul_of_nonneg hη.le]
    calc η * ‖w‖ ≤ η * 1 := by gcongr; simpa using hw
      _ ≤ δ / 2 := (mul_one η).trans_le (min_le_left _ _)
      _ < δ := half_lt_self hδ
  set f : E2 → E3 := fun w => f₀ (η • w) with hf
  have hfs : ContDiff ℝ ∞ f := hf₀s.comp (contDiff_id.const_smul η)
  have hfinj : InjOn f (closedBall 0 1) := fun u hu v hv e => by
    have := hinjO (hmem u hu).1 (hmem v hv).1 (by simpa [Canon.DiscThickening.thicken, hf] using e)
    exact smul_right_injective E2 hη.ne' (congrArg Prod.fst this)
  have hfimm : ∀ w ∈ closedBall (0 : E2) 1, Injective (fderiv ℝ f w) := fun w hw => by
    have h1 : HasFDerivAt f ((fderiv ℝ f₀ (η • w)).comp (η • ContinuousLinearMap.id ℝ E2)) w :=
      (hf₀s.differentiable (by simp) _).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_smul η)
    rw [h1.fderiv]
    intro u v e
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_id', id_eq] at e
    have h2 := fun x => Canon.DiscThickening.fderiv_thicken hf₀s (η • w) x 0
    simp only [zero_smul, add_zero] at h2
    rw [← h2, ← h2] at e
    exact smul_right_injective E2 hη.ne' (congrArg Prod.fst ((hbij _ (hmem w hw).1).1 e))
  obtain ⟨φ₀, hφ₀, hflat⟩ :=
    Canon.DiscThickening.exists_isPositiveEmbedding (U := U) hfs hfinj hfimm
      fun w hw => (hmem w hw).2
  -- the ball in the sphere
  set φ : E3 → S3 := fun x => A.symm (Knot.stereoInv (φ₀ x).1) with hφ
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ :=
    A.symm.contMDiff.comp (Knot.contMDiff_stereoInv.comp (contMDiff_subtype_val.comp hφ₀.2.1))
  refine ⟨φ, c * (√(1 + 1 * Complex.normSq ((η * (√2)⁻¹ : ℝ) : ℂ)))⁻¹ * (η * (√2)⁻¹),
    fun x => ?_, fun x y e => hφ₀.1.injective (Subtype.ext ?_), ?_,
    mul_pos (mul_pos hc (inv_pos.2 (Real.sqrt_pos.2 (by
      nlinarith [Complex.normSq_nonneg ((η * (√2)⁻¹ : ℝ) : ℂ)])))) (by positivity), ?_,
    fun t => ?_⟩
  · have hd : Injective (mfderiv (𝓡 3) (𝓡 3) φ x) := by
      have e1 : φ = ⇑A.symm ∘ Knot.stereoInv ∘ (Subtype.val : U → E3) ∘ φ₀ := rfl
      have m1 : MDifferentiableAt (𝓡 3) (𝓡 3) ((Subtype.val : U → E3) ∘ φ₀) x :=
        (contMDiff_subtype_val.comp hφ₀.2.1).mdifferentiableAt (n := ∞) (by simp)
      rw [e1, mfderiv_comp (I' := 𝓡 3) x (A.symm.contMDiff.mdifferentiableAt (by simp))
          ((Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)).comp x m1),
        mfderiv_comp (I' := 𝓡 3) x (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)) m1,
        mfderiv_comp (I' := 𝓡 3) x (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
          (hφ₀.2.1.mdifferentiableAt (by simp)), Canon.mfderiv_opens_val]
      exact ((A.symm.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
        ((Knot.mfderiv_stereoInv_injective _).comp
          (injective_id.comp (hφ₀.bijective_mfderiv x).1))
    let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) φ x
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Eventually.of_forall fun y => hφs y)
      ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := D.toLinearMap)).1 hd⟩
  · have h := congrArg (fun p : S3 => Knot.stereoProj (p : EuclideanSpace ℝ (Fin 4)))
      (A.symm.injective e)
    simpa [Knot.stereoProj_stereoInv] using h
  · rintro _ ⟨x, rfl⟩
    exact (φ₀ x).2
  · have hs2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp [Real.one_le_sqrt])
    have hs : (√(1 + 1 * Complex.normSq ((η * (√2)⁻¹ : ℝ) : ℂ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by
        nlinarith [Complex.normSq_nonneg ((η * (√2)⁻¹ : ℝ) : ℂ)]))
    exact mul_le_one₀ (mul_le_one₀ (min_le_right _ _) (by positivity) hs) (by positivity)
      (mul_le_one₀ (min_le_right _ _) (by positivity) hs2)
  · show A.symm (Knot.stereoInv (φ₀ _ : E3)) = _
    rw [hflat _ (by simp), hf]
    have hv : (OpenPartialHomeomorph.univUnitBall !₂[Real.cos t, Real.sin t] : E2) =
        (√2)⁻¹ • !₂[Real.cos t, Real.sin t] := by
      rw [OpenPartialHomeomorph.univUnitBall_apply]
      congr 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Real.cos_sq_add_sin_sq]
      norm_num
    have he : L !₂[Real.cos t, Real.sin t] = Complex.exp (t * Complex.I) := by
      rw [hL, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    show A.symm (Knot.stereoInv (f₀ (η • OpenPartialHomeomorph.univUnitBall
      !₂[!₂[Real.cos t, Real.sin t, 0] 0, !₂[Real.cos t, Real.sin t, 0] 1]))) = _
    rw [show !₂[!₂[Real.cos t, Real.sin t, (0 : ℝ)] 0, !₂[Real.cos t, Real.sin t, (0 : ℝ)] 1] =
        !₂[Real.cos t, Real.sin t] by simp, hv, smul_smul,
      show Knot.stereoInv (f₀ _) = A (Δ (k _)) from congrFun hback _, A.symm_apply_apply]
    congr 1
    have hn : Complex.normSq ((η * (√2)⁻¹) • Complex.exp (t * Complex.I)) =
        Complex.normSq ((η * (√2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
    simp only [hk, map_smul, he, Knot.radialShrink, hn, smul_smul]

end HandleCalculus

end
