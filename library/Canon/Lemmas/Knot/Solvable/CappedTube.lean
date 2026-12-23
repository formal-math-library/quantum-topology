/-
Thin tubes of capped knots that are the standard tube of the round circle along the cap.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tubes of capped knots

Let the knot `k` of `ℝ³` run along the circle `(cos t, sin t, 0)` where `s cos t > -η` and lie on
the side `s x < 0` where `s cos t < 0`, for a sign `s`.  For every small enough `ε` the image of
`k` in the 3-sphere has a tube that is, a little beyond the cap, the standard tube
`(t, w) ↦ (e^{it}, v) / √(1 + |v|²)`, `v = ε w / √(1 + |w|²)`, of the great circle, and whose
remaining part keeps to the side of `k`.

The discs are spanned by `N` and `k' × N`, for a field `N` that is a constant vector off the cap
and the vertical vector along it, and are then bent to those of the standard tube.

## Main results

* `Knot.SumTubes.exists_capped_tube`: the tube.
* `Knot.SumTubes.exists_staircase`, `Knot.SumTubes.exists_tube_rotate`: turning the discs of a
  tube by an angle that is a multiple of `2π` along a cap.
-/

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Knot.SumTubes

/-- The inverse stereographic projection keeps the sign of the first coordinate. -/
theorem stereoInv_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x).1 0 = 2 / (‖x‖ ^ 2 + 1) * x 0 := by
  rw [stereoInv_apply]
  simp
  ring

/-- The first coordinate of the standard tube of the great circle. -/
theorem tubeMap_apply_zero (t : ℝ) (w : ℂ) :
    (SphereTube.tubeMap 0 (t, w)).1 0 = (SphereTube.rho (t, w))⁻¹ * Real.cos t :=
  SphereTube.tubeFun_apply_zero 0 (t, w)

/-- The standard tube of the great circle misses the pole. -/
theorem tubeFun_apply_three_ne_one (p : ℝ × ℂ) : SphereTube.tubeFun 0 p 3 ≠ 1 := by
  rw [SphereTube.tubeFun_apply_three]
  intro h
  have hρ := SphereTube.rho_pos p
  have h1 : (SphereTube.twist 0 p).im = SphereTube.rho p := by
    field_simp at h
    linarith
  have h2 := SphereTube.rho_sq p
  have h3 := SphereTube.twist_re_sq_add_im_sq 0 p
  nlinarith [sq_nonneg (SphereTube.twist 0 p).re]

/-- The stereographic image of the standard tube along its core. -/
theorem stereoProj_tubeFun_zero (t : ℝ) :
    stereoProj (SphereTube.tubeFun 0 (t, 0)) = !₂[Real.cos t, Real.sin t, 0] := by
  rw [SphereTube.tubeFun_zero, stereoProj]
  ext i
  fin_cases i <;> simp

/-- The stereographic image of the standard tube on the disc over `t`, along the two axes. -/
theorem stereoProj_tubeFun_axis (t r : ℝ) :
    stereoProj (SphereTube.tubeFun 0 (t, (r : ℂ))) = (Real.sqrt (1 + r ^ 2))⁻¹ •
        !₂[Real.cos t, Real.sin t, r] ∧
      stereoProj (SphereTube.tubeFun 0 (t, (r : ℂ) * Complex.I)) =
        (Real.sqrt (1 + r ^ 2) - r)⁻¹ • !₂[Real.cos t, Real.sin t, 0] := by
  have hs : 0 < Real.sqrt (1 + r ^ 2) := by positivity
  constructor
  · ext i
    fin_cases i <;> simp [stereoProj, SphereTube.tubeFun, SphereTube.twist, SphereTube.rho]
  · have hlt : r < Real.sqrt (1 + r ^ 2) :=
      lt_of_le_of_lt (le_abs_self r) (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith))
    have h1 : 1 - (Real.sqrt (1 + r ^ 2))⁻¹ * r =
        (Real.sqrt (1 + r ^ 2) - r) / Real.sqrt (1 + r ^ 2) := by field_simp
    ext i
    fin_cases i <;>
      simp [stereoProj, SphereTube.tubeFun, SphereTube.twist, SphereTube.rho, h1] <;>
      field_simp

/-- The derivatives of the stereographic image of the standard tube along the two axes of a disc,
at the core. -/
theorem hasDerivAt_stereoProj_tubeFun_axis (t : ℝ) :
    HasDerivAt (fun r : ℝ => stereoProj (SphereTube.tubeFun 0 (t, (r : ℂ)))) !₂[0, 0, 1] 0 ∧
      HasDerivAt (fun r : ℝ => stereoProj (SphereTube.tubeFun 0 (t, (r : ℂ) * Complex.I)))
        !₂[Real.cos t, Real.sin t, 0] 0 := by
  have hsqrt : HasDerivAt (fun r : ℝ => Real.sqrt (1 + r ^ 2)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)
    simpa using h
  constructor
  · have h1 : HasDerivAt (fun r : ℝ => (Real.sqrt (1 + r ^ 2))⁻¹) 0 0 :=
      (hsqrt.inv (by norm_num)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ => (!₂[Real.cos t, Real.sin t, r] : EuclideanSpace ℝ (Fin 3)))
        !₂[0, 0, 1] 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
        (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      · ext i
        fin_cases i <;> simp
      · ext i
        fin_cases i <;> simp
    refine ((h1.smul h2).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    exact (stereoProj_tubeFun_axis t r).1
  · have h1 : HasDerivAt (fun r : ℝ => (Real.sqrt (1 + r ^ 2) - r)⁻¹) 1 0 :=
      ((hsqrt.sub (hasDerivAt_id (0 : ℝ))).inv (by norm_num)).congr_deriv (by simp)
    refine ((h1.smul_const (!₂[Real.cos t, Real.sin t, 0] :
      EuclideanSpace ℝ (Fin 3))).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    exact (stereoProj_tubeFun_axis t r).2

/-- **Tubes of capped knots.**  For a knot that is round where `s cos t > -η` and lies on the side
`s x < 0` where `s cos t < 0`, for every small `ε` there is a tube that is standard on a cap and
keeps to its side off it. -/
theorem exists_capped_tube (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {s η : ℝ}
    (hη : 0 < η)
    (hcap : ∀ t, -η < s * Real.cos t → k 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hside : ∀ t, s * Real.cos t < 0 → s * (k 0 t) 0 < 0) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ T : Tube k.toSphere,
        (∀ t (w : ℂ), -c < s * Real.cos t →
          T 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) ∧
        ∀ t (w : ℂ), s * Real.cos t < 0 → s * (T 0 (t, w)).1 0 < 0 := by
  set e := min η (1 / 2) with he
  have he0 : 0 < e := lt_min hη (by norm_num)
  have heη : e ≤ η := min_le_left _ _
  have he2 : e ≤ 1 / 2 := min_le_right _ _
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((s * Real.cos t + 2 * e / 3) / (e / 3)) with hχ
  have hχc : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ1 : ∀ t, -(e / 3) ≤ s * Real.cos t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hχ0 : ∀ t, χ t ≠ 0 → -η < s * Real.cos t := fun t ht => by
    by_contra h
    exact ht (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hχp : ∀ t, χ (t + 2 * Real.pi) = χ t := fun t => by simp [hχ]
  have hk := k.contDiff 0
  obtain ⟨v, hv2, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), 0 < v 2 ∧
      ∀ r t : ℝ, v ≠ r • deriv (k 0) t := by
    have hd : ContDiff ℝ 1 (deriv (k 0)) := (contDiff_infty_iff_deriv.1 hk).2.of_le (by norm_cast)
    have hg : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • deriv (k 0) p.2 :=
      ContDiff.smul contDiff_fst (hd.comp contDiff_snd)
    have hfin : finrank ℝ (ℝ × ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    obtain ⟨v, hv, hv2⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hfin).exists_mem_open
      (isOpen_lt continuous_const (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
        v 2)) ⟨!₂[0, 0, 1], show (0 : ℝ) < _ by simp⟩
    exact ⟨v, hv2, fun r t h => hv ⟨(r, t), h.symm⟩⟩
  set B : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - χ p.1) • NormalFrame.discMap (k 0) v p +
      χ p.1 • stereoProj (SphereTube.tubeFun 0 p) with hBdef
  have hBc : ContDiff ℝ ∞ B :=
    ((contDiff_const.sub (hχc.comp contDiff_fst)).smul
      (NormalFrame.contDiff_discMap hk v)).add
      ((hχc.comp contDiff_fst).smul (contDiff_stereoProj_comp (SphereTube.contDiff_tubeFun 0)
        tubeFun_apply_three_ne_one))
  have hBp : ∀ t z, B (t + 2 * Real.pi, z) = B (t, z) := fun t z => by
    simp only [hBdef, hχp, NormalFrame.discMap_add_two_pi (k.periodic 0),
      SphereTube.tubeFun_add_two_pi]
  have hB0 : ∀ t, B (t, 0) = k 0 t := fun t => by
    simp only [hBdef, NormalFrame.discMap_zero, stereoProj_tubeFun_zero]
    by_cases hχt : χ t = 0
    · simp [hχt]
    · rw [← hcap t (hχ0 t hχt), ← add_smul, sub_add_cancel, one_smul]
  -- the differential along the core
  have hinv : ∀ t, ∃ E : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (E : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ B (t, 0) := by
    intro t
    set D := fderiv ℝ B (t, 0) with hD
    have hDd : HasFDerivAt B D (t, 0) := ((hBc.differentiable (by simp)) _).hasFDerivAt
    have hkd : HasDerivAt (k 0) (deriv (k 0) t) t :=
      ((hk.differentiable (by simp)) t).hasDerivAt
    set a := deriv (k 0) t with ha
    set b₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1] with hb₁
    set b₂ : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t, Real.sin t, 0] with hb₂
    obtain ⟨hc1, hc2⟩ := hasDerivAt_stereoProj_tubeFun_axis t
    -- the three partial derivatives
    have hD0 : D (1, 0) = a := by
      have h := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℂ))) t hDd
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      have h' : (B ∘ fun r : ℝ => (r, (0 : ℂ))) = k 0 := funext hB0
      rw [h'] at h
      exact h.unique hkd
    have hline : ∀ (z : ℂ) (b : EuclideanSpace ℝ (Fin 3)),
        HasDerivAt (fun r : ℝ => stereoProj (SphereTube.tubeFun 0 (t, (r : ℂ) * z))) b 0 →
        D (0, z) = (1 - χ t) • (z.re • v + z.im • NormalFrame.crossRight v a) + χ t • b := by
      intro z b hb
      have hl : HasDerivAt (fun r : ℝ => (t, (r : ℂ) * z)) (0, z) 0 := by
        have := (hasDerivAt_const (0 : ℝ) t).prodMk
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z)
        simpa using this
      have h := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (t, (r : ℂ) * z)) (0 : ℝ)
        (by simpa using hDd) hl
      refine h.unique ?_
      have hdisc : HasDerivAt (fun r : ℝ => NormalFrame.discMap (k 0) v (t, (r : ℂ) * z))
          (z.re • v + z.im • NormalFrame.crossRight v a) 0 := by
        have e : (fun r : ℝ => NormalFrame.discMap (k 0) v (t, (r : ℂ) * z)) = fun r : ℝ =>
            k 0 t + r • (z.re • v + z.im • NormalFrame.crossRight v a) := by
          funext r
          simp [NormalFrame.discMap, smul_add, smul_smul, add_assoc, ha]
        rw [e]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (z.re • v + z.im • NormalFrame.crossRight v a)).const_add (k 0 t)
      exact (hdisc.const_smul (1 - χ t)).add (hb.const_smul (χ t))
    have hD1 : D (0, 1) = (1 - χ t) • v + χ t • b₁ := by
      simpa using hline 1 b₁ (by simpa using hc1)
    have hD2 : D (0, Complex.I) = (1 - χ t) • NormalFrame.crossRight v a + χ t • b₂ := by
      simpa using hline Complex.I b₂ hc2
    -- on the cap the velocity is horizontal
    have hcirc : χ t ≠ 0 → a = !₂[-Real.sin t, Real.cos t, 0] := fun hne => by
      have hev : (fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
          k 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (by fun_prop : Continuous fun t => s * Real.cos t)).mem_nhds (hχ0 t hne)] with r hr
        exact (hcap r hr).symm
      have hd : HasDerivAt (fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
          !₂[-Real.sin t, Real.cos t, 0] t := by
        have h := ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
          ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        · ext i
          fin_cases i <;> simp
        · ext i
          fin_cases i <;> simp
      exact hkd.unique (hd.congr_of_eventuallyEq hev.symm)
    set N := (1 - χ t) • v + χ t • b₁ with hN
    have hNa : ∀ r : ℝ, N ≠ r • a := by
      intro r hr
      by_cases hχt : χ t = 0
      · rw [hN, hχt] at hr
        exact hv r t (by simpa [ha] using hr)
      · have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hr
        rw [hcirc hχt] at h2
        simp [hN, hb₁] at h2
        have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
        have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
        nlinarith [lt_of_le_of_ne h0 (Ne.symm hχt)]
    have hcross : (1 - χ t) • NormalFrame.crossRight v a + χ t • b₂ =
        NormalFrame.crossRight N a := by
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      rw [map_add, map_smul, map_smul, NormalFrame.equiv_crossRight, NormalFrame.equiv_crossRight]
      simp only [hN, map_add, map_smul]
      congr 1
      by_cases hχt : χ t = 0
      · simp [hχt]
      · congr 1
        rw [hcirc hχt, cross_apply]
        ext i
        fin_cases i <;> simp [hb₁, hb₂]
    have hinj : Function.Injective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have hp' : p.1 • a + p.2.re • N + p.2.im • NormalFrame.crossRight N a = 0 := by
        have e : p = p.1 • ((1, 0) : ℝ × ℂ) + p.2.re • ((0, 1) : ℝ × ℂ) +
            p.2.im • ((0, Complex.I) : ℝ × ℂ) := by
          ext <;> simp
        change D p = 0 at hp
        rwa [e, map_add, map_add, map_smul, map_smul, map_smul, hD0, hD1, hD2, hcross] at hp
      obtain ⟨h1, h2, h3⟩ :=
        NormalFrame.eq_zero_of_combination_eq_zero (k.deriv_ne_zero 0 t) hNa hp'
      exact Prod.ext h1 (Complex.ext h2 h3)
    have hfin : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
    exact ⟨(LinearMap.linearEquivOfInjective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
      hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
  -- thin radii
  obtain ⟨δ₁, hδ₁, H1⟩ := ThinTube.exists_pos_forall_eq_imp (hBc.of_le (by norm_cast)) hBp hinv
    fun x y h => (k.injective (by rw [← hB0, ← hB0]; exact h)).2
  obtain ⟨δ₂, hδ₂, H2⟩ :=
    ThinTube.exists_pos_forall_fderiv_invertible (hBc.of_le (by norm_cast)) hBp hinv
  obtain ⟨δ₃, hδ₃, H3⟩ := ThinTube.exists_pos_forall_mem
    (Φ := fun p => (s * Real.cos p.1, s * (B p) 0))
    (((by fun_prop : Continuous fun p : ℝ × ℂ => s * Real.cos p.1)).prodMk
      (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hBc.continuous)))
    (fun t z => by simp [hBp])
    (U := {q : ℝ × ℝ | -(e / 3) < q.1} ∪ {q : ℝ × ℝ | q.2 < 0})
    ((isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_snd continuous_const))
    fun t => by
      rcases lt_or_ge (-(e / 3)) (s * Real.cos t) with h | h
      · exact Or.inl h
      · exact Or.inr (show s * (B (t, 0)) 0 < 0 by rw [hB0]; exact hside t (by linarith))
  refine ⟨e / 3, min (min δ₁ δ₂) δ₃, by positivity, by linarith, by positivity,
    fun ε hε hεδ => ?_⟩
  have hε1 : ε ≤ δ₁ := hεδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ δ₂ := hεδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ δ₃ := hεδ.trans (min_le_right _ _)
  let T : Tube k := Tube.ofThin k (fun _ => B) (fun _ => hBc) (fun _ => hBp)
    (fun i t => by obtain rfl : i = 0 := Subsingleton.elim i 0; exact hB0 t) hε
    (fun _ t z hz => H2 t z (hz.trans_le hε2))
    (fun i j x y z z' hz hz' h => ⟨Subsingleton.elim i j,
      H1 x y z z' (hz.trans_le hε1) (hz'.trans_le hε1) h⟩)
  have hball : ∀ w : ℂ, OpenPartialHomeomorph.univBall (0 : ℂ) ε w =
      (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w := fun w => by
    rw [OpenPartialHomeomorph.univBall, dif_pos hε]
    simp [OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.unitBallBall,
      div_eq_mul_inv, mul_assoc]
  have hT : ∀ t w, T.toSphere 0 (t, w) = stereoInv (B (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) :=
    fun t w => by rw [← hball]; rfl
  have hstd : ∀ t w, -(e / 3) ≤ s * Real.cos t →
      T.toSphere 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w) := by
    intro t w ht
    rw [hT]
    refine Subtype.ext ?_
    simp only [hBdef, hχ1 t ht, sub_self, zero_smul, one_smul, zero_add]
    exact stereoInv_stereoProj (SphereTube.norm_tubeFun 0 _) (tubeFun_apply_three_ne_one _)
  refine ⟨T.toSphere, fun t w ht => hstd t w ht.le, fun t w ht => ?_⟩
  rcases le_or_gt (-(e / 3)) (s * Real.cos t) with h | h
  · rw [hstd t w h, tubeMap_apply_zero]
    have := mul_neg_of_pos_of_neg
      (inv_pos.2 (SphereTube.rho_pos (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w))) ht
    linarith
  · have hw : ‖(ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w‖ < δ₃ := by
      rw [← hball]
      exact (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε w)).trans_le hε3
    have h3 : s * (B (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) 0 < 0 := by
      rcases H3 t _ hw with h' | h'
      · have h'' : -(e / 3) < s * Real.cos t := h'
        linarith
      · exact h'
    rw [hT, stereoInv_apply_zero]
    have hpos : (0 : ℝ) <
        2 / (‖B (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)‖ ^ 2 + 1) := by positivity
    have := mul_neg_of_pos_of_neg hpos h3
    linarith

/-- A smooth angle that increases by `2π` in each period and is a multiple of `2π` where
`cos t ≥ -e`. -/
theorem exists_staircase {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 4) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, -e ≤ Real.cos t → Complex.exp (θ t * Complex.I) = 1 := by
  set z : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hz
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((Real.cos t + 2 * e) / e) with hχ
  have hzc : ContDiff ℝ ∞ z :=
    (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hzp : ∀ t, z (t + 2 * Real.pi) = z t := fun t => by
    simp only [hz]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hχc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hprod : ContDiff ℝ ∞ fun t => χ t * (Complex.log (z t)).im := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : z t ∈ Complex.slitPlane
    · exact hχc.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp t
        (((Complex.contDiffAt_log ht).restrict_scalars ℝ).comp t hzc.contDiffAt))
    · have hcos : Real.cos t < -(2 * e) := by
        rw [Complex.mem_slitPlane_iff] at ht
        simp only [hz, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, not_or,
          not_lt, not_not] at ht
        have := Real.sin_sq_add_cos_sq t
        rw [ht.2] at this
        nlinarith [ht.1]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds hcos] with r hr
      have h0 : χ r = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [show Real.cos r < -(2 * e) from hr]) he.le)
      rw [h0, zero_mul]
  refine ⟨fun t => t - χ t * (Complex.log (z t)).im, contDiff_id.sub hprod, fun t => ?_,
    fun t ht => ?_⟩
  · show t + 2 * Real.pi - χ (t + 2 * Real.pi) * (Complex.log (z (t + 2 * Real.pi))).im = _
    rw [hzp, show χ (t + 2 * Real.pi) = χ t by simp [hχ]]
    ring
  · have h1 : χ t = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ he]; linarith)
    simp only [h1, one_mul, Complex.log_im]
    push_cast
    rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    have h := Complex.norm_mul_exp_arg_mul_I (z t)
    rwa [show ‖z t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, Complex.ofReal_one, one_mul,
      eq_comm] at h

/-- Turning each disc of a tube by an angle that changes by a multiple of `2π` over a period gives
a tube of the same link. -/
theorem exists_tube_rotate {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℤ)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + m * (2 * Real.pi)) :
    ∃ T' : Tube L, ∀ i t w, T' i (t, w) = T i (t, Complex.exp (φ t * Complex.I) * w) := by
  let g : (ℝ → ℝ) → ℝ × ℂ → ℝ × ℂ := fun φ p => (p.1, Complex.exp (φ p.1 * Complex.I) * p.2)
  have hg : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (g φ) := fun φ hφ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk (((Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
      ((Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_fst)).mul contDiff_const)).mul
      contDiff_snd)).contMDiff
  have hinv : g (fun t => -φ t) ∘ g φ = id := funext fun p => by
    obtain ⟨t, w⟩ := p
    simp only [g, Function.comp_apply, id, ← mul_assoc, ← Complex.exp_add]
    push_cast
    rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  have hd : ∀ p, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (g φ) p) := fun p => by
    have hcomp := mfderiv_comp p
      ((((hg _ hφ.neg).mdifferentiable (by simp)) (g φ p)) :
        MDifferentiableAt _ _ (g fun t => -φ t) (g φ p))
      (((hg _ hφ).mdifferentiable (by simp)) p)
    rw [hinv, mfderiv_id] at hcomp
    intro v₁ v₂ hv
    exact (congrArg (fun A => A v₁) hcomp).trans
      ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (g fun t => -φ t)
        (g φ p)) hv).trans (congrArg (fun A => A v₂) hcomp).symm)
  refine ⟨{ toFun := fun i p => T i (g φ p)
            contMDiff' := fun i => (T.contMDiff i).comp (hg φ hφ)
            periodic' := fun i t w => ?_
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j x y w w' h => ?_
            core' := fun i t => ?_ }, fun i t w => rfl⟩
  · show T i (t + 2 * Real.pi, _) = T i (t, _)
    rw [T.periodic, hper]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ g φ) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (g φ p)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (g φ) p) :=
      mfderiv_comp p ((T.contMDiff i).mdifferentiable (by simp) _)
        ((hg φ hφ).mdifferentiable (by simp) p)
    intro v₁ v₂ hv
    change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ g φ) p v₁ =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ g φ) p v₂ at hv
    rw [hcomp] at hv
    exact hd p (T.mfderiv_injective i _ hv)
  · change T i (g φ (x, w)) = T j (g φ (y, w')) at h
    obtain ⟨hij, hw, k, hk⟩ := T.injective h
    subst hij
    refine ⟨rfl, ?_, k, hk⟩
    have hp : Function.Periodic (fun t => Complex.exp (φ t * Complex.I)) (2 * Real.pi) :=
      fun t => by
        simp only [hper]
        push_cast
        rw [add_mul, Complex.exp_add, mul_assoc (m : ℂ), Complex.exp_int_mul_two_pi_mul_I,
          mul_one]
    have he : Complex.exp (φ x * Complex.I) = Complex.exp (φ y * Complex.I) := by
      have := hp.int_mul k y
      rwa [show y + k * (2 * Real.pi) = x by linarith] at this
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (he ▸ hw)
  · show T i (t, Complex.exp (φ t * Complex.I) * 0) = L i t
    rw [mul_zero, T.core]

end Knot.SumTubes
