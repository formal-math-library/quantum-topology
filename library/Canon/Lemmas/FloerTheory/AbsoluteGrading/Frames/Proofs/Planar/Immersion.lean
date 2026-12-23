/-
The opened map of the upper sheet is regular.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Planar.Sheet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Regularity of the opened map

The opened map of the upper sheet is smooth at the sheet, its circles included, and its
differential kills no nonzero vector along the surface.

## Main results

* `FloerTheory.AbsoluteGrading.Planar.contDiffAt_upperMap`: it is smooth.
* `FloerTheory.AbsoluteGrading.Planar.eq_zero_of_fderiv_upperMap`: it is an immersion of the sheet.
-/

open Set Real Canon Canon.HandlebodyProfile Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading.Planar

variable {g : ℕ} {p v : EuclideanSpace ℝ (Fin 3)}

/-- The height is smooth. -/
theorem contDiffAt_height : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt

/-- Near the middle the map is the plane coordinate. -/
theorem upperMap_eventuallyEq_of_eq_zero (hq : planeCoord p = 0) :
    upperMap g =ᶠ[𝓝 p] planeCoord := by
  have hn : ∀ᶠ x in 𝓝 p, ‖planeCoord x‖ < 1 :=
    (planeCoord.continuous.norm.continuousAt).eventually_lt continuousAt_const (by simp [hq])
  refine hn.mono fun x hx => ?_
  have hR := two_le_outerRadius g
  have hf : 1 / 2 ≤ factor g none x := by
    rw [factor_none, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (planeCoord x)]
  rw [upperMap_of_half_le hf, innerMap_of_forall fun i => ?_]
  have := (norm_holeCentre i).2.1
  have := norm_sub_norm_le (holeCentre i) (planeCoord x)
  rw [norm_sub_rev] at this
  rw [factor_some, Complex.normSq_eq_norm_sq]
  nlinarith

/-- Off the middle the outer factor is below the squared radius. -/
theorem factor_none_lt (hq : planeCoord p ≠ 0) : factor g none p < outerRadius g ^ 2 := by
  rw [factor_none]
  linarith [Complex.normSq_pos.2 hq]

/-- **The opened map is smooth** at the sheet. -/
theorem contDiffAt_upperMap (h : rounded g p = 0) (hp : 0 ≤ p 2) :
    ContDiffAt ℝ ∞ (upperMap g) p := by
  by_cases hq : planeCoord p = 0
  · exact planeCoord.contDiff.contDiffAt.congr_of_eventuallyEq
      (upperMap_eventuallyEq_of_eq_zero hq)
  have hF : ∀ k, ContDiffAt ℝ ∞ (fun x => (factor g k x, x 2)) p := fun k =>
    (contDiff_factor g k).contDiffAt.prodMk contDiffAt_height
  have hi : ContDiffAt ℝ ∞ (innerMap g) p :=
    planeCoord.contDiff.contDiffAt.add (ContDiffAt.sum fun i _ =>
      ((ContDiffAt.comp p (f := fun x => (factor g (some i) x, x 2))
        (contDiffAt_holeScale (factor_nonneg_of_rounded h (some i)) hp) (hF _)).sub
          contDiffAt_const).smul (planeCoord.contDiff.contDiffAt.sub contDiffAt_const))
  exact (ContDiffAt.comp p (f := fun x => (factor g none x, x 2))
    (contDiffAt_rimScale (by linarith [sqrt_edge_pos]) (factor_none_lt hq)) (hF none)).smul hi

/-- The line through `p` along `v`. -/
theorem hasDerivAt_line (p v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p

/-- A function along the line. -/
theorem hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) → F} (hu : DifferentiableAt ℝ u p) :
    HasDerivAt (fun t : ℝ => u (p + t • v)) (fderiv ℝ u p v) 0 :=
  HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • v) 0
    (by simpa using hu.hasFDerivAt) (hasDerivAt_line p v)

/-- The plane coordinate along the line. -/
theorem hasDerivAt_planeCoord_line (c : ℂ) :
    HasDerivAt (fun t : ℝ => planeCoord (p + t • v) - c) (planeCoord v) 0 := by
  have h := hasDerivAt_comp_line (u := ⇑planeCoord) (p := p) (v := v)
    planeCoord.differentiableAt
  rw [planeCoord.fderiv] at h
  exact h.sub_const c

/-- A squared distance along the line, when it moves radially. -/
theorem hasDerivAt_normSq_line {c : ℂ} {a : ℝ}
    (hw : planeCoord v = a • (planeCoord p - c)) :
    HasDerivAt (fun t : ℝ => Complex.normSq (planeCoord (p + t • v) - c))
      (2 * a * Complex.normSq (planeCoord p - c)) 0 := by
  have h := hasDerivAt_planeCoord_line (p := p) (v := v) c
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  refine ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp [Complex.normSq_apply])
  simp [hw, Complex.normSq_apply]
  ring

/-- A factor of two variables along the line. -/
theorem hasDerivAt_scale_line {s : ℝ → ℝ → ℝ} {k : Option (Fin g)} {su sv df : ℝ}
    (hs : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => s x.1 x.2) (factor g k p, p 2))
    (hu : HasDerivAt (s · (p 2)) su (factor g k p)) (hv : HasDerivAt (s (factor g k p) ·) sv (p 2))
    (hdf : HasDerivAt (fun t : ℝ => factor g k (p + t • v)) df 0) :
    HasDerivAt (fun t : ℝ => s (factor g k (p + t • v)) ((p + t • v) 2))
      (df * su + v 2 * sv) 0 := by
  have hh : HasDerivAt (fun t : ℝ => (p + t • v) 2) (v 2) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_line p v)
  have hd := hs.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [← fderiv_apply_eq hd hu hv]
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (factor g k (p + t • v), (p + t • v) 2)) 0
    (by simpa using hd.hasFDerivAt) (HasDerivAt.prodMk hdf hh)

/-- A vector with no shadow and no rise is zero. -/
theorem eq_zero_of_coords (hw : planeCoord v = 0) (hh : v 2 = 0) : v = 0 := by
  rw [planeCoord_apply, Complex.ext_iff] at hw
  ext k
  fin_cases k
  exacts [hw.1, hw.2, hh]

/-- **Along the surface in one collar a radial map is regular.** -/
theorem eq_zero_of_collar (hker : fderiv ℝ (rounded g) p v = 0)
    (hzero : fderiv ℝ (upperMap g) p v = 0) (hd : DifferentiableAt ℝ (upperMap g) p)
    {k : Option (Fin g)} (hk : factor g k p < 1 / 2) {c : ℂ} {κ t su sv ρu ρv : ℝ}
    {s : ℝ → ℝ → ℝ} (ht : Complex.normSq (planeCoord p - c) = t) (ht0 : 0 < t) (hκ : κ ≠ 0)
    (hf : ∀ x, factor g k x = κ / 2 * (Complex.normSq (planeCoord x - c) - t) + factor g k p)
    (hmap : upperMap g =ᶠ[𝓝 p]
      fun x => c + s (factor g k x) (x 2) • (planeCoord x - c))
    (hs : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => s x.1 x.2) (factor g k p, p 2))
    (hu : HasDerivAt (s · (p 2)) su (factor g k p)) (hv : HasDerivAt (s (factor g k p) ·) sv (p 2))
    (hs0 : s (factor g k p) (p 2) ≠ 0)
    (hρu : ρu = √t * (s (factor g k p) (p 2) / (κ * t) + su)) (hρv : ρv = √t * sv)
    (hne : 2 * p 2 * ρu + 2 * deriv bump (1 - 2 * factor g k p) * ρv ≠ 0) (hv0 : ρv ≠ 0) :
    v = 0 := by
  have hfd : DifferentiableAt ℝ (factor g k) p :=
    (contDiff_factor g k).differentiable (by simp) p
  have hF := hasDerivAt_comp_line (v := v) hfd
  set df := fderiv ℝ (factor g k) p v
  -- the image moves radially
  have hS := hasDerivAt_scale_line hs hu hv hF
  have hU : HasDerivAt (fun r : ℝ => upperMap g (p + r • v))
      (s (factor g k p) (p 2) • planeCoord v + (df * su + v 2 * sv) • (planeCoord p - c)) 0 := by
    have := (hS.fun_smul (hasDerivAt_planeCoord_line (p := p) (v := v) c)).const_add c
    simp only [zero_smul, add_zero] at this
    refine this.congr_of_eventuallyEq ?_
    have hc : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
      simpa using (hasDerivAt_line p v).continuousAt.tendsto
    exact hmap.comp_tendsto hc
  have hz := hU.unique (hasDerivAt_comp_line hd)
  rw [hzero] at hz
  set a := -((df * su + v 2 * sv) / s (factor g k p) (p 2))
  have hw : planeCoord v = a • (planeCoord p - c) := by
    rw [eq_neg_of_add_eq_zero_left hz |> (eq_inv_smul_iff₀ hs0).2, smul_neg, smul_smul, ← neg_smul]
    congr 1
    simp only [a]
    field_simp
  -- the factor and the profile along it
  have hdf : df = κ * a * t := by
    refine hF.unique ?_
    have := (((hasDerivAt_normSq_line hw).sub_const t).const_mul (κ / 2)).add_const (factor g k p)
    rw [ht] at this
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => hf _)
  have hsurf : 2 * deriv bump (1 - 2 * factor g k p) * df = 2 * p 2 * v 2 := by
    have hR := hasDerivAt_comp_line (v := v) ((contDiff_rounded g).differentiable (by simp) p)
    rw [hker] at hR
    have hh : HasDerivAt (fun r : ℝ => (p + r • v) 2) (v 2) 0 :=
      (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (hasDerivAt_line p v)
    have hb : HasDerivAt (fun r : ℝ => edge - bump (1 - 2 * factor g k (p + r • v)) -
        ((p + r • v) 2) ^ 2) (2 * deriv bump (1 - 2 * factor g k p) * df - 2 * p 2 * v 2) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => bump (1 - 2 * factor g k (p + r • v)))
          (deriv bump (1 - 2 * factor g k p) * -(2 * df)) 0 :=
        HasDerivAt.comp (h₂ := bump) (0 : ℝ)
          (by simpa using ((contDiff_bump.differentiable (by simp)) _).hasDerivAt)
          ((hF.const_mul 2).const_sub 1)
      refine ((h1.const_sub edge).fun_sub (hh.fun_pow 2)).congr_deriv ?_
      simp
      ring
    have hnear : ∀ᶠ r : ℝ in 𝓝 0, factor g k (p + r • v) < 1 / 2 :=
      hF.continuousAt.eventually_lt continuousAt_const (by simpa using hk)
    have := (hb.congr_of_eventuallyEq (hnear.mono fun r hr => by
      simp [rounded, profile_eq_of_factor_lt hr])).unique hR
    linarith
  obtain ⟨-, hdh, ha⟩ := eq_zero_of_radial (s := s (factor g k p) (p 2)) ht0 hκ
    (by simp only [a]; field_simp; ring) hdf hρu hρv hsurf hne hv0
  exact eq_zero_of_coords (by rw [hw, ha, zero_smul]) hdh

/-- A factor that is one from a value on has zero partial derivatives there. -/
theorem partials_eq_zero {s : ℝ → ℝ → ℝ} {f h su sv b : ℝ} (hb : f < b)
    (h1 : ∀ x y, f ≤ x → x < b → s x y = 1) (hu : HasDerivAt (s · h) su f)
    (hv : HasDerivAt (s f ·) sv h) : su = 0 ∧ sv = 0 := by
  refine ⟨(uniqueDiffWithinAt_Ici f).eq_deriv _ hu.hasDerivWithinAt
    ((hasDerivWithinAt_const f (Ici f) (1 : ℝ)).congr_of_eventuallyEq ?_ (h1 f h le_rfl hb)),
    hv.unique ((hasDerivAt_const h (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => h1 f y le_rfl hb))⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with x hx hx'
    using h1 x h hx hx'

/-- **The opened map is an immersion** of the upper sheet. -/
theorem eq_zero_of_fderiv_upperMap (h : rounded g p = 0) (hp : 0 ≤ p 2)
    (hker : fderiv ℝ (rounded g) p v = 0) (hzero : fderiv ℝ (upperMap g) p v = 0) : v = 0 := by
  have hd := (contDiffAt_upperMap h hp).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hR := two_le_outerRadius g
  by_cases hsmall : ∃ k, factor g k p < 1 / 2
  · obtain ⟨k, hk⟩ := hsmall
    have hf := factor_nonneg_of_rounded h k
    have hnhd : ∀ᶠ x in 𝓝 p, factor g k x < 1 / 2 :=
      (contDiff_factor g k).continuous.continuousAt.eventually_lt continuousAt_const hk
    have hb : 0 < deriv bump (1 - 2 * factor g k p) := deriv_bump_pos (by linarith)
    cases k with
    | none =>
      have hlt : factor g none p < outerRadius g ^ 2 := by nlinarith
      obtain ⟨su, sv, ρu, ρv, hu, hv, h1, h2, h3, e1, e2⟩ := exists_hasDerivAt_rimScale
        (R := outerRadius g) (by linarith) hf hlt (show -√edge < p 2 by linarith [sqrt_edge_pos])
      refine eq_zero_of_collar (c := 0) (κ := -2) (t := outerRadius g ^ 2 - factor g none p)
        (s := rimScale (outerRadius g)) hker hzero hd hk ?_ (by linarith) (by norm_num)
        (fun x => ?_) (hnhd.mono fun x hx => by simp [upperMap_of_rim hx])
        (contDiffAt_rimScale (by linarith [sqrt_edge_pos]) hlt) hu hv ?_ e1 e2 ?_ (h3 hk).ne
      · rw [sub_zero, factor_none]; ring
      · rw [sub_zero, factor_none]; ring
      · exact (div_pos (rimRadius_pos (by linarith) hlt) (sqrt_pos.2 (by linarith))).ne'
      · nlinarith [mul_neg_of_pos_of_neg hb (h3 hk), mul_nonpos_of_nonneg_of_nonpos hp h1.le]
    | some i =>
      obtain ⟨su, sv, ρu, ρv, hu, hv, h1, h2, h3, e1, e2⟩ := exists_hasDerivAt_holeScale hf hp
      refine eq_zero_of_collar (c := holeCentre i) (κ := 2) (t := 1 + factor g (some i) p)
        (s := holeScale) hker hzero hd hk ?_ (by linarith) two_ne_zero
        (fun x => ?_) (hnhd.mono fun x hx => by
          rw [upperMap_of_half_le (half_le_factor hx (by simp)), innerMap_of_hole hx])
        (contDiffAt_holeScale hf hp) hu hv ?_ e1 e2 ?_ (h3 hk).ne'
      · rw [factor_some]; ring
      · rw [factor_some i x]; ring
      · exact (div_pos (holeRadius_pos hf hp) (sqrt_pos.2 (by linarith))).ne'
      · nlinarith [mul_pos hb (h3 hk), mul_nonneg hp h1.le]
  push Not at hsmall
  have hh0 : p 2 ≠ 0 := fun e => by
    rw [rounded, profile_eq_edge hsmall, e] at h
    linarith [edge_pos]
  suffices hw : planeCoord v = 0 by
    refine eq_zero_of_coords hw ?_
    have hR' := hasDerivAt_comp_line (v := v) ((contDiff_rounded g).differentiable (by simp) p)
    rw [hker] at hR'
    have hh : HasDerivAt (fun r : ℝ => (p + r • v) 2) (v 2) 0 :=
      (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (hasDerivAt_line p v)
    rw [planeCoord_apply, Complex.ext_iff] at hw
    have := (((hh.fun_pow 2).const_sub (profile g p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by
        simp [rounded, profile_congr (q := p + r • v) (q' := p) (g := g)
          (by simpa using Or.inr hw.1) (by simpa using Or.inr hw.2)])).unique hR'
    simpa [hh0] using this
  have hU := hasDerivAt_comp_line (v := v) hd
  rw [hzero] at hU
  have hc : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
    simpa using (hasDerivAt_line p v).continuousAt.tendsto
  by_cases hq : planeCoord p = 0
  · have h0 := hasDerivAt_planeCoord_line (p := p) (v := v) 0
    simp only [sub_zero] at h0
    exact (h0.congr_of_eventuallyEq ((upperMap_eventuallyEq_of_eq_zero hq).comp_tendsto hc)).unique
      hU
  have hlt := factor_none_lt (g := g) hq
  obtain ⟨su, sv, -, -, hu, hv, -⟩ := exists_hasDerivAt_rimScale (R := outerRadius g)
    (by linarith) (factor_nonneg_of_rounded h none) hlt
    (show -√edge < p 2 by linarith [sqrt_edge_pos])
  obtain ⟨rfl, rfl⟩ := partials_eq_zero hlt
    (fun x y hx hx' => rimScale_of_half_le ((hsmall none).trans hx) hx' y) hu hv
  have hrim := hasDerivAt_scale_line (v := v)
    (contDiffAt_rimScale (by linarith [sqrt_edge_pos]) hlt) hu hv
    (hasDerivAt_comp_line ((contDiff_factor g none).differentiable (by simp) p))
  have hin : HasDerivAt (fun r : ℝ => innerMap g (p + r • v)) (planeCoord v) 0 := by
    have hsum : ∀ i, HasDerivAt (fun r : ℝ =>
        (holeScale (factor g (some i) (p + r • v)) ((p + r • v) 2) - 1) •
          (planeCoord (p + r • v) - holeCentre i)) 0 0 := fun i => by
      obtain ⟨a, b, -, -, ha, hb, -⟩ :=
        exists_hasDerivAt_holeScale (factor_nonneg_of_rounded h (some i)) hp
      obtain ⟨rfl, rfl⟩ := partials_eq_zero (lt_add_one _)
        (fun x y hx _ => holeScale_of_half_le ((hsmall (some i)).trans hx) y) ha hb
      have := ((hasDerivAt_scale_line (v := v)
        (contDiffAt_holeScale (factor_nonneg_of_rounded h (some i)) hp) ha hb
        (hasDerivAt_comp_line ((contDiff_factor g (some i)).differentiable (by simp) p))).sub_const
          1).fun_smul (hasDerivAt_planeCoord_line (p := p) (v := v) (holeCentre i))
      simpa [holeScale_of_half_le (hsmall (some i))] using this
    have h0 := hasDerivAt_planeCoord_line (p := p) (v := v) 0
    simp only [sub_zero] at h0
    simpa [innerMap] using h0.fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsum i)
  have hprod := hrim.fun_smul hin
  simp [rimScale_of_half_le (hsmall none) hlt] at hprod
  exact hprod.unique hU

end FloerTheory.AbsoluteGrading.Planar
