/-
Diffeomorphisms of the 3-sphere that carry a link beside the great circle to an isotopic one and
fix a solid torus around the great circle.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SlamDunk.Squash

/-!
# Isotopies relative to the great circle

If two links with the great circle as component `0` are isotopic, a diffeomorphism of the sphere
carries the other components of the first to those of the second and fixes a given solid torus
around the great circle that avoids them: isotopy extension gives a diffeomorphism that keeps
the circle, and uniqueness of tubes corrects it inside a larger solid torus.

## Main results

* `Knot.SphereTube.exists_tube_between`: a tube of the great circle between two solid tori.
* `Knot.Link.IsotopicB.exists_diffeomorph_fix_greatCircle`: the diffeomorphism.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- Dilating the discs by a positive number keeps the orientation of a tube. -/
theorem Tube.scale_preservesOrientation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {c : ℝ} (hc : 0 < c) :
    (T.scale c hc.ne').PreservesOrientation o := by
  refine (Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  set A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℂ)
  have hfun : (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) = A := by
    funext p
    exact Prod.ext rfl Complex.real_smul.symm
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) A 0 := hfun ▸ A.hasFDerivAt
  refine Manifold.Orientation.PreservesAt.comp (g := T i)
    (f := fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (c • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one]
  exact pow_pos hc _

namespace SphereTube

/-- The last two coordinates of a point of the standard tube. -/
theorem norm_lastCoords_tube (t : ℝ) (w : ℂ) :
    ‖lastCoords (tube 0 0 (t, w) : EuclideanSpace ℝ (Fin 4))‖ = ‖w‖ / √(1 + ‖w‖ ^ 2) := by
  show ‖lastCoords (tubeFun 0 (t, w))‖ = _
  rw [tubeFun, map_smul, lastCoords_apply]
  have h : (⟨(!₂[Real.cos (t, w).1, Real.sin (t, w).1, (twist 0 (t, w)).re,
      (twist 0 (t, w)).im] : EuclideanSpace ℝ (Fin 4)) 2,
      (!₂[Real.cos (t, w).1, Real.sin (t, w).1, (twist 0 (t, w)).re,
      (twist 0 (t, w)).im] : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = w := by
    apply Complex.ext <;> simp [twist]
  rw [h, norm_smul, norm_inv, Real.norm_of_nonneg (rho_pos _).le, rho, inv_mul_eq_div]

/-- A point off the dual circle is on the standard tube. -/
theorem exists_tube_eq (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ < 1) :
    ∃ t w, tube 0 0 (t, w) = y ∧
      ‖w‖ = ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ /
        √(1 - ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2) := by
  set x : EuclideanSpace ℝ (Fin 4) := Subtype.val y
  set v : ℂ := lastCoords x with hv
  set u : ℂ := ⟨x 0, x 1⟩ with hu
  have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by simp [x, norm_eq_of_mem_sphere y]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hv,
      lastCoords_apply, hu]
    linear_combination h1
  have hd : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hun : ‖u‖ = √(1 - ‖v‖ ^ 2) := by
    rw [show 1 - ‖v‖ ^ 2 = ‖u‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg u)]
  refine ⟨Complex.arg u, (√(1 - ‖v‖ ^ 2))⁻¹ • v, Subtype.ext ?_, ?_⟩
  · show tubeFun 0 (Complex.arg u, (√(1 - ‖v‖ ^ 2))⁻¹ • v) = x
    have hrho : rho (Complex.arg u, (√(1 - ‖v‖ ^ 2))⁻¹ • v) = (√(1 - ‖v‖ ^ 2))⁻¹ := by
      rw [rho, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hd.le]
      rw [show 1 + (1 - ‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 = (1 - ‖v‖ ^ 2)⁻¹ by field_simp; ring,
        Real.sqrt_inv]
    rw [tubeFun, hrho, inv_inv]
    have hre : x 0 = ‖u‖ * Real.cos (Complex.arg u) := (Complex.norm_mul_cos_arg u).symm
    have him : x 1 = ‖u‖ * Real.sin (Complex.arg u) := (Complex.norm_mul_sin_arg u).symm
    have hne := (Real.sqrt_pos.2 hd).ne'
    ext i
    fin_cases i
    · simp [hre, hun]
    · simp [him, hun]
    all_goals
      rw [hv, lastCoords_apply] at hne
      simp [twist, hv, lastCoords_apply, mul_inv_cancel_left₀ hne]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- For `0 < a < b < 1` a tube of the great circle lies in the solid torus of radius `b` and its
disc bundle contains that of radius `a`. -/
theorem exists_tube_between {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ T : Tube greatCircle, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ p, ‖lastCoords (T 0 p : EuclideanSpace ℝ (Fin 4))‖ < b) ∧
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ ≤ a →
          ∃ t w, ‖w‖ ≤ 1 ∧ T 0 (t, w) = y := by
  set A := a ^ 2 / (1 - a ^ 2) with hA
  set B := b ^ 2 / (1 - b ^ 2) with hB
  have ha1 : (0 : ℝ) < 1 - a ^ 2 := by nlinarith
  have hb1 : (0 : ℝ) < 1 - b ^ 2 := by nlinarith
  have hA0 : 0 < A := div_pos (pow_pos ha 2) ha1
  have hB0 : 0 < B := div_pos (pow_pos (ha.trans hab) 2) hb1
  have hAB : A < B := by
    rw [hA, hB, div_lt_div_iff₀ ha1 hb1]
    nlinarith
  set S := A / (B - A) with hS
  have hS0 : 0 < S := div_pos hA0 (sub_pos.2 hAB)
  set c := √(B * S) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (mul_pos hB0 hS0)
  refine ⟨((tube 0).scale c hc0.ne').squash (fun _ => S) fun _ => hS0.le,
    Tube.squash_preservesOrientation
      (Tube.scale_preservesOrientation (preservesOrientation_tube 0) hc0) _ _, ?_, fun y hy => ?_⟩
  · rintro ⟨t, w⟩
    rw [Tube.squash_apply, Tube.scale_apply, norm_lastCoords_tube]
    set v := radialShrink S w
    have hv : S * ‖v‖ ^ 2 < 1 := by
      rw [Complex.sq_norm]
      exact mul_normSq_radialShrink_lt hS0.le w
    have hx : ‖(c : ℂ) * v‖ ^ 2 < B := by
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hc,
        Real.sq_sqrt (mul_pos hB0 hS0).le]
      nlinarith
    have hpos : (0 : ℝ) < 1 + ‖(c : ℂ) * v‖ ^ 2 := by positivity
    rw [← pow_lt_pow_iff_left₀ (by positivity) (ha.trans hab).le two_ne_zero, div_pow,
      Real.sq_sqrt hpos.le, div_lt_iff₀ hpos]
    rw [hB, lt_div_iff₀ hb1] at hx
    linarith
  · obtain ⟨t, z, hz, hzn⟩ := exists_tube_eq y (lt_of_le_of_lt hy (hab.trans hb))
    set r := ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
    have hzA : ‖z‖ ^ 2 ≤ A := by
      rw [hzn, div_pow, Real.sq_sqrt hr1.le, hA, div_le_div_iff₀ hr1 ha1]
      nlinarith
    set v : ℂ := (c : ℂ)⁻¹ * z with hv
    have hvn : ‖v‖ ^ 2 = ‖z‖ ^ 2 / (B * S) := by
      rw [hv, norm_mul, norm_inv, Complex.norm_real, mul_pow, inv_pow, Real.norm_eq_abs, sq_abs,
        hc, Real.sq_sqrt (mul_pos hB0 hS0).le, inv_mul_eq_div]
    have hv1 : ‖v‖ ^ 2 * (1 + S) ≤ 1 := by
      rw [hvn, div_mul_eq_mul_div, div_le_one (mul_pos hB0 hS0)]
      calc ‖z‖ ^ 2 * (1 + S) ≤ A * (1 + S) := by gcongr
        _ = B * S := by
          rw [hS]
          field_simp [(sub_pos.2 hAB).ne']
          ring
    have hv2 : 0 < 1 - S * ‖v‖ ^ 2 := by
      by_contra hn
      nlinarith [sq_nonneg ‖v‖]
    refine ⟨t, radialGrow S v, ?_, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), radialGrow, norm_smul, mul_pow, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by
          rw [← Complex.sq_norm]; exact hv2.le), ← Complex.sq_norm, inv_mul_le_one₀ hv2]
      linarith
    · rw [Tube.squash_apply, Tube.scale_apply]
      have h1 : radialShrink S (radialGrow S v) = v := by
        clear_value v
        have hn : (0 : ℝ) < 1 - S * Complex.normSq v := by rwa [← Complex.sq_norm]
        have hr' : Complex.normSq (radialGrow S v) =
            (1 - S * Complex.normSq v)⁻¹ * Complex.normSq v := by
          rw [radialGrow, ← Complex.sq_norm, ← Complex.sq_norm, norm_smul, mul_pow, norm_inv,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt (by rw [Complex.sq_norm]; exact hn.le)]
        rw [radialShrink, hr', show 1 + S * ((1 - S * Complex.normSq v)⁻¹ * Complex.normSq v) =
            (1 - S * Complex.normSq v)⁻¹ by field_simp; ring,
          Real.sqrt_inv, inv_inv, radialGrow, smul_smul,
          mul_inv_cancel₀ (Real.sqrt_pos.2 hn).ne', one_smul]
      rw [h1, hv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc0.ne'), hz]

end SphereTube

open SphereTube in
/-- **Isotopy extension relative to the great circle.**  Let two isotopic links have the great
circle as component `0` and their other components outside its solid torus of radius `b`.  An
orientation-preserving diffeomorphism of the sphere carries the other components of the first
to those of the second and fixes the solid torus of radius `a < b`. -/
theorem Link.IsotopicB.exists_diffeomorph_fix_greatCircle {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} (h : L.IsotopicB L')
    (h0 : ∀ t, L 0 t = greatCircle 0 t) (h0' : ∀ t, L' 0 t = greatCircle 0 t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hL : ∀ (i : Fin n) t, b ≤ ‖lastCoords (L i.succ t : EuclideanSpace ℝ (Fin 4))‖)
    (hL' : ∀ (i : Fin n) t, b ≤ ‖lastCoords (L' i.succ t : EuclideanSpace ℝ (Fin 4))‖) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (i : Fin n) t, g (L i.succ t) = L' i.succ t) ∧
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖ ≤ a → g y = y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  obtain ⟨A, hA, hAr, hAa⟩ := exists_tube_between ha hab hb
  have hcore : ∀ i t, greatCircle i t = (greatCircle.mapDiffeo (ψ 1)) i t := fun i t => by
    obtain rfl := Subsingleton.elim i 0
    show greatCircle 0 t = ψ 1 (greatCircle 0 t)
    rw [← h0 t, hψ1, h0', h0]
  let B : Tube greatCircle := (A.mapDiffeo (ψ 1)).copy greatCircle hcore
  have hBo : B.PreservesOrientation (Manifold.sphereOrientation 3) := hA.mapDiffeo hψo
  have hBv : ∀ p, B 0 p = ψ 1 (A 0 p) := fun p => rfl
  -- the other components avoid both tubes
  have hoffA : ∀ (i : Fin n) t j p, A j p ≠ L' i.succ t := fun i t j p he => by
    obtain rfl := Subsingleton.elim j 0
    have h1 := hAr p
    rw [he] at h1
    exact (hL' i t).not_gt h1
  have hoffB : ∀ (i : Fin n) t j p, B j p ≠ L' i.succ t := fun i t j p he => by
    obtain rfl := Subsingleton.elim j 0
    rw [hBv, ← hψ1] at he
    have h1 := hAr p
    rw [(ψ 1).injective he] at h1
    exact (hL i t).not_gt h1
  obtain ⟨S, G, k, ε, Γ₃, Γ₄, hS, hG, hAG, hε, hΓ₃, hΓ₄, h3G, h43, h4⟩ :=
    A.exists_isCoreFamily_change B 0
  obtain rfl : ε = true :=
    hε.2 fun t => Tube.coreDet_pos_of_preservesOrientation hA hBo 0 hG hAG t
  obtain ⟨Ξ₄, -, hΞ₄, hfix₄⟩ :=
    A.exists_diffeomorph_of_isCoreFamily_supported (Γ := fun _ => Γ₄) fun _ => hΓ₄
  obtain ⟨Ξ₃, -, hΞ₃, hfix₃⟩ :=
    A.exists_diffeomorph_of_isCoreFamily_supported (Γ := fun _ => Γ₃) fun _ => hΓ₃
  obtain ⟨Ξ₁, -, hΞ₁, hfix₁⟩ :=
    B.exists_diffeomorph_of_isCoreFamily_supported fun _ => isCoreFamily_radialShrink hS
  set Ξ := Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm) with hΞdef
  have hΞ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A.twist (fun _ => k) i (t, w)) = B i (t, w) := by
    intro i t w hw
    obtain rfl := Subsingleton.elim i 0
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hΞ₄ 0 (t, w) hw
    rw [h4, h43] at e4
    simp only [if_true] at e4
    have e1 := hΞ₁ 0 (t, w) hw
    simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    rw [Tube.twist_apply, ← e4, Ξ₄.symm_apply_apply, hΞ₃ 0 (t, w) hw, h3G, hAG, ← e1,
      Ξ₁.symm_apply_apply]
  -- the twist is zero, as the two tubes have isotopic pairs of core and parallel
  obtain rfl : k = 0 := by
    have h1 := Tube.sphereLinkingNumber_corePair_eq_of_homeomorph
      (fun i => Tube.twist_preserves _ (hA i)) hBo Ξ.toHomeomorph hΞ 0
    rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hA] at h1
    have h2 : (A.corePair 0).IsotopicB (B.corePair 0) := by
      rw [show B.corePair 0 = (A.corePair 0).mapDiffeo (ψ 1) from Link.ext fun j t => rfl]
      exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
    linarith [h2.sphereLinkingNumber_eq 0 1]
  have hfix : ∀ (i : Fin n) t, Ξ (L' i.succ t) = L' i.succ t := fun i t => by
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hfix₄ _ (hoffA i t)
    have e1 := hfix₁ _ (hoffB i t)
    rw [show Ξ₄.symm (L' i.succ t) = L' i.succ t by
      conv_lhs => rw [← e4]
      exact Ξ₄.symm_apply_apply _, hfix₃ _ (hoffA i t)]
    conv_lhs => rw [← e1]
    exact Ξ₁.symm_apply_apply _
  refine ⟨(ψ 1).trans Ξ.symm, fun i t => ?_, fun y hy => ?_⟩
  · show Ξ.symm (ψ 1 (L i.succ t)) = _
    rw [hψ1]
    conv_lhs => rw [← hfix i t]
    exact Ξ.symm_apply_apply _
  · obtain ⟨t, w, hw, rfl⟩ := hAa y hy
    show Ξ.symm (ψ 1 (A 0 (t, w))) = _
    rw [← hBv, ← hΞ 0 t w hw, Ξ.symm_apply_apply, Tube.twist_apply]
    simp

end Knot

end
