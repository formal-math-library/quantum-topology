/-
The double turn of the potentials glued at a long neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnRotation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Nearby
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.StaticNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleValues
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPaths

/-!
# The double turn of glued potentials

Two static potentials on triangles with the ends `a, b, m` and `m, c, e`, glued at the height `2 T`
and turned twice, are patched up to every error from the second turned twice and the first turned
once by the automorphism of the triangle: the ends of the pieces are then `c, -e, -m` and
`-m, a, -b`.  A static potential is a bounded uniformly continuous field plus a multiple of the
conjugate derivative of the automorphism by another, so the estimates of the double turn near the
two sides of a long neck compare the potentials after weighting.

## Main results

* `FloerTheory.RectangleSigns.exists_split_of_static`: static potentials in two bounded fields.
* `FloerTheory.RectangleSigns.exists_scale_mul_norm_doublePotential_sub_le`: the closeness.
* `FloerTheory.RectangleSigns.isGluedPotential_doublePotential`: **the turned gluing is glued**.
-/

open scoped ComplexConjugate
open Complex Set Filter Topology MeasureTheory SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis (cornerExp cornerMap cornerDeriv cornerCoord)
open HeegaardFloer (strip)
open FarFloer.Signs (IsTrianglePotential IsTriangleStaticPotential cornerPotential rotatePotential
  scaleBy_mulI_apply triangleModelMap)
open FarFloer.ContactIndependence (triangleStrip triangleWeight halfPlanePoint cornerPoint
  cornerCoordinate cornerDerivative)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A map that is constant beyond two times is bounded and uniformly continuous on the strip. -/
theorem exists_bound_modulus_of_clamp {F : Type*} [NormedAddCommGroup F] {f : ℝ × ℝ → F} {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f strip)
    (h : ∀ x ∈ strip, f x = f (x.1, max (-R) (min R x.2))) :
    ∃ M, (∀ x ∈ strip, ‖f x‖ ≤ M) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ strip, ∀ y ∈ strip, ‖x - y‖ < δ → ‖f x - f y‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hfK := hf.mono (prod_mono le_rfl (subset_univ (Icc (-R) R)))
  have hc : ∀ x ∈ strip,
      ((x.1, max (-R) (min R x.2)) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R := fun x hx =>
    ⟨hx.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfK
  refine ⟨M, fun x hx => h x hx ▸ hM _ (hc x hx), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hfK) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [h x hx, h y hy, ← dist_eq_norm]
  refine (hu _ (hc x hx) _ (hc y hy) ?_).le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hxy
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le_max le_rfl ?_
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x.2 - y.2), neg_abs_le (x.2 - y.2)]

variable {d : ℕ} {a b m c e : Fin d → ℝ} {R : ℝ}
  {S S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A static potential** is a bounded uniformly continuous field plus the conjugate derivative of
the automorphism times another one. -/
theorem exists_split_of_static (hS : IsTrianglePotential a b m S)
    (hs : IsTriangleStaticPotential a b m R S) :
    ∃ (A C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ), 0 ≤ M ∧
      (∀ x ∈ interior strip, ‖A x‖ ≤ M ∧ ‖C x‖ ≤ M ∧
        S x = A x + conj (cornerDeriv 0 (equivRealProdCLM.symm x)) • C x) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ interior strip, ∀ y ∈ interior strip, ‖x - y‖ < δ →
        ‖A x - A y‖ ≤ ε ∧ ‖C x - C y‖ ≤ ε := by
  obtain ⟨μ, hμ, hμ2, hlt⟩ := FarFloer.Signs.exists_cornerCoordinate_lt R
  have hR0 : 0 ≤ R := zero_le_one.trans hs.1
  set β : ℝ × ℝ → ℝ := fun x => Real.smoothTransition (2 - 2 / μ * ‖x‖) with hβ
  have hβc : Continuous β :=
    Real.smoothTransition.continuous.comp (continuous_const.sub
      (continuous_const.mul continuous_norm))
  have hfar : ∀ x : ℝ × ℝ, μ ≤ ‖x‖ → β x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith)
  have hnear : ∀ x : ℝ × ℝ, ‖x‖ ≤ μ / 2 → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ hμ]
      linarith)
  have htail : ∀ x : ℝ × ℝ, R ≤ |x.2| → β x = 0 := fun x hx =>
    hfar x (le_trans (by linarith [hs.1]) ((le_of_eq (Real.norm_eq_abs x.2).symm).trans
      (norm_snd_le x)))
  set g : ℝ × ℝ → ℂ := fun x =>
    2 * conj (1 + halfPlanePoint x) / (max (‖1 + halfPlanePoint x‖ ^ 2) 1 : ℝ) with hg
  have hhp : Continuous fun x => 1 + halfPlanePoint x :=
    continuous_const.add FarFloer.Signs.contDiff_halfPlanePoint.continuous
  have hgc : Continuous g :=
    (continuous_const.mul (continuous_conj.comp hhp)).div
      (continuous_ofReal.comp ((hhp.norm.pow 2).max continuous_const)) fun x =>
        ofReal_ne_zero.2 (by positivity)
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => (1 - β x) • S x with hA
  set C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x =>
    β x • (conj (g x) • diagI b) with hC
  have hCc : ContinuousOn C strip :=
    (hβc.smul ((continuous_conj.comp hgc).smul continuous_const)).continuousOn
  have hz : ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (0 : ℝ) • L = 0 := fun L =>
    ContinuousLinearMap.ext fun v => by simp
  have hAc : ContinuousOn A strip := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · refine (continuousWithinAt_const (b := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
        |>.congr_of_eventuallyEq ?_ (by simp [hA, hnear 0 (by simp; linarith), hz])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ × ℝ) (half_pos hμ))]
        with y hy
      simp [hA, hnear y (by simpa using (mem_ball_zero_iff.1 hy).le), hz]
    · refine ((continuous_const.sub hβc).continuousWithinAt.smul
        (hS.contDiffOn.continuousOn x ⟨hx, hx0⟩)).mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin strip (isOpen_compl_singleton.mem_nhds hx0)
  have hclampA : ∀ x ∈ strip, A x = A (x.1, max (-R) (min R x.2)) := fun x hx => by
    rcases le_total x.2 (-R) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      simp only [hA]
      rw [htail x (by rw [abs_of_nonpos (by linarith)]; linarith),
        htail (x.1, -R) (by rw [abs_neg]; exact le_abs_self R),
        show S x = diagI a from (hs.2 x.1 x.2).1 h, (hs.2 x.1 (-R)).1 le_rfl]
    rcases le_total R x.2 with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith)]
      simp only [hA]
      rw [htail x (h'.trans (le_abs_self _)), htail (x.1, R) (le_abs_self R),
        show S x = diagI m from (hs.2 x.1 x.2).2.1 h', (hs.2 x.1 R).2.1 le_rfl]
    · rw [min_eq_right h', max_eq_right h]
  have hclampC : ∀ x ∈ strip, C x = C (x.1, max (-R) (min R x.2)) := fun x hx => by
    rcases le_total x.2 (-R) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      simp only [hC]
      rw [htail x (by rw [abs_of_nonpos (by linarith)]; linarith),
        htail (x.1, -R) (by rw [abs_neg]; exact le_abs_self R), hz, hz]
    rcases le_total R x.2 with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith)]
      simp only [hC]
      rw [htail x (h'.trans (le_abs_self _)), htail (x.1, R) (le_abs_self R), hz, hz]
    · rw [min_eq_right h', max_eq_right h]
  obtain ⟨Ma, hMa, hAm⟩ := exists_bound_modulus_of_clamp hR0 hAc hclampA
  obtain ⟨Mc, hMc, hCm⟩ := exists_bound_modulus_of_clamp hR0 hCc hclampC
  refine ⟨A, C, max (max Ma Mc) 0, le_max_right _ _, fun x hx => ⟨(hMa x (interior_subset hx)).trans
    ((le_max_left _ _).trans (le_max_left _ _)), (hMc x (interior_subset hx)).trans
      ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩, fun ε hε => ?_⟩
  · rcases le_or_gt μ ‖x‖ with h | h
    · exact ContinuousLinearMap.ext fun v => by simp [hA, hC, hfar x h]
    have hp : x ∈ triangleStrip := FarFloer.Signs.interior_strip_subset_triangleStrip hx
    have hs1 : x.1 < 1 / 2 := by
      linarith [(le_abs_self x.1).trans_lt ((norm_fst_le x).trans_lt h)]
    obtain ⟨-, hre⟩ := FarFloer.Signs.halfPlanePoint_left hp hs1
    have hq := hlt x hp h
    set q := cornerCoordinate x
    have hq0 : q.2 < 0 := by linarith
    have hxq : cornerPoint q = x := FarFloer.Signs.cornerPoint_cornerCoordinate hp hs1
    have hcp : cornerPotential S q = diagI b :=
      (hs.2 q.1 q.2).2.2 (FarFloer.Signs.cornerCoordinate_mem hp hs1).1.1 hq.le
    have h1 : 1 ≤ ‖1 + halfPlanePoint x‖ := le_trans (by simp; linarith) (re_le_norm _)
    have hgx : g x = 2 / (1 + halfPlanePoint x) := by
      have h0 : 1 + halfPlanePoint x ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [hg]
      simp only
      rw [max_eq_left (one_le_pow₀ h1), ← normSq_eq_norm_sq, ← mul_conj, mul_div_mul_right _ _
        ((map_ne_zero _).2 h0)]
    have hone : cornerDeriv 0 (equivRealProdCLM.symm x) * g x * cornerDerivative q = 1 := by
      rw [mul_right_comm, ← hxq, FarFloer.Signs.cornerDeriv_corner hq0, hxq, hgx,
        ← hxq, FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq0]
      have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
      have h2 := FarFloer.ContactIndependence.add_one_ne_zero hq0
      field_simp
      ring_nf
      field_simp
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := DFunLike.congr_fun hcp v
    rw [cornerPotential, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, hxq] at hv
    simp only [hA, hC, add_apply, smul_apply, ← hv, smul_comm (conj _) (β x), smul_smul (conj _),
      ← map_mul, hone, map_one, one_smul]
    rw [← add_smul, sub_add_cancel, one_smul]
  · obtain ⟨δ, hδ, ha⟩ := hAm ε hε
    obtain ⟨δ', hδ', hc⟩ := hCm ε hε
    exact ⟨min δ δ', lt_min hδ hδ', fun x hx y hy hxy =>
      ⟨ha x (interior_subset hx) y (interior_subset hy) (hxy.trans_le (min_le_left _ _)),
        hc x (interior_subset hx) y (interior_subset hy) (hxy.trans_le (min_le_right _ _))⟩⟩

/-- Two split values times nearby numbers are near after weighting. -/
theorem mul_norm_split_sub_le {σ η δ M : ℝ} {D D' k k' : ℂ}
    {A A' C C' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1) (hA : ‖A‖ ≤ M)
    (hC : ‖C‖ ≤ M) (hAA : ‖A - A'‖ ≤ δ) (hCC : ‖C - C'‖ ≤ δ) (hD : ‖D - D'‖ ≤ η)
    (hk : ‖k * D - k' * D'‖ ≤ η) (hD' : σ * ‖D'‖ ≤ 2) (hk' : σ * ‖k' * D'‖ ≤ 2) :
    σ * ‖conj D • (A + conj k • C) - conj D' • (A' + conj k' • C')‖ ≤ 2 * η * M + 4 * δ := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hAA
  have hη : 0 ≤ η := (norm_nonneg _).trans hD
  have e₁ : σ * ‖conj (D - D') • A‖ ≤ η * M := by
    rw [norm_smul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (by positivity) hσ).trans (mul_le_mul hD hA (norm_nonneg _) hη)
  have e₂ : σ * ‖conj D' • (A - A')‖ ≤ 2 * δ := by
    rw [norm_smul, RCLike.norm_conj, ← mul_assoc]
    exact mul_le_mul hD' hAA (norm_nonneg _) zero_le_two
  have e₃ : σ * ‖conj (k * D - k' * D') • C‖ ≤ η * M := by
    rw [norm_smul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (by positivity) hσ).trans (mul_le_mul hk hC (norm_nonneg _) hη)
  have e₄ : σ * ‖conj (k' * D') • (C - C')‖ ≤ 2 * δ := by
    rw [norm_smul, RCLike.norm_conj, ← mul_assoc]
    exact mul_le_mul hk' hCC (norm_nonneg _) zero_le_two
  rw [show conj D • (A + conj k • C) - conj D' • (A' + conj k' • C') =
      conj (D - D') • A + conj D' • (A - A') +
        (conj (k * D - k' * D') • C + conj (k' * D') • (C - C')) by
    simp only [map_sub, map_mul]; module]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (norm_add_le _ _))) hσ0).trans ?_
  rw [mul_add, mul_add, mul_add]
  linarith

/-- The scale of two punctures is at most the scales of each. -/
theorem scale_pair_le (H : ℝ) (x : ℝ × ℝ) :
    scale ({0, H} : Finset ℝ) x ≤ scale ({0} : Finset ℝ) x ∧
      scale ({0, H} : Finset ℝ) x ≤ scale ({0} : Finset ℝ) (x.1, x.2 - H) := by
  have key : ∀ {u v : ℝ × ℝ} {C C' : Finset ℝ},
      puncturedDensity C u ≤ puncturedDensity C' v → scale C' v ≤ scale C u := fun h =>
    inv_anti₀ (zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity _ _)))
      (Real.sqrt_le_sqrt h)
  have hz : equivRealProdCLM.symm (x.1, x.2 - H) = equivRealProdCLM.symm x - H * I := by
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply]
  constructor <;> refine key ?_ <;> simp only [puncturedDensity, Finset.sum_singleton] <;>
    gcongr
  · exact Finset.single_le_sum
      (f := fun t => ‖cornerDeriv t (equivRealProdCLM.symm x)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_insert_self _ _)
  · rw [show cornerDeriv 0 (equivRealProdCLM.symm (x.1, x.2 - H)) =
      cornerDeriv H (equivRealProdCLM.symm x) by
        rw [hz, cornerDeriv, cornerExp_zero_sub_mul_I, cornerDeriv]]
    exact Finset.single_le_sum
      (f := fun t => ‖cornerDeriv t (equivRealProdCLM.symm x)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- An exponential at most one more than another has an exponent at most one more. -/
theorem le_add_one_of_exp_le {T s : ℝ} (hT : 0 ≤ T)
    (h : Real.exp (π * s) ≤ 1 + Real.exp (π * T)) : s ≤ T + 1 := by
  by_contra hs
  have h1 : Real.exp (π * T) * Real.exp π < Real.exp (π * s) := by
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos, not_le.1 hs])
  nlinarith [Real.add_one_le_exp π, Real.pi_gt_three,
    Real.one_le_exp (show 0 ≤ π * T by positivity)]

/-- The turned potential is the potential at the image times the conjugate of the derivative. -/
theorem rotatePotential_eq_smul (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    rotatePotential S x =
      conj (cornerDeriv 0 (equivRealProdCLM.symm x)) • S (cornerCoord x) :=
  ContinuousLinearMap.ext fun v => by
    rw [rotatePotential, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, smul_apply]

/-- **The closeness.**  After weighting, the glued potential turned twice is near the pieces turned
by the automorphism. -/
theorem exists_scale_mul_norm_doublePotential_sub_le (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ T ≥ L, ∀ x ∈ interior strip, scale ({0, 2 * T} : Finset ℝ) x *
      ‖doublePotential (2 * T) (gluedPotential T S₁ S₂) x -
        gluedPotential T (rotatePotential (rotatePotential S₂)) (rotatePotential S₁) x‖ ≤ ε := by
  obtain ⟨A₁, C₁, M₁, hM₁, hA₁, hm₁⟩ := exists_split_of_static hS₁ h₁
  obtain ⟨A₂, C₂, M₂, hM₂, hA₂, hm₂⟩ := exists_split_of_static hS₂ h₂
  obtain ⟨δ₁, hδ₁, hu₁⟩ := hm₁ (ε / 8) (by positivity)
  obtain ⟨δ₂, hδ₂, hu₂⟩ := hm₂ (ε / 8) (by positivity)
  refine ⟨max (max 4 (2 * R + 8)) (max (max (4 / δ₁) (4 / δ₂)) (8 * (M₁ + M₂) / ε)),
    fun T hT x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hT4, hTR⟩, ⟨hTδ₁, hTδ₂⟩, hTM⟩ := hT
  have hR1 := h₁.1
  have hH : 0 < 2 * T := by linarith
  have hT0 : 0 < T := by linarith
  set η := 2 / T with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη, div_le_iff₀ hT0]; linarith
  have hηδ : ∀ {δ : ℝ}, 0 < δ → 4 / δ ≤ T → η < δ := fun {δ} hδ h => by
    rw [div_le_iff₀ hδ] at h
    rw [hη, div_lt_iff₀ hT0]
    linarith
  have hηM : ∀ {M : ℝ}, 0 ≤ M → M ≤ M₁ + M₂ → 2 * η * M + 4 * (ε / 8) ≤ ε := fun {M} h0 h => by
    rw [div_le_iff₀ hε] at hTM
    have : 2 * η * M ≤ ε / 2 := by
      rw [hη, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hT0]
      nlinarith
    linarith
  have hexp : Real.exp (-(π * T)) ≤ 1 / T := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hT0 (by nlinarith [Real.add_one_le_exp (π * T), Real.pi_gt_three])
  set σ := scale ({0, 2 * T} : Finset ℝ) x
  have hσ0 : 0 ≤ σ := (scale_spec _ x).1.le
  have hσ : σ ≤ 1 := (scale_spec _ x).2.1
  have hz : equivRealProdCLM.symm x ∈ complexStrip := mem_interior_strip_iff.1 hx
  set z := equivRealProdCLM.symm x with hzd
  have hσk : ∀ t ∈ ({0, 2 * T} : Finset ℝ), σ * ‖-(1 + cornerDeriv t z)‖ ≤ 2 := fun t ht => by
    rw [norm_neg]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hσ0).trans ?_
    rw [norm_one, mul_add, mul_one]
    linarith [scale_mul_norm_cornerDeriv_le ht x]
  have hmem : ∀ {u : ℂ}, u ∈ complexStrip → equivRealProdCLM u ∈ interior strip := fun hu =>
    mem_interior_strip_iff.2 (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hdist : ∀ {u v : ℂ} {δ : ℝ}, 0 < δ → 4 / δ ≤ T → ‖u - v‖ ≤ η →
      ‖equivRealProdCLM u - equivRealProdCLM v‖ < δ := fun {u v δ} hδ h huv =>
    lt_of_le_of_lt (map_sub equivRealProdCLM u v ▸ (norm_equivRealProdCLM_le _).trans huv)
      (hηδ hδ h)
  rw [doublePotential_apply, ← hzd]
  by_cases hxT : x.2 ≤ T
  · rw [show gluedPotential T (rotatePotential (rotatePotential S₂)) (rotatePotential S₁) x =
      rotatePotential (rotatePotential S₂) x from if_pos hxT]
    have hq : ‖(Real.exp (-(π * (2 * T))) : ℂ) / cornerExp 0 z‖ ≤ 1 / T := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hzd, norm_cornerExp_zero,
        ← Real.exp_sub]
      exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans hexp
    obtain ⟨hw, hd, hk, hkd, hd'⟩ := doubleTurn_near_lower hH hz (hq.trans (by
      rw [div_le_iff₀ hT0]; linarith))
    have hqη : 2 * ‖(Real.exp (-(π * (2 * T))) : ℂ) / cornerExp 0 z‖ ≤ η := by
      rw [hη, show (2 : ℝ) / T = 2 * (1 / T) by ring]
      linarith
    have hw₁ := mapsTo_cornerMap (c := 0) hz
    set w := cornerMap 0 (cornerMap 0 z)
    have hwu : w ∈ complexStrip := mapsTo_cornerMap hw₁
    set u := doubleTurn (2 * T) z - ((2 * T : ℝ) : ℂ) * I
    have huu : u ∈ complexStrip := sub_mul_I_mem (mapsTo_doubleTurn hz) _
    have him : -(T + 1) ≤ w.im := by
      suffices hs : Real.exp (π * -w.im) ≤ 1 + Real.exp (π * T) by
        linarith [le_add_one_of_exp_le hT0.le hs]
      have hnw : ‖cornerExp 0 w‖ = Real.exp (π * -w.im) := by
        have := norm_cornerExp_zero (equivRealProdCLM w)
        rw [ContinuousLinearEquiv.symm_apply_apply] at this
        simpa [mul_neg, equivRealProdCLM_apply] using this
      have he0 : cornerExp 0 z ≠ 0 := Complex.exp_ne_zero _
      have he1 : 1 - cornerExp 0 z ≠ 0 := fun h =>
        cornerExp_sub_one_ne_zero (c := 0) hz (by linear_combination -h)
      rw [← hnw, show cornerExp 0 w = 1 - (cornerExp 0 z)⁻¹ by
        rw [cornerExp_zero_cornerMap hw₁, cornerExp_zero_cornerMap hz,
          show 1 - (1 - cornerExp 0 z)⁻¹ = -cornerExp 0 z / (1 - cornerExp 0 z) by
            field_simp; ring, inv_div]
        field_simp
        ring]
      refine (norm_sub_le _ _).trans (add_le_add norm_one.le ?_)
      rw [norm_inv, hzd, norm_cornerExp_zero, ← Real.exp_neg, neg_neg]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxT Real.pi_pos.le)
    have huim : w.im - 1 ≤ u.im := by
      have h := (abs_im_le_norm (u - w)).trans (hw.trans hqη)
      rw [Complex.sub_im, abs_le] at h
      linarith [h.1]
    have hpt : (((holoMap (doubleTurn (2 * T)) x).1,
        (holoMap (doubleTurn (2 * T)) x).2 - 2 * T) : ℝ × ℝ) = equivRealProdCLM u := by
      simp [u, holoMap, z, equivRealProdCLM_apply]
    rw [gluedPotential_eq_second h₁ h₂ (by linarith) (by
        have := congrArg Prod.snd hpt
        simp only [equivRealProdCLM_apply] at this
        linarith), hpt, rotatePotential_eq_smul, rotatePotential_eq_smul, smul_smul, ← map_mul,
      show cornerCoord (cornerCoord x) = equivRealProdCLM w by
        rw [FloerAnalysis.cornerCoord, FloerAnalysis.cornerCoord, holoMap, holoMap,
          ContinuousLinearEquiv.symm_apply_apply],
      show equivRealProdCLM.symm (cornerCoord x) = cornerMap 0 z by
        rw [FloerAnalysis.cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply],
      (hA₂ _ (hmem huu)).2.2, (hA₂ _ (hmem hwu)).2.2,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      mul_comm (cornerDeriv 0 z)]
    obtain ⟨hua, huc⟩ := hu₂ _ (hmem huu) _ (hmem hwu) (hdist hδ₂ hTδ₂ (hw.trans hqη))
    refine (mul_norm_split_sub_le (η := η) (M := M₂) hσ0 hσ (hA₂ _ (hmem huu)).1
      (hA₂ _ (hmem huu)).2.1 hua huc (hd.trans hqη) ?_ ?_ ?_).trans (hηM hM₂ (by linarith))
    · rw [hkd]; exact hk.trans hqη
    · rw [hd']; exact hσk 0 (Finset.mem_insert_self _ _)
    · rw [hkd, norm_one]; linarith
  · rw [show gluedPotential T (rotatePotential (rotatePotential S₂)) (rotatePotential S₁) x =
      rotatePotential S₁ (x.1, x.2 - 2 * T) from if_neg hxT]
    have he : ‖cornerExp 0 z‖ ≤ 1 / T := by
      rw [hzd, norm_cornerExp_zero]
      exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, not_le.1 hxT])).trans hexp
    obtain ⟨hw, hd, hk, hkd⟩ := doubleTurn_near_upper hH hz (he.trans (by
      rw [div_le_iff₀ hT0]; linarith))
    have heη : 2 * ‖cornerExp 0 z‖ ≤ η := by
      rw [hη, show (2 : ℝ) / T = 2 * (1 / T) by ring]
      linarith
    have hzH := sub_mul_I_mem hz (2 * T)
    set w := cornerMap 0 (z - ((2 * T : ℝ) : ℂ) * I)
    have hwu : w ∈ complexStrip := mapsTo_cornerMap hzH
    set u := doubleTurn (2 * T) z
    have huu : u ∈ complexStrip := mapsTo_doubleTurn hz
    have him : w.im ≤ T + 1 := by
      refine le_add_one_of_exp_le hT0.le ?_
      have hnw : ‖cornerExp 0 w‖⁻¹ = Real.exp (π * w.im) := by
        have := norm_cornerExp_zero (equivRealProdCLM w)
        rw [ContinuousLinearEquiv.symm_apply_apply] at this
        rw [this, ← Real.exp_neg, neg_neg]
        simp [equivRealProdCLM_apply]
      rw [← hnw, cornerExp_zero_cornerMap hzH, norm_inv, inv_inv]
      refine (norm_sub_le _ _).trans (add_le_add norm_one.le ?_)
      rw [cornerExp_zero_sub_mul_I, hzd, norm_cornerExp_prod]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, not_le.1 hxT])
    have huim : u.im ≤ w.im + 1 := by
      have h := (abs_im_le_norm (u - w)).trans (hw.trans heη)
      rw [Complex.sub_im, abs_le] at h
      linarith [h.2]
    have hxH : equivRealProdCLM.symm (x.1, x.2 - 2 * T) = z - ((2 * T : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z, equivRealProdCLM_symm_apply]
    rw [gluedPotential_eq_first h₁ h₂ (by linarith) (by
        simp only [holoMap, equivRealProdCLM_apply, ← hzd]
        linarith : (holoMap (doubleTurn (2 * T)) x).2 ≤ 3 * T / 2),
      show holoMap (doubleTurn (2 * T)) x = equivRealProdCLM u from rfl, rotatePotential_eq_smul,
      hxH, show cornerDeriv 0 (z - ((2 * T : ℝ) : ℂ) * I) = cornerDeriv (2 * T) z by
        simp only [cornerDeriv, cornerExp_zero_sub_mul_I],
      show cornerCoord (x.1, x.2 - 2 * T) = equivRealProdCLM w by
        rw [FloerAnalysis.cornerCoord, holoMap, hxH],
      (hA₁ _ (hmem huu)).2.2, (hA₁ _ (hmem hwu)).2.2,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨hua, huc⟩ := hu₁ _ (hmem huu) _ (hmem hwu) (hdist hδ₁ hTδ₁ (hw.trans heη))
    have hmem2 : 2 * T ∈ ({0, 2 * T} : Finset ℝ) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine (mul_norm_split_sub_le (η := η) (M := M₁) hσ0 hσ (hA₁ _ (hmem huu)).1
      (hA₁ _ (hmem huu)).2.1 hua huc (hd.trans heη) ?_ ?_ ?_).trans (hηM hM₁ (by linarith))
    · rw [hk, sub_self, norm_zero]; exact hη0.le
    · linarith [scale_mul_norm_cornerDeriv_le hmem2 x]
    · rw [hkd]; exact hσk _ hmem2

/-- **Potentials near glued ones have near operators**: those near, after weighting, the gluing
of two fields that are near the glued potentials. -/
theorem exists_norm_sub_gluedPotential_le (d : ℕ) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {T : NeckLength} {φ φ' : Fin 4 → Fin d → ℝ}
      {B P Q P₀ Q₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {ε : ℝ},
      IsRectanglePotential (2 * (T : ℝ)) φ B →
      IsRectanglePotential (2 * (T : ℝ)) φ' (gluedPotential (T : ℝ) P₀ Q₀) → 0 ≤ ε →
      (∀ x ∈ interior strip, scale ({0, 2 * (T : ℝ)} : Finset ℝ) x *
        ‖B x - gluedPotential (T : ℝ) P Q x‖ ≤ ε) →
      (∀ p ∈ triangleStrip, ‖triangleWeight p • (P₀ p - P p)‖ ≤ ε) →
      (∀ p ∈ triangleStrip, ‖triangleWeight p • (Q₀ p - Q p)‖ ≤ ε) →
      ‖rectangleModelMap (neckHeight_le T) B -
        rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) P₀ Q₀)‖ ≤ N * ε := by
  obtain ⟨N, hN0, hN⟩ := FarFloer.Signs.exists_scale_smul_le (d := d)
  refine ⟨2 * (N + 1), by positivity,
    fun {T φ φ' B P Q P₀ Q₀ ε} hB hG hε hBn hPn hQn => ?_⟩
  rw [← rectangleFieldMap_mulI _ _ (hB.isPuncturedTerm (neckHeight_le T)),
    ← rectangleFieldMap_mulI _ _ (hG.isPuncturedTerm (neckHeight_le T)), mul_assoc]
  refine norm_rectangleFieldMap_sub_le (mulI_field_props d).1 (mulI_field_props d).1
    (hB.isPuncturedTerm (neckHeight_le T)) (hG.isPuncturedTerm (neckHeight_le T))
    (by positivity) fun x hx => ⟨by rw [sub_self, norm_zero]; positivity, ?_⟩
  have hσ := (scale_spec ({0, 2 * (T : ℝ)} : Finset ℝ) x).1.le
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (gluedPotential (T : ℝ) P Q x) _) hσ).trans ?_
  rw [mul_add, add_mul, one_mul, add_comm (N * ε)]
  refine add_le_add (hBn x hx) ?_
  have hpiece : ∀ {U V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {y : ℝ × ℝ},
      y ∈ interior strip →
      scale ({0, 2 * (T : ℝ)} : Finset ℝ) x ≤ scale ({0} : Finset ℝ) y →
      (∀ p ∈ triangleStrip, ‖triangleWeight p • (V p - U p)‖ ≤ ε) →
      scale ({0, 2 * (T : ℝ)} : Finset ℝ) x * ‖U y - V y‖ ≤ N * ε := fun {U V y} hy h hn => by
    have hyt := FarFloer.Signs.interior_strip_subset_triangleStrip hy
    have := hN (fun p => V p - U p) ε y hyt (hn y hyt)
    rw [norm_smul, Real.norm_of_nonneg (scale_spec _ y).1.le] at this
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans this
  by_cases hxT : x.2 ≤ (T : ℝ)
  · simp only [gluedPotential, if_pos hxT]
    exact hpiece hx (scale_pair_le _ x).1 hPn
  · simp only [gluedPotential, if_neg hxT]
    exact hpiece (mem_interior_strip_iff.2 (by
      simpa [complexStrip, equivRealProdCLM_symm_apply] using mem_interior_strip_iff.1 hx))
      (scale_pair_le _ x).2 hQn

/-- **The glued potential turned twice is glued** from the pieces turned by the automorphism. -/
theorem isGluedPotential_doublePotential (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) :
    IsGluedPotential c (-e) a (-b) (rotatePotential (rotatePotential S₂)) (rotatePotential S₁)
      fun T => doublePotential (2 * (T : ℝ)) (gluedPotential (T : ℝ) S₁ S₂) := by
  have hP := hS₂.rotate_two
  have hQ := hS₁.rotate
  have hpot : ∀ᶠ T : NeckLength in atTop, IsRectanglePotential (2 * (T : ℝ)) ![c, -e, a, -b]
      (doublePotential (2 * (T : ℝ)) (gluedPotential (T : ℝ) S₁ S₂)) := by
    filter_upwards [tendsto_neckLength.eventually_ge_atTop (2 * R + 2)] with T hT
    have := isRectanglePotential_doublePotential
      (show 0 < 2 * (T : ℝ) by linarith [(isLongNeck_neckLength T).pos])
      (isRectanglePotential_gluedPotential h₁ h₂ hT hS₁ hS₂)
    rwa [turnedEnds_turnedEnds] at this
  obtain ⟨C₀, K, hC₀, hpatch⟩ := exists_isPatched_gluedPotential d
  obtain ⟨c₀, hc₀, hcut⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  obtain ⟨M, hM0, hM⟩ := FarFloer.Signs.exists_norm_triangleModelMap_sub_le (d := d)
  obtain ⟨N, hN0, hN⟩ := exists_norm_sub_gluedPotential_le d
  set C := max C₀ c₀
  have hC1 : 1 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨hpot, C, fun ε hε => ?_⟩
  set ε₁ := ε / (8 * C * (M + N + 1) + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨R₁, P₀, hP₀, hP₀s, hP₀n⟩ := hP.exists_static_near hε₁0
  obtain ⟨R₂, Q₀, hQ₀, hQ₀s, hQ₀n⟩ := hQ.exists_static_near hε₁0
  obtain ⟨L, hL⟩ := exists_scale_mul_norm_doublePotential_sub_le hS₁ hS₂ h₁ h₂ hε₁0
  filter_upwards [hpot, tendsto_neckLength.eventually_ge_atTop L,
    tendsto_neckLength.eventually_ge_atTop (2 * max R₁ R₂ + 2),
    tendsto_neckLength.eventually_ge_atTop (2 * K / ε)] with T hB hTL hTR hTK
  have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
  have hs₁ := hP₀s.mono (le_max_left R₁ R₂)
  have hs₂ := hQ₀s.mono (le_max_right R₁ R₂)
  have hG := isRectanglePotential_gluedPotential hs₁ hs₂ hTR hP₀ hQ₀
  have hop := hN hB hG hε₁0.le (hL T hTL) hP₀n hQ₀n
  have hcutT := hcut (T : ℝ) (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles (T : ℝ))
  refine (isPatched_of_norm_sub_le (ε := 2 * (M + N + 1) * ε₁)
    (isPatched_mono_const (hpatch hP₀ hQ₀ hs₁ hs₂ T hTR) (le_max_left C₀ c₀)
      (show K / (T : ℝ) ≤ ε / 2 by
        rw [div_le_iff₀ hε] at hTK
        rw [div_le_iff₀ hT0]
        linarith))
    ((hcutT false).2.2.1.trans (le_max_right _ _)) ((hcutT true).2.2.1.trans (le_max_right _ _))
    (hop.trans (by nlinarith)) ?_ ?_).mono ?_
  · refine (hM _ _ _ _ _ _ _ _ ε₁ hP hP₀ hε₁0.le fun p hp => ?_).trans (by nlinarith)
    rw [norm_smul, norm_sub_rev, ← norm_smul]
    exact hP₀n p hp
  · refine (hM _ _ _ _ _ _ _ _ ε₁ hQ hQ₀ hε₁0.le fun p hp => ?_).trans (by nlinarith)
    rw [norm_smul, norm_sub_rev, ← norm_smul]
    exact hQ₀n p hp
  · have h8 : ε₁ * (8 * C * (M + N + 1) + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith

end FloerTheory.RectangleSigns

end
