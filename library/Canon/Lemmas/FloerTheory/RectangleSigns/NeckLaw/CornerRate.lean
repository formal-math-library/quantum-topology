/-
Terms along the scaling of a framed strip as coefficient fields on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.CornerShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.ScaledStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Scaled terms on the triangle

The coordinates of the middle corner of the triangle and of the puncture at zero of the strip
differ by a factor that tends to one.  So, deep at the middle corner, the term along the scaling
read in the coordinates of the triangle is the given one multiplied by two factors tending to one,
and fields that have limits at the three ends keep having them along the scaling.

## Main results

* `FloerTheory.RectangleSigns.isTriangleField_of_endLimits`: fields with limits at the three ends.
* `FloerTheory.RectangleSigns.cornerField_scaledTerm`: the scaled term deep at the middle corner.
* `FloerTheory.RectangleSigns.endLimit_scaledTerm`: its limits at the three ends.
-/

open Complex Set Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured hiding cornerPoint cornerPoint_mem
open FarFloer.Signs (cornerField IsTriangleField scaleBy_conj cornerPoint_mem
  cornerDerivative_ne_zero)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerDerivative halfPlanePoint)
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **Fields with limits at the three ends are coefficient fields** if they are totally real on
the edges. -/
theorem isTriangleField_of_endLimits {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A triangleStrip) (hB : ContDiffOn ℝ ∞ B triangleStrip)
    (hsq : ∀ x ∈ triangleStrip, ∀ v, A x (A x v) = -v)
    (hinj : ∃ k : ℝ, ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hs : ∀ σ : ℤˣ, ∃ a b, EndLimit A a σ ∧ EndLimit B b σ)
    (hc : ∃ a b, EndLimit (A ∘ cornerPoint) a (-1) ∧ EndLimit (cornerField A B) b (-1)) :
    IsTriangleField A B := by
  refine ⟨hA, hB, hsq, hinj, fun σ => ?_, ?_⟩
  · obtain ⟨a, b, ha, hb⟩ := hs σ
    obtain ⟨T, -, -, -, hTA, -⟩ := ha.exists_bounds
    obtain ⟨T', -, -, -, hTB, -⟩ := hb.exists_bounds
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hTA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hTB⟩
  · obtain ⟨a, b, ha, hb⟩ := hc
    obtain ⟨T, -, -, -, hTA, -⟩ := ha.exists_bounds
    obtain ⟨T', -, -, -, hTB, -⟩ := hb.exists_bounds
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hTA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hTB⟩

/-- The exponential at the puncture zero is the point of the half plane. -/
theorem cornerExp_zero (p : ℝ × ℝ) :
    cornerExp 0 (equivRealProdCLM.symm p) = halfPlanePoint p := by
  simp only [cornerExp, halfPlanePoint, equivRealProdCLM_symm_apply]
  push_cast
  ring_nf

/-- The difference from one of the point of the half plane of a point given in the coordinates of
the middle corner. -/
theorem one_sub_halfPlanePoint_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) :
    1 - halfPlanePoint (cornerPoint q) =
      2 * (halfPlanePoint q)⁻¹ / (1 + (halfPlanePoint q)⁻¹) := by
  have h1 := FarFloer.ContactIndependence.add_one_ne_zero hq
  have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  rw [FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq]
  field_simp
  ring

/-- The derivatives of the two coordinates at the middle corner multiply to nearly one. -/
theorem cornerDerivative_mul_cornerDeriv {q : ℝ × ℝ} (hq : q.2 < 0) :
    cornerDerivative q * cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)) =
      (1 + (halfPlanePoint q)⁻¹)⁻¹ := by
  have h1 := FarFloer.ContactIndependence.add_one_ne_zero hq
  have h2 := FarFloer.ContactIndependence.sub_one_ne_zero hq
  have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have h3 : halfPlanePoint q ^ 2 - 1 ≠ 0 := by
    rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
    exact mul_ne_zero h2 h1
  rw [cornerDerivative, cornerDeriv, cornerExp_zero,
    FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq]
  field_simp
  ring

/-- Deep in the middle corner the point is deep at the puncture zero. -/
theorem cornerSize_cornerPoint_lt {q : ℝ × ℝ} (hq : q.2 ≤ -4) :
    cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) < 1 / 512 := by
  set z := (halfPlanePoint q)⁻¹ with hz
  have hn : ‖z‖ ≤ 1 / 80 := by
    rw [hz, norm_inv, FarFloer.ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    refine (Real.exp_le_exp.2 (show π * q.2 ≤ -12 by nlinarith [Real.pi_gt_three])).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      (by nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num)])
  have hq0 : q.2 < 0 := by linarith
  have hd : 79 / 80 ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hpos : 0 < ‖1 + z‖ := by linarith
  rw [cornerSize, cornerExp_zero, normSq_eq_norm_sq, norm_sub_rev,
    one_sub_halfPlanePoint_cornerPoint hq0, norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hle : ‖(2 : ℂ)‖ * ‖z‖ / ‖1 + z‖ ≤ 2 / 79 := by
    rw [h2, div_le_iff₀ hpos]
    nlinarith
  nlinarith [div_nonneg (mul_nonneg (norm_nonneg (2 : ℂ)) (norm_nonneg z)) hpos.le]

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {τ : ℝ}

/-- **Deep in the middle corner** the scaled term read in its coordinates is the given one read
there, times two factors that tend to one. -/
theorem cornerField_scaledTerm {q : ℝ × ℝ} (hq : q.2 ≤ -4)
    (h₁ : ∀ v, K (1, cornerPoint q) (K (1, cornerPoint q) v) = -v)
    (hτ : ∀ v, K (τ, cornerPoint q) (K (τ, cornerPoint q) v) = -v) :
    cornerField (fun x => K (τ, x)) (scaledTerm ({0} : Finset ℝ) K B τ) q =
      (cornerFactor (K (τ, cornerPoint q)) (1 + (halfPlanePoint q)⁻¹)⁻¹).comp
        ((cornerFactor (K (1, cornerPoint q)) (1 + (halfPlanePoint q)⁻¹)).comp
          (cornerField (fun x => K (1, x)) B q)) := by
  have hq0 : q.2 < 0 := by linarith
  have hsz := cornerSize_cornerPoint_lt hq
  have hcut : punctureCut core₀ 0 (cornerPoint q) = 1 :=
    profile_of_le (by norm_num) hsz.le
  have hterm : scaledTerm ({0} : Finset ℝ) K B τ (cornerPoint q) =
      (cornerShift 0 K τ (cornerPoint q)).comp (B (cornerPoint q)) := by
    simp only [scaledTerm, mainCut, Finset.sum_singleton, hcut, sub_self]
    exact (congrArg₂ (· + ·) (zero_smul ℝ (B (cornerPoint q))) (one_smul ℝ _)).trans (zero_add _)
  have hc0 := cornerDerivative_ne_zero (q := q) hq0
  have hprod := cornerDerivative_mul_cornerDeriv hq0
  set k := cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q))
  set c := cornerDerivative q
  set z := (halfPlanePoint q)⁻¹
  have hz : (1 + z) * c = k⁻¹ := by
    have hz0 : 1 + z ≠ 0 := fun h => by
      have h' := FarFloer.Signs.inv_halfPlanePoint_mem_ball hq0
      rw [mem_ball_zero_iff, show (halfPlanePoint q)⁻¹ = -1 from
        eq_neg_of_add_eq_zero_right h] at h'
      simp at h'
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, hprod, mul_inv_cancel₀ hz0]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [cornerField, ContinuousLinearMap.comp_apply, scaleBy_conj, hterm, cornerShift]
  rw [cornerFactor_cornerFactor hτ, cornerFactor_cornerFactor h₁, hprod, hz]

/-- The factor between the two coordinates tends to one. -/
theorem endLimit_one_add_inv_halfPlanePoint :
    EndLimit (fun q => 1 + (halfPlanePoint q)⁻¹) (fun _ => (1 : ℂ)) (-1) ∧
      EndLimit (fun q => (1 + (halfPlanePoint q)⁻¹)⁻¹) (fun _ => (1 : ℂ)) (-1) := by
  have h := FarFloer.Signs.endLimit_inv_halfPlanePoint
  refine ⟨(h.comp_contDiff (Φ := fun z : ℂ => 1 + z) (by fun_prop)).congr_limit
    fun _ _ => by simp, ?_⟩
  refine (h.comp (Φ := fun a : ℝ × ℂ => (1 + a.2)⁻¹) (V := {a | 1 + a.2 ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) (fun a ha => ?_) fun _ _ => by simp).congr_limit
      fun _ _ => by simp
  exact ((contDiffAt_const.add contDiffAt_snd).inv ha.2).contDiffWithinAt

/-- A factor by numbers tending to one tends to the identity. -/
theorem endLimit_cornerFactor {a : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : EndLimit a l (-1)) {z : ℝ × ℝ → ℂ}
    (hz : EndLimit z (fun _ => (1 : ℂ)) (-1)) :
    EndLimit (fun q => cornerFactor (a q) (z q))
      (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) (-1) := by
  refine ((ha.prodMk hz).comp_contDiff
    (Φ := fun w : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ℂ => cornerFactor w.1 w.2)
    (((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const).sub
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_fst))).congr_limit fun s _ => ?_
  ext v : 1
  simp [Punctured.cornerFactor_apply]

/-- **Deep in the middle corner the scaled term keeps the limit of the given one.** -/
theorem endLimit_cornerField_scaledTerm
    (hsq : ∀ σ ∈ ({1, τ} : Set ℝ), ∀ x ∈ triangleStrip, ∀ v, K (σ, x) (K (σ, x) v) = -v)
    {a₁ aτ b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h₁ : EndLimit (fun q => K (1, cornerPoint q)) a₁ (-1))
    (hτ : EndLimit (fun q => K (τ, cornerPoint q)) aτ (-1))
    (hb : EndLimit (cornerField (fun x => K (1, x)) B) b (-1)) :
    EndLimit (cornerField (fun x => K (τ, x)) (scaledTerm ({0} : Finset ℝ) K B τ)) b (-1) := by
  obtain ⟨hz, hz'⟩ := endLimit_one_add_inv_halfPlanePoint
  refine (((endLimit_cornerFactor hτ hz').mul ((endLimit_cornerFactor h₁ hz).mul hb)).congr
    (T₀ := 4) fun q hq hT => ?_).congr_limit fun s _ => ?_
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have hp := (cornerPoint_mem hq (by linarith : q.2 < 0)).1
    rw [cornerField_scaledTerm (by linarith) (hsq 1 (by simp) _ hp) (hsq τ (by simp) _ hp)]
    rfl
  · ext v : 1
    simp [mul_apply_eq_comp]

/-- Away from heights less than one in absolute value the scaled term is the given one. -/
theorem scaledTerm_zero_of_far {x : ℝ × ℝ} (hx : 1 ≤ |x.2|) :
    scaledTerm ({0} : Finset ℝ) K B τ x = B x := by
  refine scaledTerm_of_far fun c hc => ?_
  obtain rfl := Finset.mem_singleton.1 hc
  refine le_trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 4) (not_lt.1 fun h => ?_)
  have h' := abs_sub_lt_of_cornerSize_lt h
  simp only [equivRealProdCLM_symm_apply] at h'
  simp at h'
  linarith

/-- **At the ends of the strip the scaled term keeps the limit of the given one.** -/
theorem endLimit_scaledTerm {σ : ℤˣ} {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hb : EndLimit B b σ) : EndLimit (scaledTerm ({0} : Finset ℝ) K B τ) b σ :=
  hb.congr (T₀ := 1) fun p _ hT => scaledTerm_zero_of_far (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT
    · exact hT.trans (le_abs_self _)
    · exact le_abs.2 (Or.inr (by linarith)))

/-- The derivative of the coordinate at the puncture zero is smooth on the triangle. -/
theorem contDiffOn_cornerDeriv_zero :
    ContDiffOn ℝ ∞ (fun x => cornerDeriv 0 (equivRealProdCLM.symm x)) triangleStrip := by
  have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ => cornerExp 0 (equivRealProdCLM.symm x) :=
    ((by unfold cornerExp; fun_prop : ContDiff ℂ ∞ (cornerExp 0)).restrict_scalars ℝ).comp
      equivRealProdCLM.symm.contDiff
  refine (hE.contDiffOn.mul (((contDiff_const (c := (1 : ℂ))).sub hE).contDiffOn.inv
    fun x hx => ?_)).congr fun x _ => div_eq_mul_inv _ _
  exact sub_ne_zero.2 fun e => ((Set.ext_iff.1 puncturedStrip_zero x).2 hx).2 0
    (Finset.mem_singleton_self 0) (by simp [cornerSize, ← e])

/-- **The scaled term is smooth** on the triangle. -/
theorem contDiffOn_scaledTerm_zero (hK : ∀ σ ∈ ({1, τ} : Set ℝ),
      ContDiffOn ℝ ∞ (fun x => K (σ, x)) triangleStrip) (hB : ContDiffOn ℝ ∞ B triangleStrip) :
    ContDiffOn ℝ ∞ (scaledTerm ({0} : Finset ℝ) K B τ) triangleStrip := by
  have hd := contDiffOn_cornerDeriv_zero
  have hne : ∀ x ∈ triangleStrip, cornerDeriv 0 (equivRealProdCLM.symm x) ≠ 0 := fun x hx =>
    cornerDeriv_ne_zero (C := ({0} : Finset ℝ)) (Finset.mem_singleton_self 0)
      (puncturedStrip_zero.symm ▸ hx)
  have hfac : ∀ {σ : ℝ}, σ ∈ ({1, τ} : Set ℝ) → ∀ {k : ℝ × ℝ → ℂ},
      ContDiffOn ℝ ∞ k triangleStrip →
      ContDiffOn ℝ ∞ (fun x => cornerFactor (K (σ, x)) (k x)) triangleStrip :=
    fun {σ} hσ {k} hk => ((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul (hK σ hσ))
  have h := ((contDiff_mainCut (contDiff_profile (1 / 512 : ℝ) (1 / 256))
    ({0} : Finset ℝ)).contDiffOn.smul hB).add
      ((contDiff_punctureCut (contDiff_profile (1 / 512 : ℝ) (1 / 256)) 0).contDiffOn.smul
        (((hfac (σ := τ) (by simp) hd).clm_comp
          (hfac (σ := 1) (by simp) (hd.inv hne))).clm_comp hB))
  refine h.congr fun x _ => ?_
  simp only [scaledTerm, Finset.sum_singleton, cornerShift]
  rfl

end FloerTheory.RectangleSigns

end
