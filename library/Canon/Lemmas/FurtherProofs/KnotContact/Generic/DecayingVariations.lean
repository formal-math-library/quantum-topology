/-
Variations of the structure decay at the ends of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactFields
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets

/-!
# Decaying variations

At its ends a disc tends to the planes over the lines of the Reeb flow, and there the variations of
a cylindrical structure are zero.  So the changes of the equation lie in the weighted spaces, with
one bound for all variations of a family.

## Main results

* `KnotContact.IsVariationFamily.exists_memLp`
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (fibreScaling)
open Gluing (endWeight)
open ScaledHalfPlane (area scale)

variable {K : SpaceKnot} {p : Space} {T : FramedTarget} {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

/-- A cylinder over a chord is tangent to the plane over the line of the chord. -/
theorem LinkChord.fderiv_cylinder_mem_reebPlane (c : LinkChord K p) (b : Bool) (w v : ℂ) :
    fderiv ℝ (c.cylinder b) w v ∈ reebPlane (c.cylinder b w) := by
  have h (w v : ℂ) : fderiv ℝ (flowCylinder c.start c.length) w v ∈
      reebPlane (flowCylinder c.start c.length w) := by
    rw [fderiv_flowCylinder, mem_reebPlane]
    refine ⟨c.length / Real.pi * v.im * (Real.exp (c.length / Real.pi * w.re))⁻¹, _,
      Prod.ext ?_ rfl⟩
    simp [flowCylinder, smul_smul]
  cases b
  · exact h w v
  · have h2 := ((contDiff_flowCylinder c.start c.length).differentiable (by simp)
      (Real.pi * Complex.I - w)).hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub _)
    rw [show fderiv ℝ (c.cylinder true) w = _ from h2.fderiv]
    exact h _ _

variable (J x) in
/-- The contact part of the vector to which a variation of `J` is applied, for the derivative `A` at
the point `x`, moved to the point with the unit covector. -/
def contactTerm (A : ℂ →L[ℝ] Phase) : ℂ →L[ℝ] Phase :=
  (fibreScaling ‖x.2‖⁻¹).comp ((contactPart x).comp
    (A - (J x).comp (A.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I))))

theorem contactTerm_apply (A : ℂ →L[ℝ] Phase) (ζ : ℂ) : contactTerm J x A ζ =
    scaleFibre ‖x.2‖⁻¹ (contactPart x (A ζ - J x (A (Complex.I * ζ)))) :=
  rfl

private theorem norm_scaleFibre_snd {c : ℝ} (hc : 0 < c) (x : Phase) :
    ‖(scaleFibre c x).2‖ = c * ‖x.2‖ := by
  rw [show (scaleFibre c x).2 = c • x.2 from rfl, norm_smul, Real.norm_of_nonneg hc.le]

/-- The term does not change in the symplectisation. -/
theorem contactTerm_scaleFibre (hJ : IsCylindrical J) {c : ℝ} (hc : 0 < c) (hx : x.2 ≠ 0)
    (A : ℂ →L[ℝ] Phase) :
    contactTerm J (scaleFibre c x) ((fibreScaling c).comp A) = contactTerm J x A := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have h2 (v w : Phase) : scaleFibre c v - scaleFibre c w = scaleFibre c (v - w) :=
    Prod.ext rfl (smul_sub _ _ _).symm
  have h3 (v : Phase) : J (scaleFibre c x) (scaleFibre c v) = scaleFibre c (J x v) :=
    hJ.apply_scale x c hx hc v
  rw [contactTerm_apply, contactTerm_apply]
  change scaleFibre ‖(scaleFibre c x).2‖⁻¹ (contactPart (scaleFibre c x)
      (scaleFibre c (A ζ) - J (scaleFibre c x) (scaleFibre c (A (Complex.I * ζ))))) = _
  rw [h3, h2, contactPart_scaleFibre hc.ne', norm_scaleFibre_snd hc, scaleFibre_scaleFibre, mul_inv,
    show c⁻¹ * ‖x.2‖⁻¹ * c = ‖x.2‖⁻¹ by field_simp]

private theorem contDiff_fibreScaling : ContDiff ℝ ∞ fibreScaling := by
  have h : fibreScaling = fun c => fibreScaling 0 + c • (fibreScaling 1 - fibreScaling 0) :=
    funext fun c => ContinuousLinearMap.ext fun v => Prod.ext (by simp [fibreScaling])
      (by simp [fibreScaling])
  rw [h]
  fun_prop

/-- The term is smooth. -/
theorem contDiffOn_contactTerm (hJ : IsCylindrical J) : ContDiffOn ℝ ∞
    (fun q : Phase × (ℂ →L[ℝ] Phase) × Unit => contactTerm J q.1 q.2.1) {q | q.1.2 ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun q : Phase × (ℂ →L[ℝ] Phase) × Unit => ‖q.1.2‖) {q | q.1.2 ≠ 0} :=
    contDiffOn_fst.snd.norm ℝ fun q hq => hq
  have hfst : MapsTo Prod.fst {q : Phase × (ℂ →L[ℝ] Phase) × Unit | q.1.2 ≠ 0} {x | x.2 ≠ 0} :=
    fun q hq => hq
  have h4 : ContDiffOn ℝ ∞ (fun q : Phase × (ℂ →L[ℝ] Phase) × Unit => q.2.1) {q | q.1.2 ≠ 0} :=
    contDiffOn_snd.fst
  exact (contDiff_fibreScaling.comp_contDiffOn (hn.inv fun q hq => norm_ne_zero_iff.2 hq)).clm_comp
    ((contDiffOn_contactPart.comp contDiffOn_fst hfst).clm_comp (h4.sub
      ((hJ.contDiffOn.comp contDiffOn_fst hfst).clm_comp (h4.clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ Complex.I))))))

/-- On a cylinder over a chord the term is zero. -/
theorem contactTerm_cylinder (hJ : IsCylindrical J) (c : LinkChord K p) (b : Bool) (w : ℂ) :
    contactTerm J (c.cylinder b w) (fderiv ℝ (c.cylinder b) w) = 0 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have h5 := (c.isCylinderMap b).2.1 w
  have h6 := c.fderiv_cylinder_mem_reebPlane b w
  rw [contactTerm_apply, (contactPart_eq_zero_iff h5).2
    (sub_mem (h6 _) (hJ.apply_mem_reebPlane h5 (h6 _)))]
  exact Prod.ext rfl (smul_zero _)

/-- The term in another coordinate of the domain. -/
theorem norm_contactTerm_mul_le (A : ℂ →L[ℝ] Phase) {a : ℂ} (ha : a ≠ 0) :
    ‖contactTerm J x A‖ * ‖a‖ ≤
      ‖contactTerm J x (A.comp (ContinuousLinearMap.mul ℝ ℂ a))‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [← le_div_iff₀ ha']
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  have h1 : contactTerm J x A ζ =
      contactTerm J x (A.comp (ContinuousLinearMap.mul ℝ ℂ a)) (a⁻¹ * ζ) := by
    rw [contactTerm_apply, contactTerm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    rw [mul_inv_cancel_left₀ ha, mul_left_comm a, mul_inv_cancel_left₀ ha]
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [norm_mul, norm_inv]
  ring

variable (T x) in
/-- The inverse frame at the point with the unit covector. -/
def unitFrame : Phase →L[ℝ] Vec :=
  (T.frame x).inverse.comp (fibreScaling ‖x.2‖)

/-- The inverse frame at the points with unit covectors is smooth. -/
theorem contDiffOn_unitFrame (hT : T.IsComplex) : ContDiffOn ℝ ∞ (unitFrame T) {x | x.2 ≠ 0} :=
  (hT.contDiffOn_inverse contDiffOn_id fun _ hx => hx).clm_comp
    (contDiff_fibreScaling.comp_contDiffOn (contDiffOn_snd.norm ℝ fun _ hx => hx))

/-- The bound for the change of the equation. -/
theorem norm_inverse_variation_le (hJ : IsCylindrical J) {W : Phase → Phase →L[ℝ] Phase}
    (hW : IsContactVariation J W) (hx : x.2 ≠ 0) {C : ℝ} (hC : ‖W (scaleFibre ‖x.2‖⁻¹ x)‖ ≤ C)
    (A : ℂ →L[ℝ] Phase) :
    ‖(T.frame x).inverse (W x (A 1 - J x (A Complex.I)))‖ ≤
      C * (‖unitFrame T x‖ * ‖contactTerm J x A‖) := by
  set v := A 1 - J x (A Complex.I)
  have h0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h1 : W x v = W x (contactPart x v) := by
    rw [← sub_eq_zero, ← map_sub, hW.apply_eq_zero hJ hx (sub_contactPart_mem x v)]
  have h2 (y : Phase) : scaleFibre ‖x.2‖ (scaleFibre ‖x.2‖⁻¹ y) = y := scaleFibre_inv h0.ne' y
  have h3 := hW.apply_scale (scaleFibre ‖x.2‖⁻¹ x) ‖x.2‖ (smul_ne_zero (inv_ne_zero h0.ne') hx) h0
    (scaleFibre ‖x.2‖⁻¹ (contactPart x v))
  rw [h2, h2] at h3
  have h4 : (T.frame x).inverse (W x v) =
      unitFrame T x (W (scaleFibre ‖x.2‖⁻¹ x) (contactTerm J x A 1)) := by
    rw [h1, h3, contactTerm_apply, mul_one]
    rfl
  rw [h4]
  calc _ ≤ ‖unitFrame T x‖ * (‖W (scaleFibre ‖x.2‖⁻¹ x)‖ * (‖contactTerm J x A‖ * ‖(1 : ℂ)‖)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (norm_nonneg _))
    _ = ‖W (scaleFibre ‖x.2‖⁻¹ x)‖ * (‖unitFrame T x‖ * ‖contactTerm J x A‖) := by
        rw [norm_one]
        ring
    _ ≤ _ := by gcongr

/-- **Ends.**  At an end of a disc the change of the equation tends to zero. -/
theorem exists_norm_unitFrame_mul_le (hT : T.IsComplex) (hi : T.IsInvariant) (hJ : IsCylindrical J)
    (c : LinkChord K p) (b : Bool) {u : ℂ → Phase} {a σ R : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u a σ (c.cylinder b)) :
    ∃ κ > (0 : ℝ), ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ σ * w.re →
      ‖‖unitFrame T (u (a + Complex.exp w))‖ * ‖contactTerm J (u (a + Complex.exp w))
        (fderivWithin ℝ u upperHalf (a + Complex.exp w))‖‖ * ‖Complex.exp w‖ ≤
          C * Real.exp (-κ * (σ * w.re)) := by
  obtain ⟨κ, hκ, C, N, hC⟩ := isExpDecaying_comp_fderivWithin (E := Unit)
    (contDiffOn_contactTerm hJ) (fun c x A _ hc hx => contactTerm_scaleFibre hJ hc hx A)
    (c.isCylinderMap b) hσ hu h (e := fun _ => 0) (fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by
      rw [iteratedFDerivWithin_fun_zero]; simp⟩) contDiffOn_const 0
  have hF := contDiffOn_unitFrame hT
  obtain ⟨κ', hκ', C', N', hC'⟩ := isExpDecaying_comp hF (fun c x hc hx => by
    refine ContinuousLinearMap.ext fun v => ?_
    change (T.frame (scaleFibre c x)).inverse (scaleFibre ‖(scaleFibre c x).2‖ v) = _
    rw [norm_scaleFibre_snd hc, ← scaleFibre_scaleFibre, hT.inverse_scaleFibre hi hc hx]
    rfl) (c.isCylinderMap b) hσ hu h 0
  have hc := c.isCylinderMap b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    (f := fun θ : ℝ => unitFrame T (c.cylinder b (θ * Complex.I)))
    (hF.continuousOn.comp (hc.1.continuous.comp (by fun_prop)).continuousOn fun θ _ => hc.2.1 _)
  refine ⟨κ, hκ, (M + |C'|) * C, max (max N (R + 1)) (max N' 0), fun w hw hN => ?_⟩
  have hN1 : N ≤ σ * w.re := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : R + 1 ≤ σ * w.re := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N' ≤ σ * w.re := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : 0 ≤ σ * w.re := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have h1 := hC w hw hN1
  have h2 := hC' w hw hN3
  rw [norm_iteratedFDerivWithin_zero] at h1 h2
  rw [contactTerm_cylinder hJ, sub_zero] at h1
  have hd : DifferentiableWithinAt ℝ (fun w => u (a + Complex.exp w)) endStrip w :=
    (contDiffWithinAt_of_end hu hw (by linarith)).differentiableWithinAt (by simp)
  rw [show fderivWithin ℝ (fun w => u (a + Complex.exp w)) endStrip w =
      (fderivWithin ℝ u upperHalf (a + Complex.exp w)).comp
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) from
    ContinuousLinearMap.ext fun v => fderivWithin_comp_exp hw hd v] at h1
  have h3 : ‖unitFrame T (u (a + Complex.exp w))‖ ≤ M + |C'| := by
    have h4 : C' * Real.exp (-κ' * (σ * w.re)) ≤ |C'| :=
      (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_nonneg _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith)))
    have h5 := norm_le_norm_add_norm_sub' (unitFrame T (u (a + Complex.exp w)))
      (unitFrame T (c.cylinder b (w.im * Complex.I)))
    have h6 := hM w.im hw
    linarith
  rw [norm_mul, norm_norm, norm_norm, mul_assoc, mul_assoc]
  exact mul_le_mul h3 ((norm_contactTerm_mul_le _ (Complex.exp_ne_zero w)).trans h1)
    (by positivity) ((norm_nonneg _).trans h3)

/-- Fields that decay in the coordinates of the strip lie in `L⁴` for small weights. -/
theorem exists_memLp_scale_mul_norm {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
    {F : Type*} [NormedAddCommGroup F] {A : ℂ → F} (hA : ContinuousOn A (upperHalf \ X))
    (h : ∀ i, ∃ κ > (0 : ℝ), ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ -1 * w.re →
      ‖A (P.puncture i + Complex.exp w)‖ * ‖Complex.exp w‖ ≤ C * Real.exp (-κ * (-1 * w.re)))
    (h' : ∃ κ > (0 : ℝ), ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ 1 * w.re →
      ‖A ((0 : ℝ) + Complex.exp w)‖ * ‖Complex.exp w‖ ≤ C * Real.exp (-κ * (1 * w.re))) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, MemLp (fun z => scale X z * ‖A z‖) 4 (area X (endWeight X δ δ)) := by
  have hn (z : ℂ) : ‖scale X z * ‖A z‖‖ = scale X z * ‖A z‖ :=
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg _))
  suffices h0 : (∀ i, ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ -w.re →
      ‖scale X (P.puncture i + Complex.exp w) * ‖A (P.puncture i + Complex.exp w)‖‖ ≤
        C * Real.exp (κ * w.re)) ∧ ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ w.re →
      ‖scale X (Complex.exp w) * ‖A (Complex.exp w)‖‖ ≤ C * Real.exp (-κ * w.re) by
    obtain ⟨δ₀, hδ₀, h⟩ := exists_memLp_endWeight hX
      ((ScaledHalfPlane.continuousOn_scale hX.1).mul hA.norm) h0.1 h0.2
    exact ⟨δ₀, hδ₀, fun δ hδ => h δ hδ δ (by rw [abs_of_pos hδ.1]; exact hδ.2)⟩
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨κ, hκ, C, N, hC⟩ := h i
    refine ⟨κ, hκ, C, N, fun w hw hN => ?_⟩
    have h2 : scale X (P.puncture i + Complex.exp w) ≤ ‖Complex.exp w‖ := by
      have := ScaledHalfPlane.scale_le (X := X) (z := P.puncture i + Complex.exp w)
        ((hX.2 _).2 ⟨i, rfl⟩) (by simp [Complex.exp_ne_zero])
      rwa [add_sub_cancel_left] at this
    rw [hn]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_comm]
    refine (hC w hw (by linarith)).trans_eq ?_
    congr 2
    ring
  · obtain ⟨κ, hκ, C, N, hC⟩ := h'
    obtain ⟨a, ha⟩ := hX.1.1
    refine ⟨κ, hκ, (1 + ‖a‖) * C, max N (1 + ‖a‖), fun w hw hN => ?_⟩
    have h1 := hC w hw (by linarith [(le_max_left _ _).trans hN])
    rw [Complex.ofReal_zero, zero_add] at h1
    have h3 : 1 + ‖a‖ ≤ ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      linarith [(le_max_right _ _).trans hN, Real.add_one_le_exp w.re]
    have h2 : scale X (Complex.exp w) ≤ (1 + ‖a‖) * ‖Complex.exp w‖ := by
      refine (ScaledHalfPlane.scale_le ha fun h => ?_).trans ((norm_sub_le _ _).trans ?_)
      · rw [h] at h3
        linarith
      · nlinarith [norm_nonneg a]
    rw [hn]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_assoc, mul_comm ‖Complex.exp w‖, ← one_mul w.re]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The mark outside the half plane and the punctures of a disc. -/
theorem LinkDisc.isMarkedBy (D : LinkDisc K p J) :
    (DiscProblem.mk D.arity D.puncture 0 0 0 0 0).IsMarkedBy
      (insert (-Complex.I) (Finset.univ.image fun i => (D.puncture i : ℂ))) := by
  refine ⟨⟨⟨_, Finset.mem_insert_self _ _⟩, fun a ha => ?_⟩, fun a => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact (Complex.ofReal_im _).le
  · have h : (a : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
    simp [h, eq_comm]

/-- The bound for the changes of the equation lies in the weighted spaces. -/
theorem LinkDisc.exists_memLp_contactTerm {J' : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    (D : LinkDisc K p J') :
    let X : Finset ℂ := insert (-Complex.I) (Finset.univ.image fun i => (D.puncture i : ℂ))
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, MemLp (fun z => scale X z *
      ‖‖unitFrame (linkTarget K p J') (D.toFun z)‖ *
        ‖contactTerm J (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z)‖‖) 4
      (area X (endWeight X δ δ)) := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hi := isInvariant_linkTarget (K := K) (p := p) D.cylindrical
  have hX := D.isMarkedBy
  have h1 := (contDiffOn_unitFrame hT).continuousOn.comp D.contDiffOn.continuousOn D.fibre_ne_zero
  have h2 := (contDiffOn_contactTerm hJ).continuousOn.comp (D.contDiffOn.continuousOn.prodMk
    ((contDiffOn_fderivWithin D.contDiffOn).continuousOn.prodMk (continuousOn_const (c := ()))))
    fun z hz => D.fibre_ne_zero z hz
  refine exists_memLp_scale_mul_norm hX (by rw [hX.sdiff_eq]; exact h1.norm.mul h2.norm)
    (fun i => ?_) ?_
  · obtain ⟨R, -, hu⟩ := D.isDisc.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by norm_num)
    exact exists_norm_unitFrame_mul_le hT hi hJ _ _ (.inr rfl) hu (D.asymptotic i)
  · obtain ⟨R, -, hu⟩ := D.isDisc.exists_contDiffOn_exp 0 (σ := 1) one_ne_zero
    exact exists_norm_unitFrame_mul_le hT hi hJ _ _ (.inl rfl) hu D.asymptotic_top

/-- **Variations decay at the ends** of a disc, since its derivatives tend to the planes over the
lines of the Reeb flow, where the variations are zero. -/
theorem IsVariationFamily.exists_memLp {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {O : Set Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}
    (hμ : IsVariationFamily J O μ) {t : Parameters} (D : LinkDisc K p (vary J (combine μ t))) :
    let X : Finset ℂ := insert (-Complex.I) (Finset.univ.image fun i => (D.puncture i : ℂ))
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ g : ℂ → ℝ, MemLp g 4 (area X (endWeight X δ δ)) ∧
      ∀ i, ∀ z ∈ upperHalf \ X,
        scale X z * ‖(complexFrame (vary J (combine μ t)) (D.toFun z)).inverse (μ i (D.toFun z)
          (fderivWithin ℝ D.toFun upperHalf z 1 -
            J (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z Complex.I)))‖ ≤ g z := by
  intro X
  obtain ⟨C, hC0, hC⟩ := hμ.bound.exists_norm_le
  obtain ⟨δ₀, hδ₀, h⟩ := D.exists_memLp_contactTerm hJ
  refine ⟨δ₀, hδ₀, fun δ hδ => ⟨_, (h δ hδ).const_mul C, fun i z hz => ?_⟩⟩
  have hz0 := D.fibre_ne_zero z (D.isMarkedBy.sdiff_eq ▸ hz)
  have h1 : ‖(scaleFibre ‖(D.toFun z).2‖⁻¹ (D.toFun z)).2‖ = 1 := norm_smul_inv_norm hz0
  rw [norm_mul, norm_norm, norm_norm, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (norm_inverse_variation_le (T := linkTarget K p _) hJ
    (hμ.isContactVariation i) hz0 (hC i _ ?_) _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [mem_ofPred_eq, h1]
  norm_num

end KnotContact
