/-
Ends given by tame paths of frames are invertible.
-/
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndStrip
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TamePath

/-!
# The ends of tame paths

If `ζ` solves the translation invariant equation with the term of a tame path `E`, then `η = E ζ`
solves the equation for the structures `J = E i E⁻¹`, with values in transverse Lagrangian subspaces
on the two edges.  In suitable coordinates these consist of the real and of the imaginary vectors,
and the operator for `J` is bijective.

## Main results

* `ScaledHalfPlane.IsTamePath.isInvertibleEnd`: tame paths give invertible ends.
-/

open Set
open scoped ContDiff
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TorusChart

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {E : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

theorem IsTamePath.injective (hE : IsTamePath E) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    Function.Injective (E θ) := (injective_iff_map_eq_zero _).2 fun v hv => by
  by_contra h
  have := hE.tame θ hθ v h
  simp [hv] at this

theorem IsTamePath.exists_equiv (hE : IsTamePath E) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ∃ e : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ), (e : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) = E θ :=
  ⟨(LinearEquiv.ofInjectiveEndo (E θ).toLinearMap (hE.injective hθ)).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem IsTamePath.contDiffOn_inverse (hE : IsTamePath E) :
    ContDiffOn ℝ ∞ (fun θ => (E θ).inverse) (Icc 0 Real.pi) := fun θ hθ => by
  obtain ⟨e, he⟩ := hE.exists_equiv hθ
  exact (he ▸ contDiffAt_map_inverse e : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
    (E θ)).comp_contDiffWithinAt θ (hE.contDiffOn θ hθ)

theorem IsTamePath.continuousOn_twistTerm (hE : IsTamePath E) :
    ContinuousOn (twistTerm E) (Icc 0 Real.pi) :=
  (hE.contDiffOn_inverse.continuousOn.clm_comp (hE.contDiffOn.continuousOn_derivWithin
    (uniqueDiffOn_Icc Real.pi_pos) (by simp))).const_smul Complex.I

/-- Linear coordinates in which the real vectors at the two ends of a tame path are the real and the
imaginary ones. -/
theorem IsTamePath.exists_coordinates (hE : IsTamePath E) :
    ∃ P : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (∀ v w, standardForm d (P v) (P w) = standardForm d v w) ∧
      (∀ v, coordIm d (P (E Real.pi v)) = 0 ↔ v ∈ CR.realSubspace d) ∧
      ∀ v, coordRe d (P (E 0 v)) = 0 ↔ v ∈ CR.realSubspace d := by
  have hπ := Real.pi_pos.le
  have hinj0 := hE.injective (left_mem_Icc.2 hπ)
  have hinj1 := hE.injective (right_mem_Icc.2 hπ)
  have hr (v) : Gauge.realPart d v ∈ CR.realSubspace d := fun k => Complex.ofReal_im _
  have hi (v) : Gauge.imagPart d v ∈ CR.realSubspace d := fun k => Complex.ofReal_im _
  have hr0 {v} (h : Gauge.realPart d v = 0) : coordRe d v = 0 :=
    funext fun k => Complex.ofReal_eq_zero.1 (congrFun h k)
  have hi0 {v} (h : Gauge.imagPart d v = 0) : coordIm d v = 0 :=
    funext fun k => Complex.ofReal_eq_zero.1 (congrFun h k)
  let S : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
    (E Real.pi).comp (Gauge.realPart d) + (E 0).comp (Gauge.imagPart d)
  have hS (v) : S v = E Real.pi (Gauge.realPart d v) + E 0 (Gauge.imagPart d v) := rfl
  have hre {v} (hv : coordIm d v = 0) : S v = E Real.pi v := by
    have h1 : Gauge.imagPart d v = 0 := funext fun k => Complex.ofReal_eq_zero.2 (congrFun hv k)
    have h2 : Gauge.realPart d v = v := funext fun k => Complex.ext rfl (congrFun hv k).symm
    rw [hS, h1, h2, map_zero, add_zero]
  have him {v} (hv : coordRe d v = 0) : S v = E 0 (Gauge.imagPart d v) := by
    have h1 : Gauge.realPart d v = 0 := funext fun k => Complex.ofReal_eq_zero.2 (congrFun hv k)
    rw [hS, h1, map_zero, zero_add]
  have hinj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h0 := hE.transverse (-Gauge.imagPart d v) (neg_mem (hi v)) (Gauge.realPart d v) (hr v) (by
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_left hv)
    have h1 := hi0 (neg_eq_zero.1 h0)
    rw [hre h1] at hv
    exact (injective_iff_map_eq_zero _).1 hinj1 _ hv
  let Q := (LinearEquiv.ofInjectiveEndo S.toLinearMap hinj).toContinuousLinearEquiv
  have hQ (v) : Q v = S v := rfl
  obtain ⟨P, hP, hP', hform⟩ := exists_normalForm (form := (standardForm d).bilinearComp S S)
    (fun v w => standardForm_skew _ _)
    (fun v w hv hw => by
      rw [ContinuousLinearMap.bilinearComp_apply, hre hv, hre hw]
      exact (hE.lagrangian _ (coordIm_eq_zero_iff.1 hv) _ (coordIm_eq_zero_iff.1 hw)).2)
    (fun v w hv hw => by
      rw [ContinuousLinearMap.bilinearComp_apply, him hv, him hw]
      exact (hE.lagrangian _ (hi v) _ (hi w)).1)
    fun w hw => ⟨Q.symm (Complex.I • S w), by
      rw [ContinuousLinearMap.bilinearComp_apply, ← hQ, Q.apply_symm_apply, standardForm_skew,
        neg_ne_zero]
      exact (standardForm_pos fun h => hw (hinj (h.trans (map_zero S).symm))).ne'⟩
  let R := (P.trans Q).symm
  have hR (v) : S (P (R v)) = v := (P.trans Q).apply_symm_apply v
  refine ⟨R, fun v w => ?_, fun v => ?_, fun v => ?_⟩
  · rw [← hform, ContinuousLinearMap.bilinearComp_apply, hR, hR]
  · rw [← hP]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hinj1 ((hre h).symm.trans (hR _)) ▸ coordIm_eq_zero_iff.1 h
    · have h' := coordIm_eq_zero_iff.2 h
      rwa [hinj ((hR _).trans (hre h').symm)]
  · rw [← hP']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hinj0 ((him h).symm.trans (hR _)) ▸ hi _
    · have h' : coordRe d (Complex.I • v) = 0 := coordRe_eq_zero_iff.2 fun k => by simpa using h k
      have h'' : Gauge.imagPart d (Complex.I • v) = v := funext fun k =>
        Complex.ext (by simp) (by simpa using (h k).symm)
      rwa [hinj ((hR _).trans ((him h').trans (congrArg _ h'')).symm)]

/-- A path, as a field on the strip. -/
private theorem static_props {g : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => g x.1) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderivWithin ℝ (fun x : ℝ × ℝ => g x.1)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x =
          (fderivWithin ℝ g (Icc 0 1) x.1).comp (.fst ℝ ℝ ℝ)) ∧
      ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖g x.1‖ ≤ C ∧
        ‖fderivWithin ℝ (fun x : ℝ × ℝ => g x.1) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x‖ ≤ C := by
  have hmaps : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (Icc (0 : ℝ) 1) :=
    fun x hx => hx.1
  have hd : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderivWithin ℝ (fun x : ℝ × ℝ => g x.1)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x =
        (fderivWithin ℝ g (Icc 0 1) x.1).comp (.fst ℝ ℝ ℝ) := fun x hx =>
    ((hg.differentiableOn (by simp) x.1 hx.1).hasFDerivWithinAt.comp x
      hasFDerivWithinAt_fst hmaps).fderivWithin (TR.uniqueDiffOn_stripSet x hx)
  refine ⟨hg.comp contDiff_fst.contDiffOn hmaps, hd, ?_⟩
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  refine ⟨max a (b * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖), fun x hx =>
    ⟨(ha _ hx.1).trans (le_max_left _ _), ?_⟩⟩
  rw [hd x hx]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hb _ hx.1) (norm_nonneg _))).trans (le_max_right _ _)

/-- A path of real linear maps that is real at the two ends carries the Cauchy-Riemann operator to
the one of the structures `g i g⁻¹`. -/
private theorem bijective_of_static {g g' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) (hg' : ContDiffOn ℝ ∞ g' (Icc 0 1))
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, g' s (g s v) = v ∧ g s (g' s v) = v)
    (h0 : ∀ v, g 0 v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d)
    (h1 : ∀ v, g 1 v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d)
    {A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      B x = (g' x.1).comp (derivWithin g (Icc 0 1) x.1 + A.comp (g x.1)))
    (h : Function.Bijective (TR.linOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := 4)
      (fun x => (g x.1).comp ((Gauge.mulI d).comp (g' x.1))) fun _ => A)) :
    Function.Bijective (CR.crOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := 4) B) := by
  obtain ⟨hs, hd, C, hC⟩ := static_props hg
  obtain ⟨hs', hd', C', hC'⟩ := static_props hg'
  let J : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun x =>
    (g x.1).comp ((Gauge.mulI d).comp (g' x.1))
  have hJ : ContinuousOn J (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hs.continuousOn.clm_comp (continuousOn_const.clm_comp hs'.continuousOn)
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn.clm_comp
    ((continuousOn_const (c := Gauge.mulI d)).clm_comp hg'.continuousOn))
  obtain ⟨e, e', S, hS, ⟨D, hD⟩, hSx, he⟩ := TR.exists_structureGaugeEquiv (p := 4)
    (G := fun x => g x.1) (G' := fun x => g' x.1) (J := J)
    (J' := fun _ => Gauge.mulI d) (A := fun _ => A)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    hs hs' (fun x hx v => hinv _ hx.1 v)
    (fun x hx v => by simp only [J, ContinuousLinearMap.comp_apply, (hinv _ hx.1 _).1])
    (C := max C C') (fun x hx => ⟨(hC x hx).1.trans (le_max_left _ _),
      (hC x hx).2.trans (le_max_left _ _)⟩)
    (fun x hx => ⟨(hC' x hx).1.trans (le_max_right _ _), (hC' x hx).2.trans (le_max_right _ _)⟩)
    (fun _ => h0) (fun _ => h1) hJ continuousOn_const continuousOn_const
    ⟨max b (max ‖Gauge.mulI d‖ ‖A‖), fun x hx => ⟨(hb x.1 hx.1).trans
      (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩⟩
  have hSB : EqOn S B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun x hx => by
    rw [hSx, hB x hx, hd x hx]
    simp [fderivWithin_derivWithin]
  rw [← crOperator_congr hSB, ← TR.linOperator_eq_crOperator
    (J := fun _ => Gauge.mulI d) (fun _ _ _ => rfl) hS ⟨D, hD⟩,
    ← e'.bijective.of_comp_iff']
  exact (funext he : TR.linOperator J (fun _ => A) ∘ e = e' ∘ _) ▸ h.comp e.bijective

/-- **Tame paths give invertible ends.** -/
theorem IsTamePath.isInvertibleEnd (hE : IsTamePath E) : IsInvertibleEnd (twistTerm E) := by
  refine isInvertibleEnd_iff.2 ⟨hE.continuousOn_twistTerm, ?_⟩
  have hπ := Real.pi_pos
  obtain ⟨R, hR, hR1, hR0⟩ := hE.exists_coordinates
  let φ : Fin d → ℝ := fun _ => Real.pi / 2
  let A := CR.diagTerm (fun k _ => φ k) (0, 0)
  let F : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun s => E (Real.pi * (1 - s))
  have hmaps : MapsTo (fun s => Real.pi * (1 - s)) (Icc 0 1) (Icc 0 Real.pi) := fun s hs =>
    ⟨mul_nonneg hπ.le (sub_nonneg.2 hs.2), mul_le_of_le_one_right hπ.le (sub_le_self 1 hs.1)⟩
  have hc : ContDiffOn ℝ ∞ (fun s : ℝ => Real.pi * (1 - s)) (Icc 0 1) := by fun_prop
  have hF : ContDiffOn ℝ ∞ F (Icc 0 1) := hE.contDiffOn.comp hc hmaps
  have hF' : ContDiffOn ℝ ∞ (fun s => (F s).inverse) (Icc 0 1) :=
    hE.contDiffOn_inverse.comp hc hmaps
  have hFd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt F
      (-(Real.pi • derivWithin E (Icc 0 Real.pi) (Real.pi * (1 - s)))) (Icc 0 1) s := by
    refine ((hE.contDiffOn.differentiableOn (by simp) _ (hmaps hs)).hasDerivWithinAt.scomp s
      (((hasDerivAt_id s).const_sub 1).const_mul Real.pi).hasDerivWithinAt hmaps).congr_deriv ?_
    simp
  let g : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun s =>
    (TR.endRotation φ (-s)).comp ((R : (Fin d → ℂ) →L[ℝ] Fin d → ℂ).comp (F s))
  let g' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun s =>
    (F s).inverse.comp ((R.symm : (Fin d → ℂ) →L[ℝ] Fin d → ℂ).comp (TR.endRotation φ s))
  have hrot := TR.contDiff_endRotation φ (n := ⊤)
  have hg : ContDiffOn ℝ ∞ g (Icc 0 1) :=
    (hrot.comp contDiff_neg).contDiffOn.clm_comp (contDiffOn_const.clm_comp hF)
  have hg' : ContDiffOn ℝ ∞ g' (Icc 0 1) :=
    hF'.clm_comp (contDiffOn_const.clm_comp hrot.contDiffOn)
  have hF1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, (F s).inverse (F s v) = v ∧ F s ((F s).inverse v) = v := by
    intro s hs v
    obtain ⟨e, he⟩ := hE.exists_equiv (hmaps hs)
    have he' : F s = e := he.symm
    simp [he']
  have hrot' (s : ℝ) (v : Fin d → ℂ) : TR.endRotation φ s (TR.endRotation φ (-s) v) = v := by
    simpa using TR.endRotation_neg_apply φ (-s) v
  have hgg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin d → ℂ) :
      g' s (g s v) = v ∧ g s (g' s v) = v := by
    simp only [g, g', ContinuousLinearMap.comp_apply, hrot', ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
      (hF1 s hs _).1, (hF1 s hs _).2, TR.endRotation_neg_apply, and_self]
  refine bijective_of_static (A := A) hg hg' hgg (fun v => ?_) (fun v => ?_) (fun x hx => ?_) ?_
  · have h : g 0 v = R (E Real.pi v) := by
      simp only [g, F, neg_zero, TR.endRotation_zero, sub_zero, mul_one]
      rfl
    rw [h]
    exact coordIm_eq_zero_iff.symm.trans (hR1 v)
  · have h (k : Fin d) : g 1 v k = -Complex.I * R (E 0 v) k := by
      have h1 : Complex.exp ((φ k : ℂ) * Complex.I * (-1 : ℝ)) = -Complex.I := by
        rw [← Complex.exp_neg_pi_div_two_mul_I]
        congr 1
        simp [φ]
        ring
      simp only [g, F, sub_self, mul_zero, ContinuousLinearMap.comp_apply, TR.endRotation_apply,
        h1]
      rfl
    refine Iff.trans ?_ (coordRe_eq_zero_iff.symm.trans (hR0 v))
    exact forall_congr' fun k => by simp [h]
  · have h : HasDerivWithinAt g _ (Icc 0 1) x.1 :=
      HasDerivWithinAt.clm_comp ((TR.hasDerivAt_endRotation φ (-x.1)).scomp x.1
        (hasDerivAt_neg x.1)).hasDerivWithinAt ((hasDerivWithinAt_const x.1 (Icc 0 1)
          (R : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)).clm_comp (hFd x.1 hx.1))
    rw [h.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx.1)]
    have hA (v : Fin d → ℂ) : A (TR.endRotation φ (-x.1) v) = TR.endRotation φ (-x.1) (A v) :=
      funext fun k => mul_left_comm _ _ _
    refine ContinuousLinearMap.ext fun v => ?_
    have hI (w : Fin d → ℂ) : (Real.pi * Complex.I : ℂ) • Complex.I • w = -(Real.pi • w) := by
      rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
      rfl
    simp only [g, g', stripTerm, twistTerm, arg_stripPoint hx, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, neg_apply, map_add, map_neg, map_smul, hA, hrot', zero_apply, hI,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, neg_one_smul, zero_add]
    exact (neg_add_cancel_comm _ _).symm
  · have hI (v : Fin d → ℂ) : TR.endRotation φ 1 v = Complex.I • v := funext fun k => by
      have h1 : Complex.exp ((φ k : ℂ) * Complex.I * (1 : ℝ)) = Complex.I := by
        simp [φ]
      rw [TR.endRotation_apply]
      exact congrArg (· * v k) h1
    have hv0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin d → ℂ) (hv : v ≠ 0) : g' s v ≠ 0 := fun h =>
      hv ((hgg s hs v).2.symm.trans (by rw [h, map_zero]))
    refine TR.bijective_linOperator_of_turned (φ := φ) (β := standardForm d) (T := 0)
      standardForm_skew standardForm_smul_I (fun v hv => standardForm_pos hv) (fun v w hv hw => ?_)
      ?_ (fun x hx v => ?_) (fun x hx v hv => ?_) (by norm_num) (by norm_num) (fun k n h => ?_)
      le_rfl (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    · have h := standardForm_eq_zero (.inl ⟨coordIm_eq_zero_iff.2 hv, coordIm_eq_zero_iff.2 hw⟩)
      rw [hI, hI, standardForm_smul_I]
      exact ⟨h, h⟩
    · exact (hg.clm_comp (contDiffOn_const.clm_comp hg')).comp contDiff_fst.contDiffOn
        fun x hx => hx.1
    · simp only [ContinuousLinearMap.comp_apply, (hgg _ hx.1 _).1, Gauge.mulI_apply, smul_smul,
        Complex.I_mul_I, neg_one_smul, map_neg, (hgg _ hx.1 _).2]
    · have h := hE.tame _ (hmaps hx.1) _ (hv0 _ hx.1 v hv)
      rw [← hR] at h
      have hw (w : Fin d → ℂ) : TR.endRotation φ x.1 (g x.1 w) = R (F x.1 w) := hrot' _ _
      rw [← hw, ← hw, (hgg _ hx.1 _).2] at h
      exact h
    · have h' : (n : ℝ) = 1 / 2 := by
        have : (n : ℝ) * Real.pi = Real.pi / 2 := h.symm
        field_simp at this
        linarith
      have : (2 * n : ℝ) = 1 := by linarith
      norm_cast at this
      omega

end ScaledHalfPlane

end
