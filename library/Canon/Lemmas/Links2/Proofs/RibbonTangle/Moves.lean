import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.WordExamples

/-!
# Reversed framed tangles and framed tangles of another depth

All components of a framed tangle may be run backwards, and its depth, the coordinate in the
direction of the viewer, may be stretched as long as it stays in its box.

## Main definitions and results

* `Published2.Links.RibbonTangle.reversed`: the framed tangle with all components run backwards.
* `Published2.Links.RibbonTangle.exists_fixedEndIsotopic_depth`: stretching the depth.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Published2.Links.RibbonTangle

variable {a c : ℕ} {T T' : FramedTangleB a c}

/-- The framed tangle with all components run backwards and with the same framing vectors. -/
def reversed (T : FramedTangleB a c) : FramedTangleB a c :=
  T.reverse (fun _ => true) fun _ => true

/-- The reversed framed tangle has the opposite tangent vectors. -/
theorem orientedCarrier_reversed (T : FramedTangleB a c) :
    (reversed T).orientedCarrier = (fun q => (q.1, -q.2)) '' T.orientedCarrier := by
  have hA : ∀ i t, deriv ((reversed T).arc i) t = -deriv (T.arc i) (1 - t) := fun i t =>
    deriv_comp_const_sub (T.arc i) 1 t
  have hC : ∀ j t, deriv ((reversed T).circle j) t = -deriv (T.circle j) (-t) := fun j t =>
    deriv_comp_neg (T.circle j) t
  have h1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun {t} ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨_, T.mem_orientedCarrier_arc i (h1 ht) hk, by rw [hA, smul_neg]; rfl⟩
    · exact ⟨_, T.mem_orientedCarrier_circle j (-t) hk, by rw [hC, smul_neg]; rfl⟩
  · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, rfl⟩
    · refine Or.inl ⟨i, 1 - t, h1 ht, k, hk, ?_⟩
      rw [hA, sub_sub_cancel, smul_neg]
      exact Prod.ext (congrArg (T.arc i) (sub_sub_cancel 1 t).symm) rfl
    · refine Or.inr ⟨j, -t, k, hk, ?_⟩
      rw [hC, neg_neg, smul_neg]
      exact Prod.ext (congrArg (T.circle j) (neg_neg t).symm) rfl

/-- The reversed framed tangle has the same framing. -/
theorem framing_reversed (T : FramedTangleB a c) : (reversed T).framing = T.framing :=
  T.pairs_reverse _ _

/-- Reversing twice gives the framed tangle back. -/
theorem reversed_reversed (T : FramedTangleB a c) : reversed (reversed T) = T :=
  FramedTangleB.ext_of (TangleB.reverse_reverse _ _ _)
    (fun i t => congrArg (T.arcFrame i) (TangleB.revParam_revParam true t))
    fun j t => congrArg (T.circleFrame j) (TangleB.negParam_negParam true t)

/-- The words of the reversed framed tangle have all letters changed. -/
theorem faceWord_reversed (T : FramedTangleB a c) (top : Bool) :
    (reversed T).faceWord top = (T.faceWord top).map (!·) :=
  TangleB.faceWord_of_reversed (T' := (reversed T).toTangleB)
    (fun i => ⟨congrArg (T.arc i) (sub_zero (1 : ℝ)), congrArg (T.arc i) (sub_self (1 : ℝ))⟩) top

/-- Changes of parametrisation may be run backwards. -/
theorem isReparam_reversed (h : T.IsReparam T') : (reversed T).IsReparam (reversed T') := by
  obtain ⟨σ, τ, φ, ψ, hv, hA, hC⟩ := h
  refine ⟨σ, τ, _, _, hv.reverse (fun _ => true) fun _ => true, fun i t ht => ?_, fun j t => ?_⟩
  · show T'.arcFrame (σ i) (TangleB.revParam true t) =
      T.arcFrame i (TangleB.revParam true (TangleB.revParam true (φ i (TangleB.revParam true t))))
    rw [TangleB.revParam_revParam]
    exact hA i _ (TangleB.revParam_mem_Icc true ht)
  · show T'.circleFrame (τ j) (TangleB.negParam true t) =
      T.circleFrame j
        (TangleB.negParam true (TangleB.negParam true (ψ j (TangleB.negParam true t))))
    rw [TangleB.negParam_negParam]
    exact hC j _

/-- **Reversed framed tangles are isotopic** if the framed tangles are. -/
theorem freeEndIsotopic_reversed (h : T.FreeEndIsotopic T') :
    (reversed T).FreeEndIsotopic (reversed T') := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  exact ⟨reversed T₁, hr.reverse _ _, fun u => reversed (F u), hF.reverse _ _,
    isReparam_reversed h0, isReparam_reversed h1⟩

/-- The points of a tangle lie between the front and the back of its box. -/
theorem abs_depth_lt (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) : |p.2.1| < 1 := by
  have key : ∀ {w h : ℝ}, p ∈ TangleB.openBox w h → |p.2.1| < 1 := fun h =>
    abs_lt.2 ⟨h.2.2.1, h.2.2.2.1⟩
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases TangleB.eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
    · rw [(T.arc_zero_mem i).2.2.1, abs_zero]
      exact one_pos
    · rw [(T.arc_one_mem i).2.2.1, abs_zero]
      exact one_pos
    · exact key (T.arc_mem_openBox i t h)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact key (T.circle_mem_openBox j t)

/-- The derivative of a stretching of the depth. -/
theorem fderiv_depth (l : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, l * p.2.1, p.2.2)) p v = (v.1, l * v.2.1, v.2.2) := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  have h3 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  rw [(h3.prodMk ((h1.const_mul l).prodMk h2)).fderiv]
  simp

/-- **Stretching the depth of a framed tangle is an isotopy** as long as the framed tangle stays in
its box.  The framing vectors are stretched, too, and then shortened so that they remain the same at
the end points. -/
theorem exists_fixedEndIsotopic_depth (T : FramedTangleB a c) {l : ℝ} (hl : 0 < l)
    (hT : ∀ p ∈ T.carrier, |l * p.2.1| < 1) :
    ∃ T' : FramedTangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      T'.orientedCarrier = (fun q => ((q.1.1, l * q.1.2.1, q.1.2.2),
        (q.2.1, l * q.2.2.1, q.2.2.2))) '' T.orientedCarrier ∧
      T'.framing = (fun q => ((q.1.1, l * q.1.2.1, q.1.2.2),
        (l⁻¹ * q.2.1, q.2.2.1, l⁻¹ * q.2.2.2))) '' T.framing ∧ T.FixedEndIsotopic T' := by
  have hexp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |x| < 1 → |l * x| < 1 →
      |Real.exp (u * Real.log l) * x| < 1 := fun u hu x hx hlx => by
    have h1 : Real.exp (u * Real.log l) ≤ max 1 l := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (lt_max_of_lt_left one_pos), Real.log_exp]
      rcases le_total 0 (Real.log l) with h | h
      · exact (mul_le_of_le_one_left h hu.2).trans (Real.log_le_log hl (le_max_right _ _))
      · exact (mul_nonpos_of_nonneg_of_nonpos hu.1 h).trans
          (Real.log_nonneg (le_max_left _ _))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [abs_mul, abs_of_pos hl] at hlx
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg x)).trans_lt ?_
    rcases max_choice 1 l with h | h <;> rw [h]
    · rwa [one_mul]
    · exact hlx
  set H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    (p.1, Real.exp (u * Real.log l) * p.2.1, p.2.2) with hH
  set G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun u q =>
    (Real.exp (-(u * Real.log l)) * q.2.1, q.2.2.1, Real.exp (-(u * Real.log l)) * q.2.2.2) with hG
  have hHs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2 := by fun_prop
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2 := by fun_prop
  have hd : ∀ u p v, fderiv ℝ (H u) p v = (v.1, Real.exp (u * Real.log l) * v.2.1, v.2.2) :=
    fun u => fderiv_depth _
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) (G u) := fun u hu => by
    have he := (Real.exp_pos (u * Real.log l)).ne'
    refine ⟨⟨hHs.comp (contDiff_const.prodMk contDiff_id), fun p _ p' _ h => ?_, fun q hq h => ?_,
      fun p hp hp' => ?_, fun i => ?_, fun i => ?_⟩, hGs.comp (contDiff_const.prodMk contDiff_id),
      fun p ν v hν hv r h => ?_, fun i => ?_, fun i => ?_⟩
    · simp only [hH, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (mul_left_cancel₀ he h.2.1) h.2.2)
    · rw [hd] at h
      simp only [Prod.mk_eq_zero, mul_eq_zero, he, false_or] at h
      have hq0 : q.2 ≠ 0 := by
        rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
        · exact smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht)
        · exact smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t)
      exact hq0 (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    · have := abs_lt.1 (hexp u hu _ (abs_depth_lt T.toTangleB hp) (hT p hp))
      exact ⟨hp'.1, hp'.2.1, this.1, this.2, hp'.2.2.2.2⟩
    · have := (T.arc_zero_mem i).2.2.1
      exact Prod.ext rfl (Prod.ext (by simp only [hH, this, mul_zero]) rfl)
    · have := (T.arc_one_mem i).2.2.1
      exact Prod.ext rfl (Prod.ext (by simp only [hH, this, mul_zero]) rfl)
    · refine T.ne_smul_of_mem_framing hν hv (r * Real.exp (u * Real.log l)) ?_
      rw [hd] at h
      simp only [hG, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, Real.exp_neg] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp at h1
        linarith
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp at h3
        linarith
    · simp [hG]
    · simp [hG]
  refine ⟨(hc 1 ⟨zero_le_one, le_rfl⟩).image, rfl, rfl, ?_, ?_,
    T.fixedEndIsotopic_image hHs hGs (fun p _ => by simp [hH]) (fun q _ => by simp [hG]) hc⟩
  · refine ((hc 1 ⟨zero_le_one, le_rfl⟩).toTangleB.orientedCarrier_image).trans
      (image_congr fun q _ => ?_)
    rw [hd]
    simp [hH, Real.exp_log hl]
  · refine ((hc 1 ⟨zero_le_one, le_rfl⟩).framing_image).trans (image_congr fun q _ => ?_)
    simp [hH, hG, Real.exp_neg, Real.exp_log hl]

end Published2.Links.RibbonTangle

end
