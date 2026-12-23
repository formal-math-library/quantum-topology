/-
Sections and right-hand sides on half planes with punctures in affine coordinates.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces

/-!
# Sections in affine coordinates

An affine change of the coordinate of the half plane is a change of coordinates at each end that
tends to a translation of the strip.  So it carries admitted sections, right-hand sides and forms to
such, for the punctures in the new coordinate.

## Main results

* `KnotContact.isEndMap_affine`: affine maps keep the ends.
* `KnotContact.isExpDecaying_affine_re`, `KnotContact.isExpDecaying_conj_smul_affine`: decay of
  boundary conditions and of forms of type `(0, 1)`.
* `KnotContact.comp_affine_mem_discSections`, `KnotContact.comp_affine_mem_discTargets`,
  `KnotContact.comp_affine_mem_discForms`: sections, right-hand sides and forms.
* `KnotContact.dbarOperator_comp_affine`, `KnotContact.gaugePotential_comp_affine`: operators and
  changes of frame.
* `KnotContact.affineEquiv`: all of them as an equivalence.
-/

open Set
open scoped ContDiff ComplexConjugate Pointwise

noncomputable section

namespace KnotContact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {x y : Fin k → ℝ} {α β σ : ℝ}

/-- Functions of the imaginary part in another coordinate of the strip. -/
theorem IsStripChange.isExpDecaying_im {φ : ℂ → ℂ} (h : IsStripChange σ false φ)
    (hσ : σ = 1 ∨ σ = -1) {T : ℝ → F} (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi)) :
    IsEndBounded σ (fun w => T (φ w).im - T w.im) ∧
      IsExpDecaying σ fun w => T (φ w).im - T w.im := by
  obtain ⟨K, hK⟩ := (hT.of_le (m := 1) (by simp)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 Real.pi) isCompact_Icc
  obtain ⟨R, hR⟩ := h.mapsTo
  obtain ⟨γ, hγ⟩ := h.limit
  obtain ⟨δ, hδ, C, N, hC⟩ := hγ 0
  have h1 : IsEndBounded σ fun w => T (φ w).im - T w.im := by
    simpa [sub_eq_add_neg] using (h.isEndBounded_comp hσ (isEndBounded_im hσ hT)).add
      ((isEndBounded_im hσ hT).clm_comp (-ContinuousLinearMap.id ℝ F))
  refine ⟨h1, h1.isExpDecaying hσ (M := K * C) (N := max N (R + 1)) hδ fun w hw hN => ?_⟩
  have h2 := hC w hw (le_of_max_le_left hN)
  rw [norm_iteratedFDerivWithin_zero] at h2
  have h3 := hK.norm_sub_le (hR ⟨hw, show R < σ * w.re by linarith [le_of_max_le_right hN]⟩) hw
  refine h3.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) K.2
  have h4 := Complex.abs_im_le_norm (φ w - flipStrip false w - γ)
  simpa [flipStrip] using h4

/-- Functions that tend to one of the imaginary part do so in the coordinate of another end. -/
theorem IsEndMap.isExpDecaying_sub {l : ℕ} {z : Fin l → ℝ} {h : ℂ → ℂ} {e : Option (Fin k)}
    {e' : Option (Fin l)} (hh : IsEndMap x z h e false e') {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f (puncturedHalf z)) {T : ℝ → F} (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi))
    (hd : IsExpDecaying (endSign e') fun w => f (endPoint z e' w) - T w.im) :
    IsExpDecaying (endSign e) fun w => f (h (endPoint x e w)) - T w.im := by
  obtain ⟨hs, φ, hφ, R, hR⟩ := hh
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint z e'
  have hσ := endSign_eq e
  have hs' : endSign e = endSign e' := hs
  rw [← hs'] at hd hR'
  have hfs : ContDiffOn ℝ ∞ (fun w => f (endPoint z e' w) - T w.im) (stripTail (endSign e) R') :=
    (hf.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn hR').sub
      (hT.comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw.1)
  obtain ⟨h1, h2⟩ := hφ.isExpDecaying_im hσ hT
  obtain ⟨R₁, hR₁⟩ := (hφ.isEndBounded_comp hσ (hd.isEndBounded hσ hfs)).exists_contDiffOn
  obtain ⟨R₂, hR₂⟩ := h1.exists_contDiffOn
  refine ((hφ.isExpDecaying_comp hσ hd hfs).add h2 hR₁ hR₂).congr (R := R) fun w hw h => ?_
  simp [hR w ⟨hw, h⟩]

theorem eq_mul_div_add (hα : 0 < α) (β : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    x i = α * ((x i - β) / α) + β := by
  field_simp
  ring

/-- An affine map of the half plane. -/
theorem isHalfPlaneMap_affine (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) :
    IsHalfPlaneMap y x fun z => α * z + β where
  mapsTo_upperHalf z hz := by
    have hz' : 0 ≤ z.im := hz
    simpa [upperHalf] using mul_nonneg hα.le hz'
  ne z hz i := by
    rw [hx, Complex.ofReal_add, Complex.ofReal_mul, ne_eq, add_left_inj]
    exact fun h => hz.2 i (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hα.ne') h)
  analyticAt z _ := by fun_prop
  ofReal_re s := by simp

/-- Affine maps keep the ends. -/
theorem isEndMap_affine (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) (e : Option (Fin k)) :
    IsEndMap y x (fun z => α * z + β) e false e := by
  cases e with
  | none =>
    refine (isHalfPlaneMap_affine hα hx).isEndMap (M := fun v => α + β * v) rfl hα (by fun_prop)
      (by simp) fun w _ => ?_
    simp [endPoint, endSign, flipStrip, mul_add, mul_left_comm _ (β : ℂ), ← Complex.exp_add]
    ring
  | some i =>
    refine (isHalfPlaneMap_affine hα hx).isEndMap (M := fun _ => α) rfl hα analyticAt_const
      rfl fun w _ => ?_
    simp [endPoint, flipStrip, hx]
    ring

/-- The derivative of an affine map in the coordinates of strips tends to one. -/
theorem exists_isExpDecaying_quotient (hα : 0 < α) (β : ℝ) : ∃ c : ℂ → ℂ, ∃ R,
    ContDiffOn ℝ ∞ c (stripTail 1 R) ∧ IsExpDecaying 1 (fun w => c w - 1) ∧
      ∀ w ∈ stripTail 1 R, c w * (α * Complex.exp w + β) = α * Complex.exp w := by
  have hne {w : ℂ} (hw : w ∈ stripTail 1 (|β| / α)) : (α + β * Complex.exp (-1 * w) : ℂ) ≠ 0 := by
    intro h
    have h1 : |β| / α < 1 * w.re := hw.2
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_mul, Complex.norm_real, norm_neg, Complex.norm_real, Complex.norm_exp,
      Real.norm_eq_abs, Real.norm_of_nonneg hα.le, neg_one_mul, Complex.neg_re, Real.exp_neg,
      mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at h2
    rw [div_lt_iff₀ hα, h2] at h1
    nlinarith [Real.add_one_le_exp w.re]
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (α * (α + β * q.2)⁻¹ : ℂ))
      {q | (α + β * q.2 : ℂ) ≠ 0} :=
    contDiffOn_const.mul (ContDiffOn.inv (by fun_prop) fun q hq => hq)
  have h := (isExpDecaying_cexp (.inl rfl)).comp_sub (.inl rfl) (R := 0) (by fun_prop)
    (isOpen_ne_fun (by fun_prop) continuous_const) hG fun _ _ => by simpa using hα.ne'
  refine ⟨fun w => α * (α + β * Complex.exp (-1 * w))⁻¹, |β| / α,
    contDiffOn_const.mul (ContDiffOn.inv (by fun_prop) fun w hw => hne hw), ?_, fun w hw => ?_⟩
  · simpa [hα.ne'] using h
  · have h1 : (α * Complex.exp w + β : ℂ) = (α + β * Complex.exp (-1 * w)) * Complex.exp w := by
      rw [add_mul, mul_assoc, ← Complex.exp_add, neg_one_mul, neg_add_cancel, Complex.exp_zero,
        mul_one]
    rw [h1, mul_assoc, inv_mul_cancel_left₀ (hne hw)]

/-- A map that decays in a strip decays on its edges. -/
theorem IsExpDecaying.comp_edge {R : ℝ} {f : ℂ → F} (hσ : σ = 1 ∨ σ = -1) (h : IsExpDecaying σ f)
    (hf : ContDiffOn ℝ ∞ f (stripTail σ R)) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    IsExpDecaying σ fun w => f (θ * Complex.I + w.re) := by
  obtain ⟨R', hR'⟩ := h.isEndBounded hσ hf
  obtain ⟨δ, hδ, C, N, hC⟩ := h 0
  have hm (w : ℂ) : (θ * Complex.I + w.re : ℂ) ∈ endStrip := by simpa [endStrip] using hθ
  refine IsEndBounded.isExpDecaying hσ ⟨R', hR'.comp_affine (uniqueDiffOn_stripTail _ _)
    (uniqueDiffOn_stripTail _ _) (fun _ => Complex.ofRealCLM.comp Complex.reCLM)
      (fun _ => θ * Complex.I) (fun _ => le_rfl) fun _ w hw => ⟨hm w, by simpa using hw.2⟩⟩ hδ
        (M := C) (N := N) fun w _ hN => ?_
  simpa using hC _ (hm w) (by simpa using hN)

/-- Functions on the boundary that decay at an end do so in affine coordinates. -/
theorem isExpDecaying_affine_re (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) (e : Option (Fin k))
    {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f {s | ∀ i, s ≠ x i})
    (h : IsExpDecaying (endSign e) fun w => f (e.elim 0 x + Real.exp w.re)) :
    IsExpDecaying (endSign e) fun w => f (α * (e.elim 0 y + Real.exp w.re) + β) := by
  obtain ⟨-, φ, hφ, R, hR⟩ := isEndMap_affine hα hx e
  obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
  have hσ := endSign_eq e
  have hre {S : ℝ} {w : ℂ} (hw : S < endSign e * w.re) : (w.re : ℂ) ∈ stripTail (endSign e) S :=
    ⟨by simp [endStrip, Real.pi_pos.le], by simpa using hw⟩
  have hg : ContDiffOn ℝ ∞ (fun w : ℂ => f (e.elim 0 x + Real.exp w.re))
      (stripTail (endSign e) R₁) := by
    refine hf.comp (contDiff_const.add (Real.contDiff_exp.comp
      Complex.reCLM.contDiff)).contDiffOn fun w hw i hi => (hR₁ (hre hw.2)).2 i ?_
    rw [← hi]
    simp [endPoint]
  obtain ⟨R₂, hR₂⟩ := (hφ.isEndBounded_comp hσ (h.isEndBounded hσ hg)).exists_contDiffOn
  have hpos : ∃ R', ∀ t : ℝ, R' < endSign e * t →
      0 < α * (e.elim 0 y + Real.exp t) + β - e.elim 0 x := by
    cases e with
    | none =>
      refine ⟨|β| / α, fun t ht => ?_⟩
      have h1 : |β| / α < 1 * t := ht
      rw [div_lt_iff₀ hα] at h1
      have h2 : 0 < α * (0 + Real.exp t) + β - 0 := by
        nlinarith [Real.add_one_le_exp t, neg_abs_le β]
      exact h2
    | some i =>
      refine ⟨0, fun t _ => ?_⟩
      have h2 : 0 < α * (y i + Real.exp t) + β - x i := by
        rw [hx]
        nlinarith [mul_pos hα (Real.exp_pos t)]
      exact h2
  obtain ⟨R₃, hR₃⟩ := hpos
  refine ((hφ.isExpDecaying_comp hσ h hg).comp_edge (R := R₂) (θ := 0) hσ ?_
    ⟨le_rfl, Real.pi_pos.le⟩).congr (R := max R R₃) fun w hw h => ?_
  · exact hR₂.mono fun w hw => ⟨hw.1, hw.2.le⟩
  · have h1 := hR w.re (hre ((le_max_left _ _).trans_lt h))
    have h2 := congrArg (fun z : ℂ => ‖z - (e.elim 0 x : ℝ)‖) h1
    have h3 : (α * endPoint y e w.re + β - (e.elim 0 x : ℝ) : ℂ) =
        (α * (e.elim 0 y + Real.exp w.re) + β - e.elim 0 x : ℝ) := by
      simp [endPoint]
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (hR₃ _ ((le_max_right _ _).trans_lt h)).le,
      endPoint, add_sub_cancel_left, Complex.norm_exp] at h2
    rw [Complex.ofReal_zero, zero_mul, zero_add, ← h2, add_sub_cancel]

section Smul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Forms of type `(0, 1)` in affine coordinates. -/
theorem isExpDecaying_conj_smul_affine (hα : 0 < α) (hx : ∀ i, x i = α * y i + β)
    (e : Option (Fin k)) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g (puncturedHalf x)) {T : ℝ → E}
    (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi)) (h : IsExpDecaying (endSign e) fun w =>
      conj (Complex.exp w) • g (endPoint x e w) - T w.im) :
    IsExpDecaying (endSign e) fun w =>
      conj (Complex.exp w) • α • g (α * endPoint y e w + β) - T w.im := by
  set G : ℂ → E := fun z => conj (z - (e.elim 0 x : ℝ)) • g z
  have hG : ContDiffOn ℝ ∞ G (puncturedHalf x) :=
    (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.smul hg
  have h1 := (isEndMap_affine hα hx e).isExpDecaying_sub hG hT (h.congr (R := 0) fun w _ _ => by
    simp [G, endPoint])
  have h2 (w : ℂ) : conj (Complex.exp w) • α • g (α * endPoint y e w + β) =
      conj (α * Complex.exp w) • g (α * endPoint y e w + β) := by
    rw [map_mul, Complex.conj_ofReal, mul_comm (α : ℂ) (conj _), mul_smul]
    exact congrArg _ (algebraMap_smul ℂ α _).symm
  cases e with
  | some i =>
    refine h1.congr (R := 0) fun w _ _ => ?_
    rw [h2]
    simp [G, endPoint, hx, mul_add]
  | none =>
    obtain ⟨c, R, hc, hd, hcw⟩ := exists_isExpDecaying_quotient hα β
    obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint y none
    have hGs : ContDiffOn ℝ ∞ (fun w => G (α * endPoint y none w + β)) (stripTail 1 R') :=
      ((isHalfPlaneMap_affine hα hx).contDiffOn_comp hG).comp
        (contDiff_const.add Complex.contDiff_exp).contDiffOn hR'
    have hGb := h1.isEndBounded_of_sub (.inl rfl) hT hGs
    have h3 := (hGb.clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ).comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)).flip).clm_apply (.inl rfl) hd (hc.sub contDiffOn_const)
    have hsub (S : ℝ) : {w ∈ endStrip | S + 1 ≤ 1 * w.re} ⊆ stripTail 1 S :=
      fun w hw => ⟨hw.1, (lt_add_one S).trans_le hw.2⟩
    have hm : stripTail 1 (max R R') ⊆ stripTail 1 R ∩ stripTail 1 R' := fun w hw =>
      ⟨stripTail_subset (le_max_left _ _) hw, stripTail_subset (le_max_right _ _) hw⟩
    have hGT : ContDiffOn ℝ ∞ (fun w => G (α * endPoint y none w + β) - T w.im) (stripTail 1 R') :=
      hGs.sub (hT.comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw.1)
    refine (h1.add h3 (hGT.mono (hsub R')) (((Complex.conjCLE.contDiff.comp_contDiffOn
      ((hc.sub contDiffOn_const).mono (hm.trans inter_subset_left))).smul
        (hGs.mono (hm.trans inter_subset_right))).mono (hsub _))).congr (R := R) fun w hw h => ?_
    rw [h2, ← hcw w ⟨hw, h⟩]
    simp [G, endPoint, mul_smul]

end Smul

theorem affine_mem_puncturedHalf_iff (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) {z : ℂ} :
    α * z + β ∈ puncturedHalf x ↔ z ∈ puncturedHalf y := by
  refine ⟨fun h => ⟨?_, fun i hi => h.2 i (by simp [hx, hi])⟩,
    fun h => (isHalfPlaneMap_affine hα hx).mapsTo h⟩
  have h1 : 0 ≤ (α * z + β : ℂ).im := h.1
  exact nonneg_of_mul_nonneg_right (by simpa using h1) hα

/-- Sections in affine coordinates. -/
theorem comp_affine_mem_discSections (hα : 0 < α) (hx : ∀ i, x i = α * y i + β)
    {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ∀ s, F' s = F (α * s + β)) {r : Vec} {ξ : ℂ → Vec}
    (h : ξ ∈ discSections x F r) : (fun z => ξ (α * z + β)) ∈ discSections y F' r := by
  obtain ⟨h0, hs, hb, hd, a, ha⟩ := h
  have hmap := isEndMap_affine hα hx
  refine ⟨fun z hz => h0 _ fun h => hz ((affine_mem_puncturedHalf_iff hα hx).1 h),
    (isHalfPlaneMap_affine hα hx).contDiffOn_comp hs, fun s hs => ?_, fun i => ?_, a, ?_⟩
  · have h1 := hb (α * s + β) fun i hi => hs i (by
      rw [hx, add_left_inj] at hi
      exact mul_left_cancel₀ hα.ne' hi)
    rw [hF]
    simpa using h1
  · have h1 := (hmap (some i)).isExpDecaying_sub hs (T := fun _ => 0) contDiffOn_const
      (by simpa [endPoint, endSign] using hd i)
    simpa [endPoint, endSign] using h1
  · have h1 := (hmap none).isExpDecaying_sub hs (T := fun _ => a • r) contDiffOn_const
      (by simpa [endPoint, endSign] using ha)
    simpa [endPoint, endSign] using h1

/-- Right-hand sides in affine coordinates. -/
theorem comp_affine_mem_discTargets (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) {f : ℂ → Vec}
    (h : f ∈ discTargets x) : (fun z => α • f (α * z + β)) ∈ discTargets y := by
  obtain ⟨h0, hs, hd, ht⟩ := h
  refine ⟨fun z hz => ?_, ((isHalfPlaneMap_affine hα hx).contDiffOn_comp hs).const_smul α,
    fun i => ?_, ?_⟩
  · exact (congrArg (α • ·) (h0 _ fun h => hz ((affine_mem_puncturedHalf_iff hα hx).1 h))).trans
      (smul_zero α)
  · have h1 := isExpDecaying_conj_smul_affine hα hx (some i) hs (T := fun _ => 0) contDiffOn_const
      (by simpa [endPoint, endSign] using hd i)
    simpa [endPoint, endSign] using h1
  · have h1 := isExpDecaying_conj_smul_affine hα hx none hs (T := fun _ => 0) contDiffOn_const
      (by simpa [endPoint, endSign] using ht)
    simpa [endPoint, endSign] using h1

/-- Derivatives in affine coordinates. -/
theorem fderivWithin_comp_affine (hα : 0 < α) (β : ℝ) (f : ℂ → F) {z : ℂ} (hz : z ∈ upperHalf) :
    fderivWithin ℝ (fun z => f (α * z + β)) upperHalf z =
      α • fderivWithin ℝ f upperHalf (α * z + β) := by
  have h1 : (β : ℂ) +ᵥ α • upperHalf = upperHalf := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem, mem_smul_set_iff_inv_smul_mem₀ hα.ne']
    simp [upperHalf, hα]
  have h2 := fderivWithin_comp_smul (f := fun w => f (w + β)) α (uniqueDiffOn_upperHalf z hz)
  rw [fderivWithin_comp_add_right, h1] at h2
  simpa using h2

/-- The operator in affine coordinates. -/
theorem dbarOperator_comp_affine (hα : 0 < α) (hx : ∀ i, x i = α * y i + β)
    (B : ℂ → Vec →L[ℝ] Vec) (ξ : ℂ → Vec) (z : ℂ) :
    dbarOperator y (fun z => α • B (α * z + β)) (fun z => ξ (α * z + β)) z =
      α • dbarOperator x B ξ (α * z + β) := by
  by_cases hz : z ∈ puncturedHalf y
  · rw [dbarOperator, dbarOperator, if_pos hz, if_pos ((affine_mem_puncturedHalf_iff hα hx).2 hz),
      fderivWithin_comp_affine hα β ξ hz.1]
    simp [smul_comm α Complex.I]
  · rw [dbarOperator, dbarOperator, if_neg hz,
      if_neg (mt (affine_mem_puncturedHalf_iff hα hx).1 hz), smul_zero]

/-- Changes of frame in affine coordinates. -/
theorem gaugePotential_comp_affine (hα : 0 < α) (β : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec)
    (B : ℂ → Vec →L[ℝ] Vec) {z : ℂ} (hz : z ∈ upperHalf) :
    gaugePotential (fun z => Φ (α * z + β)) (fun z => α • B (α * z + β)) z =
      α • gaugePotential Φ B (α * z + β) := by
  rw [gaugePotential, gaugePotential,
    fderivWithin_comp_affine hα β (fun w => (Φ w).restrictScalars ℝ) hz]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [smul_comm α Complex.I]

/-- An affine map of the plane. -/
def affineMap (hα : 0 < α) (β : ℝ) : ℂ ≃ ℂ where
  toFun z := α * z + β
  invFun z := (z - β) / α
  left_inv z := by
    have := Complex.ofReal_ne_zero.2 hα.ne'
    field_simp
    ring
  right_inv z := by
    have := Complex.ofReal_ne_zero.2 hα.ne'
    field_simp
    ring

theorem comp_affine_mem_discForms (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms y) : (fun ξ => q fun z => ξ (α * z + β)) ∈ discForms x := by
  refine (Submodule.span_le (p := (Submodule.span ℝ _).comap
    (LinearMap.funLeft ℝ ℝ fun (ξ : ℂ → Vec) z => ξ (α * z + β)))).2 ?_ hq
  rintro _ ⟨z, hz, ℓ, rfl⟩
  exact Submodule.subset_span ⟨_, (affine_mem_puncturedHalf_iff hα hx).2 hz, ℓ, rfl⟩

theorem affine_inverse (hα : α ≠ 0) (β : ℝ) (z : ℂ) :
    α * ((α⁻¹ : ℝ) * z + (-(β / α) : ℝ)) + β = z := by
  have := Complex.ofReal_ne_zero.2 hα
  push_cast
  field_simp
  ring

open FarTopology.InstantonClosed in
/-- The unknowns and right-hand sides of a problem in affine coordinates. -/
def affineEquiv (hα : 0 < α) (hx : ∀ i, x i = α * y i + β) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (r : Vec) : BorderEquiv (discSections x F r) (discTargets x) (discForms x)
      (discSections y (fun s => F (α * s + β)) r) (discTargets y) (discForms y) where
  unknown := LinearEquiv.funCongrLeft ℝ Vec (affineMap hα β)
  rhs := (LinearEquiv.funCongrLeft ℝ Vec (affineMap hα β)).trans
    (LinearEquiv.smulOfNeZero ℝ _ α hα.ne')
  mem_unknown ξ := by
    refine ⟨fun h => ?_, comp_affine_mem_discSections hα hx fun _ => rfl⟩
    have h1 := comp_affine_mem_discSections (F := fun s => F (α * s + β)) (F' := F) (inv_pos.2 hα)
      (β := -(β / α))
      (fun i => show y i = α⁻¹ * x i + -(β / α) by rw [hx]; field_simp; ring)
      (fun s => congrArg F (show s = α * (α⁻¹ * s + -(β / α)) + β by field_simp; ring)) h
    exact (congrArg (· ∈ discSections x F r)
      (funext fun z => congrArg ξ (affine_inverse hα.ne' β z))).mp h1
  mem_rhs f := by
    refine ⟨fun h => ?_, comp_affine_mem_discTargets hα hx⟩
    have h1 := comp_affine_mem_discTargets (inv_pos.2 hα) (β := -(β / α))
      (fun i => show y i = α⁻¹ * x i + -(β / α) by rw [hx]; field_simp; ring) h
    refine (congrArg (· ∈ discTargets x) (funext fun z => ?_)).mp h1
    exact (inv_smul_smul₀ hα.ne' _).trans (congrArg f (affine_inverse hα.ne' β z))
  mem_form q := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := comp_affine_mem_discForms hα hx h
      exact (congrArg (· ∈ discForms x) (funext fun ξ => congrArg q
        ((LinearEquiv.funCongrLeft ℝ Vec (affineMap hα β)).symm_apply_apply ξ))).mp h1
    · have h1 := comp_affine_mem_discForms (inv_pos.2 hα) (β := -(β / α))
        (fun i => show y i = α⁻¹ * x i + -(β / α) by rw [hx]; field_simp; ring) h
      refine (congrArg (· ∈ discForms y) (funext fun ξ => congrArg q (funext fun z =>
        congrArg ξ ?_))).mp h1
      show _ = (z - β) / α
      push_cast
      ring

end KnotContact

end
