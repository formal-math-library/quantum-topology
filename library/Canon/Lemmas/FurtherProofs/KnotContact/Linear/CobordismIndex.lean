/-
The index of the linearised equation of a disc of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ChordIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismEnds
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.AngularFrame

/-!
# The index of discs of cobordisms

The linearised equation of a disc of a cobordism is gauged by the global frame.  At its ends the
equation is that of a chord in another frame, which is real everywhere, so it has the same index.

## Main results

* `KnotContact.IsSlowEnd.of_real`: changes of frame of slow ends.
* `KnotContact.Cobordism.Disc.hasIndex`: the index.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (IsInvertibleEnd conjTerm endIndex)

/-- A change of frame of an end that is real everywhere keeps its index. -/
theorem IsSlowEnd.of_real {T : ℝ → Vec →L[ℝ] Vec} {n : ℤ} (h : IsSlowEnd T n)
    {H : ℝ → Vec →L[ℂ] Vec} (hH : ContDiff ℝ ∞ H) (hb : ∀ θ, Function.Bijective (H θ))
    (hr : ∀ θ, ∀ a ∈ FloerAnalysis.CR.realSubspace 3, H θ a ∈ FloerAnalysis.CR.realSubspace 3) :
    IsSlowEnd (fun θ => ((H θ).inverse.restrictScalars ℝ).comp
      (Complex.I • (deriv H θ).restrictScalars ℝ + (T θ).comp ((H θ).restrictScalars ℝ))) n := by
  have key (s : ℝ) : (fun θ => conjTerm H T θ + s • .id ℝ Vec) =
      conjTerm H fun θ => T θ + s • .id ℝ Vec := funext fun θ => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := (isInvertible_of_bijective (hb θ)).inverse_apply_self v
    change (H θ).inverse (Complex.I • deriv H θ v + T θ (H θ v)) + s • v =
      (H θ).inverse (Complex.I • deriv H θ v + (T θ (H θ v) + s • H θ v))
    have h2 : (H θ).inverse (s • H θ v) = s • v :=
      (((H θ).inverse.restrictScalars ℝ).map_smul s (H θ v)).trans (congrArg (s • ·) h1)
    rw [← add_assoc, map_add (H θ).inverse _ (s • H θ v), h2]
  have hn (S : ℝ → Vec →L[ℝ] Vec) (s : ℝ) :
      (fun θ => S θ - s • .id ℝ Vec) = fun θ => S θ + (-s) • .id ℝ Vec := funext fun θ => by
    refine ContinuousLinearMap.ext fun v => ?_
    change S θ v - s • v = S θ v + (-s) • v
    rw [neg_smul, sub_eq_add_neg]
  have hc {S : ℝ → Vec →L[ℝ] Vec} {m : ℤ} (hS : IsInvertibleEnd S ∧ endIndex S = m) :
      IsInvertibleEnd (conjTerm H S) ∧ endIndex (conjTerm H S) = m :=
    ⟨hS.1.conj hH hb (hr _) (hr _), (ScaledHalfPlane.endIndex_conjTerm hS.1 hH hb hr).trans hS.2⟩
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h s hs
  have h4 := hc ⟨h1, h2⟩
  have h5 := hc (hn T s ▸ h3)
  rw [← key] at h4 h5
  exact ⟨h4.1, h4.2, hn (conjTerm H T) s ▸ h5⟩

/-- Slow ends depend on the terms at the angles of the half plane only. -/
theorem IsSlowEnd.congr {T T' : ℝ → Vec →L[ℝ] Vec} {n : ℤ} (h : IsSlowEnd T n)
    (h' : EqOn T' T (Icc 0 Real.pi)) : IsSlowEnd T' n := by
  have hc {S S' : ℝ → Vec →L[ℝ] Vec} {m : ℤ} (hS : EqOn S' S (Icc 0 Real.pi))
      (h : IsInvertibleEnd S ∧ endIndex S = m) : IsInvertibleEnd S' ∧ endIndex S' = m := by
    obtain ⟨ε, hε, h1⟩ := h.1.exists_near
    obtain ⟨h2, h3⟩ := h1 S' (h.1.1.congr hS) fun θ hθ => by
      rw [hS hθ, sub_self, norm_zero]
      exact hε.le
    exact ⟨h2, h3.trans h.2⟩
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h s hs
  have h4 := hc (S' := fun θ => T' θ + s • .id ℝ Vec) (fun θ hθ => by simp only [h' hθ]) ⟨h1, h2⟩
  exact ⟨h4.1, h4.2, hc (fun θ hθ => by simp only [h' hθ]) h3⟩

/-- The ends of a cylinder in two frames of one structure that differ by a real change. -/
theorem FramedTarget.isSlowEnd_endTerm {T T' : FramedTarget} (hT : T.IsComplex) (hT' : T'.IsComplex)
    (h : T.acs = T'.acs) (hi : T.IsInvariant) (hi' : T'.IsInvariant) {U : ℂ → Phase} {κ : ℝ}
    (hU : IsCylinderMap U κ) (hr : ∀ y : Phase, y.2 ≠ 0 → ∀ a ∈ FloerAnalysis.CR.realSubspace 3,
      ∃ b ∈ FloerAnalysis.CR.realSubspace 3, T'.frame y a = T.frame y b) {n : ℤ}
    (hn : IsSlowEnd (T.endTerm U) n) : IsSlowEnd (T'.endTerm U) n := by
  have hf : ContDiff ℝ ∞ fun z : ℂ => U (z.im * Complex.I) := hU.1.comp
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_restrictScalars_eq (S := univ)
    (A := fun z => (T.frame (U (z.im * Complex.I))).inverse.comp (T'.frame (U (z.im * Complex.I))))
    ((hT.contDiffOn_inverse hf.contDiffOn fun _ _ => hU.2.1 _).clm_comp
      (hT'.contDiffOn_frame.comp hf.contDiffOn fun _ _ => hU.2.1 _)) fun z _ v => by
        rw [ContinuousLinearMap.comp_apply, hT'.map_I_smul _ (hU.2.1 _), ← h,
          hT.inverse_acs (hU.2.1 _)]
        rfl
  let H (θ : ℝ) : Vec →L[ℂ] Vec := Φ (θ * Complex.I)
  have hH : ContDiff ℝ ∞ H := (contDiffOn_univ.1 hΦs).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hH0 (θ : ℝ) (ζ : Vec) : H θ ζ =
      (T.frame (U (θ * Complex.I))).inverse (T'.frame (U (θ * Complex.I)) ζ) := by
    have h1 := DFunLike.congr_fun (hΦ (θ * Complex.I) (mem_univ _)) ζ
    simpa using h1
  have hF0 (θ : ℝ) (ζ : Vec) :
      T'.frame (U (θ * Complex.I)) ζ = T.frame (U (θ * Complex.I)) (H θ ζ) := by
    rw [hH0, (hT.isInvertible (hU.2.1 _)).self_apply_inverse]
  have hF (w : ℂ) (ζ : Vec) : T'.frame (U w) ζ = T.frame (U w) (H w.im ζ) := by
    have h1 := Real.exp_pos (κ * w.re)
    rw [hU.eq_scaleFibre, (hi' _ _ h1 (hU.2.1 _)).2, (hi _ _ h1 (hU.2.1 _)).2, hF0]
  have hb (θ : ℝ) : Function.Bijective (H θ) := by
    rw [show ⇑(H θ) = _ ∘ _ from funext (hH0 θ)]
    exact (hT.isInvertible (hU.2.1 _)).inverse.bijective.comp
      (hT'.isInvertible (hU.2.1 _)).bijective
  refine (hn.of_real hH hb fun θ a ha => ?_).congr fun θ hθ => ?_
  · obtain ⟨b, hb, h1⟩ := hr _ (hU.2.1 _) a ha
    rwa [hH0, h1, (hT.isInvertible (hU.2.1 _)).inverse_apply_self]
  · have hs := uniqueDiffOn_endStrip (θ * Complex.I) (by simpa [endStrip] using hθ)
    have h1 : HasFDerivAt (fun w : ℂ => (H w.im).restrictScalars ℝ)
        (Complex.imCLM.smulRight ((deriv H θ).restrictScalars ℝ)) (θ * Complex.I) := by
      have h3 : HasFDerivAt (fun w : ℂ => H w.im) _ (θ * Complex.I) :=
        (hH.differentiable (by simp) _).hasFDerivAt.comp _ Complex.imCLM.hasFDerivAt
      refine ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).hasFDerivAt.comp _
        h3).congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun ζ => ?_)
      change fderiv ℝ H (θ * Complex.I : ℂ).im v.im ζ = v.im • deriv H θ ζ
      rw [fderiv_eq_smul_deriv, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rfl
    have h2 := FramedTarget.termOn_gauge hT h hs ((hT.contDiffOn_frame.comp hU.1.contDiffOn
      fun w _ => hU.2.1 w).differentiableOn (by simp) _ (mem_univ _) |>.mono (subset_univ _))
      (hU.2.1 _) h1.differentiableAt.differentiableWithinAt (hb _) (hF _) (.of_forall hF)
    rw [h1.hasFDerivWithinAt.fderivWithin hs] at h2
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    refine h2.trans (congrArg _ (ContinuousLinearMap.ext fun ζ => ?_))
    change (1 : ℂ).im • deriv H θ ζ + Complex.I • Complex.I.im • deriv H θ ζ + _ =
      Complex.I • deriv H θ ζ + _
    rw [Complex.one_im, zero_smul, zero_add, Complex.I_im, one_smul]
    rfl

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

/-- **The index of discs of a cobordism.** -/
theorem hasIndex (D : C.Disc) (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁) :
    D.problem.HasIndex (D.top.degree + 2 +
      ∑ i, (D.chord i).elim (fun b => -(b.degree : ℤ)) fun a => a.degree) := by
  obtain ⟨V₀⟩ := nonempty_linkField h₀.notMem
  obtain ⟨V₁⟩ := nonempty_linkField h₁.notMem
  obtain ⟨Φ, hΦ⟩ := D.exists_isGaugedBy V₀ V₁ hC hJ₀ hJ₁
  have hup (c : LinkChord K₁ p₁) (b : Bool) :
      IsSlowEnd ((C.upperTarget V₀ V₁).endTerm (c.cylinder b))
        (bif b then 2 - c.degree else c.degree + 2) := by
    refine FramedTarget.isSlowEnd_endTerm
      (V₁.isComplex_target hJ₁.contDiffOn fun _ => hJ₁.isTamed) (C.isComplex_upperTarget V₀ V₁ hJ₁)
      rfl (V₁.isInvariant_target hJ₁) (C.isInvariant_upperTarget V₀ V₁ hJ₁) (c.isCylinderMap b)
      (fun y _ a ha => ?_) (V₁.exists_endIndex hJ₁ h₁ c b)
    obtain ⟨e, rfl⟩ : ∃ e : Fin 3 → ℝ, (fun i => (e i : ℂ)) = a :=
      ⟨fun i => (a i).re, funext fun i => Complex.ext rfl (ha i).symm⟩
    refine ⟨fun i => (C.upperChange V₀ (C.map.symm y.1) e i : ℂ), fun i => Complex.ofReal_im _, ?_⟩
    change complexify J₁ (C.upperFrame V₀ V₁) y _ = complexify J₁ V₁.frame y _
    rw [complexify_ofReal, complexify_ofReal]
    rfl
  refine ⟨D.hasRadial hC hJ₁ V₀, D.image_mem_discTargets hC hJ₀ hJ₁, Φ, D.endTerm V₀ V₁,
    fun e => e.elim (D.top.degree + 2) fun i => (D.chord i).elim (fun b => b.degree + 2)
      fun a => 2 - a.degree, hΦ, ?_, ?_⟩
  · rintro (_ | i)
    · exact hup D.top false
    · simp only [endTerm, Option.elim]
      rcases D.chord i with c | c
      · exact V₀.exists_endIndex hJ₀ h₀ c false
      · exact hup c true
  · have h (i : Fin D.arity) : (D.chord i).elim (fun b => -(b.degree : ℤ)) (fun a => a.degree) =
        2 - (D.chord i).elim (fun b => (b.degree : ℤ) + 2) fun a => 2 - a.degree := by
      rcases D.chord i with c | c
      · simp
      · simp
    have h' : (D.problem.unknowns : ℤ) = D.arity * 2 := Nat.cast_mul _ _
    simp only [h, h', Option.elim, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [add_sub, sub_add_eq_add_sub]
    rfl

end Cobordism.Disc

end KnotContact

end
