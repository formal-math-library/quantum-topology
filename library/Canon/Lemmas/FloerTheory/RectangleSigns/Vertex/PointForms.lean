/-
Borders on the punctured strip whose equations are evaluations at points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PatchedValue
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues

/-!
# Evaluations as equations of borders

A cut-off of a neck is exactly one or zero at a given point once the neck is long, so borders
whose equations evaluate sections at points become exact blocks of a patching.  The Banach spaces
of the punctured strip realise themselves with these equations, and an orientation of borders
with bounded equations is one of these borders.

## Main definitions

* `FloerTheory.RectangleSigns.pointEval`: the evaluation at a point.
* `FloerTheory.RectangleSigns.pointForms`: the evaluations followed by forms.
* `FloerTheory.RectangleSigns.pointRealisation`: the Banach spaces with these forms.

## Main results

* `FloerTheory.RectangleSigns.pointForms_subset`: they are bounded.
* `FloerTheory.RectangleSigns.IsPathSign.mono_forms`: orientations restrict to fewer forms.
-/

open Set Filter MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The evaluation of a section at a point. -/
def pointEval (hp : 2 < p) (hp' : p ≠ ⊤) (x : ℝ × ℝ) :
    PuncturedSections d hC p →L[ℝ] (Fin d → ℂ) :=
  LinearMap.mkContinuous ((LinearMap.proj x).comp Punctured.rep)
    (Punctured.exists_norm_rep_le hp hp').choose fun ξ =>
      (Punctured.exists_norm_rep_le hp hp').choose_spec.2 ξ x

/-- The value of the evaluation. -/
@[simp]
theorem pointEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (x : ℝ × ℝ) (ξ : PuncturedSections d hC p) :
    pointEval hp hp' x ξ = Punctured.rep ξ x :=
  rfl

variable (d p hC) in
/-- The forms of evaluations at points off the punctures. -/
def pointForms : Set (PuncturedSections d hC p → ℝ) :=
  {q | ∃ x ∈ puncturedStrip C, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (Punctured.rep ξ x)}

/-- These forms are bounded. -/
theorem pointForms_subset (hp : 2 < p) (hp' : p ≠ ⊤) :
    pointForms d p hC ⊆ boundedForms (PuncturedSections d hC p) := by
  rintro _ ⟨x, -, ℓ, rfl⟩
  exact ⟨ℓ.comp (pointEval hp hp' x), rfl⟩

/-- The zero form is one of them. -/
theorem zero_mem_pointForms : (fun _ => (0 : ℝ)) ∈ pointForms d p hC :=
  ⟨(1 / 2, 0), Punctured.interior_strip_subset (mem_interior_strip_iff.2 ⟨by norm_num, by norm_num⟩),
    0, rfl⟩

variable (d hC) in
/-- The Banach spaces of the punctured strip, with evaluations as forms. -/
def pointRealisation (hp : 2 < p) (hp' : p ≠ ⊤) :
    Realisation (⊤ : Submodule ℝ (PuncturedSections d hC p))
      (⊤ : Submodule ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C))) (pointForms d p hC)
      (PuncturedSections d hC p) (Lp (Fin d → ℂ) p (puncturedMeasure C)) where
  emb := Submodule.subtype ⊤
  tgt := Submodule.subtype ⊤
  emb_injective := Subtype.val_injective
  tgt_injective := Subtype.val_injective
  denseRange_tgt := Function.Surjective.denseRange fun e => ⟨⟨e, trivial⟩, rfl⟩
  exists_form := by
    rintro _ ⟨x, -, ℓ, rfl⟩
    exact ⟨ℓ.comp (pointEval hp hp' x), fun _ => rfl⟩
  forms_separate u hu := Subtype.ext (by
    refine eq_zero_of_rep_ae hp hp' ?_
    filter_upwards [ae_mem_puncturedStrip C] with x hx
    funext k
    exact Complex.ext
      (hu _ ⟨x, hx, Complex.reCLM.comp (ContinuousLinearMap.proj k), rfl⟩)
      (hu _ ⟨x, hx, Complex.imCLM.comp (ContinuousLinearMap.proj k), rfl⟩))

/-- A bounded operator realises itself. -/
theorem pointRealisation_realises (hp : 2 < p) (hp' : p ≠ ⊤)
    (L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    (pointRealisation d hC hp hp').Realises L L where
  isLinearMap := ⟨fun u v => L.map_add u.1 v.1, fun c u => L.map_smul c u.1⟩
  mapsTo _ := trivial
  comm _ := rfl
  regular w _ _ := ⟨⟨w, trivial⟩, rfl⟩

section Mono

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {Q Q' : Set (U → ℝ)} {D : ℝ → U → T} {o : ℝ → Border U T → ℤ}

omit [CompleteSpace W] [CompleteSpace E] in
/-- A framing stays one for more forms. -/
theorem isFraming_mono {b : Border U T} {D : U → T} (h : b.IsFraming D U0 T0 Q') (hQ : Q' ⊆ Q) :
    b.IsFraming D U0 T0 Q :=
  ⟨h.1, fun i => hQ (h.2.1 i), h.2.2⟩

omit [CompleteSpace W] [CompleteSpace E] in
/-- For framings the relative sign does not depend on the forms. -/
theorem relSign_mono {f g : Border U T} {D : U → T} (hf : f.IsFraming D U0 T0 Q')
    (hg : g.IsFraming D U0 T0 Q') (hQ : Q' ⊆ Q) :
    relSign D (U0 : Set U) T0 Q f g = relSign D (U0 : Set U) T0 Q' f g := by
  simp [relSign, hf, hg, isFraming_mono hf hQ, isFraming_mono hg hQ]

/-- **An orientation restricts to fewer forms.** -/
theorem IsPathSign.mono_forms (h : IsPathSign U0 T0 Q D o) (R : Realisation U0 T0 Q W E)
    {L : ℝ → W →L[ℝ] E} (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ) ∧ IsFredholm (L τ))
    (hc : ContinuousOn L (Icc 0 1)) (hQ : Q' ⊆ Q) : IsPathSign U0 T0 Q' D o where
  eq_one_or τ hτ f hf := h.eq_one_or τ hτ f (isFraming_mono hf hQ)
  mul_relSign τ hτ f g hf hg := by
    rw [← relSign_mono hf hg hQ]
    exact h.mul_relSign τ hτ f g (isFraming_mono hf hQ) (isFraming_mono hg hQ)
  transport a ha b hb f g σ hf hg hσ := by
    refine h.transport a ha b hb f g σ (isFraming_mono hf hQ) (isFraming_mono hg hQ) ?_
    obtain ⟨hlin, N, r, G, h0, h1, hm, hG, -, hσ⟩ := hσ
    have hγ : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc (0 : ℝ) 1) := fun t ht => by
      have := Convex.add_smul_sub_mem (convex_Icc (0 : ℝ) 1) ha hb ht
      simpa [smul_eq_mul] using this
    have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
    have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
      Icc_subset_Icc (hr _).1 (hr _).2
    have hc' : ContinuousOn (fun t => L (a + t * (b - a))) (Icc 0 1) :=
      hc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hγ
    have hm' : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
      hm.monotone (Fin.castSucc_le_succ i)
    have e0 : r ((0 : Fin (N + 1)).castSucc) = 0 := by simp [h0]
    have e1 : r ((Fin.last N).succ) = 1 := by simp [Fin.succ_last, h1]
    refine ⟨hlin, N, r, G, h0, h1, hm, fun i t ht => isFraming_mono (hG i t ht) hQ, fun i w hw y =>
      R.continuousOn_solve (fun t ht => (hR _ (hγ (hsub i ht))).1)
        (fun t ht => (hR _ (hγ (hsub i ht))).2) (hc'.mono (hsub i))
        (fun t ht => isFraming_mono (hG i t ht) hQ) w hw y, ?_⟩
    rw [← hσ, relSign_mono (by simpa using hf)
        (hG 0 0 ⟨e0.le, e0 ▸ hm' 0⟩) hQ,
      relSign_mono (hG (Fin.last N) 1 ⟨(hm' _).trans_eq e1, e1.ge⟩) (by simpa using hg) hQ,
      Finset.prod_congr rfl fun i _ => relSign_mono
        (hG i.castSucc _ ⟨hm.monotone (Fin.castSucc_le_castSucc_iff.2 Fin.castSucc_lt_succ.le),
          le_of_eq (by rw [Fin.succ_castSucc])⟩)
        (hG i.succ _ ⟨le_rfl, hm' _⟩) hQ]

end Mono

end FloerTheory.RectangleSigns

end
