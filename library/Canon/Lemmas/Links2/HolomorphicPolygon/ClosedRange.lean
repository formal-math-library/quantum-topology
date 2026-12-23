import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay
import Canon.Lemmas.Links2.HolomorphicPolygon.TestFields
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Solvability for smooth right-hand sides

The official regular polygons ask that the linearised equation can be solved for every smooth
right-hand side with compact support inside the disc.  In the proofs the linearised operator is onto
`L^p`.  A Fredholm operator has a closed image, also together with the terms that come from a
parameter, and the smooth fields are dense, so the first implies the second.

## Main results

* `Published2.Links.HolomorphicPolygon.surjective_of_testFields`
-/

open FloerAnalysis HeegaardFloer MeasureTheory Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace Published2.Links.HolomorphicPolygon

/-- The factor between the plain and the scaled derivatives is smooth inside the strip. -/
theorem contDiffAt_unscale (C : Finset ℝ) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    ContDiffAt ℝ ∞ (Punctured.unscale C) x := by
  have hz : Complex.equivRealProdCLM.symm x ∈ complexStrip := by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply] using hx.1
  have hE : ∀ c : ℝ, ContDiff ℝ ∞ fun y : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm y) :=
    fun c => by
      simp only [cornerExp]
      fun_prop
  refine ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun c _ => ?_))
    (zero_lt_one.trans_le (one_le_puncturedDensity C x)).ne'
  have hne : 1 - cornerExp c (Complex.equivRealProdCLM.symm x) ≠ 0 := fun h => by
    have := im_cornerExp_pos (c := c) hz
    rw [← sub_eq_zero.1 h] at this
    simp at this
  refine ContDiffAt.norm_sq ℝ ?_
  simp only [cornerDeriv, div_eq_mul_inv]
  exact (hE c).contDiffAt.mul ((contDiff_const.sub (hE c)).contDiffAt.inv hne)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An operator is onto when the equation can be solved for smooth right-hand sides.**  Let `L`
be a Fredholm operator from the sections of class `W^{1,p}` of the strip without the punctures `C`
to `L^p`, given by the formula `∂ξ/∂s + A ∂ξ/∂t + B ξ` in scaled derivatives, and let `M` add the
terms `m e` of a parameter `e`.  If for every smooth `g` with compact support inside the strip the
equation `∂η/∂s + A ∂η/∂t + B η + m e = g` has a solution `(e, η)` with decaying `η`, then `M` and
`L` together are onto. -/
theorem surjective_of_testFields (hp' : p ≠ ⊤)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L : Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : L.IsFredholm)
    (hLval : ∀ η : Punctured.PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C, L η x =
      ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
        A x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
        Punctured.scale C x • B x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1)
    {M : E →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)} {m : E → ℝ × ℝ → Fin d → ℂ}
    (hM : ∀ e, M e =ᵐ[puncturedMeasure C] fun x => Punctured.scale C x • m e x)
    (h : ∀ g : ℝ × ℝ → Fin d → ℂ, HasCompactSupport g → ContDiff ℝ ∞ g → tsupport g ⊆ openStrip →
      ∃ (e : E) (η : ℝ × ℝ → Fin d → ℂ) (K k : ℝ), 0 ≤ K ∧ 0 < k ∧
        Punctured.HasPuncturedDecay C K k η ∧ ∀ x ∈ openStrip,
          fderiv ℝ η x (1, 0) + A x (fderiv ℝ η x (0, 1)) + B x (η x) + m e x = g x) :
    Function.Surjective fun z : E × Punctured.PuncturedSections d hC p => M z.1 + L z.2 := by
  set T : E × Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
    M.coprod L with hT
  have := hL.finite_coker
  have hcl : IsClosed (T.range : Set (Lp (Fin d → ℂ) p (puncturedMeasure C))) := by
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient hL.isClosed_range ?_
    rintro _ ⟨ξ, rfl⟩
    exact ⟨(0, ξ), by simp [hT]⟩
  have hsub : {f : Lp (Fin d → ℂ) p (puncturedMeasure C) | ∃ g : ℝ × ℝ → Fin d → ℂ,
      f =ᵐ[puncturedMeasure C] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        tsupport g ⊆ openStrip} ⊆ (T.range : Set (Lp (Fin d → ℂ) p (puncturedMeasure C))) := by
    rintro f ⟨g, hfg, hgc, hgs, hgo⟩
    have hsm : ContDiff ℝ ∞ fun x => Punctured.unscale C x • g x := by
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ tsupport g
      · exact (contDiffAt_unscale C (hgo hx)).smul hgs.contDiffAt
      · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy, Pi.zero_apply, smul_zero]
    have hcs : HasCompactSupport fun x => Punctured.unscale C x • g x :=
      HasCompactSupport.smul_left (f := Punctured.unscale C) hgc
    obtain ⟨e, η, K, k, hK, hk, hη, heq⟩ := h (fun x => Punctured.unscale C x • g x) hcs hsm
      ((tsupport_smul_subset_right (Punctured.unscale C) g).trans hgo)
    obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := hC) hp' hK hk hη
    have hsub : openStrip ⊆ Punctured.puncturedStrip C := fun x hx =>
      Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hx)
    have hξ' : EqOn (Punctured.rep ξ) η openStrip := hξ.mono hsub
    refine ⟨(e, ξ), Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (M e) (L ξ), hM e, hLval ξ,
      Punctured.jet_ae_eq_fderiv ξ ((hη.contDiffOn.mono hsub).congr hξ'),
      Punctured.ae_mem_interior C, hfg] with x h1 h2 h3 h4 h5 h6
    have hx : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ h5
    have hd : fderiv ℝ (Punctured.rep ξ) x = fderiv ℝ η x :=
      (Filter.eventuallyEq_of_mem (isOpen_openStrip.mem_nhds hx) hξ').fderiv_eq
    have h7 : T (e, ξ) = M e + L ξ := by simp [hT]
    show T (e, ξ) x = f x
    rw [h7, h1, Pi.add_apply, h2, h3, h4, h6]
    simp only [hd, hξ' hx, map_smul]
    have h8 := congrArg (Punctured.scale C x • ·) (heq x hx)
    simp only [smul_add, smul_smul, (Punctured.scale_spec C x).2.2, one_smul] at h8
    rw [← h8]
    abel
  have huniv := hcl.closure_eq ▸ ((dense_testFields C hp').mono hsub).closure_eq
  intro f
  obtain ⟨z, hz⟩ : f ∈ (T.range : Set (Lp (Fin d → ℂ) p (puncturedMeasure C))) := by
    rw [huniv]
    exact mem_univ f
  exact ⟨z, by simpa [hT] using hz⟩

end Published2.Links.HolomorphicPolygon
