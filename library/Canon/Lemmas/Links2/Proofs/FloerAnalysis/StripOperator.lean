/-
The Cauchy-Riemann operator of a coefficient in the Floer proofs and the official one.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.CauchyRiemann
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The Cauchy-Riemann operator of a coefficient

For a family `A` of real linear maps on the strip the proofs about moduli spaces of discs use the
bounded operator `FloerAnalysis.CR.crOperator A`.  Officially a bounded operator is the
Cauchy-Riemann operator with the term `A` when it has the values `∂ξ/∂s + i ∂ξ/∂t + A ξ`.  The two
agree exactly when `A` is measurable and essentially bounded on the strip; for all other `A` the
operator of the proofs is zero, which is no Cauchy-Riemann operator.

## Main statements

* `Published2.Links.StripOperator.isCauchyRiemannOperator_iff_eq_crOperator`.
* `Published2.Links.StripOperator.isCauchyRiemannOperator_crOperator_iff`.
-/

open MeasureTheory Set FloerAnalysis FloerAnalysis.CR
open scoped ENNReal ContDiff

noncomputable section

namespace Published2.Links.StripOperator

/-- A continuously differentiable map with compact support that meets the boundary conditions is a
section of the strip. -/
theorem exists_section_of_hasCompactSupport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ V} {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hb : ∀ t : ℝ, u (0, t) ∈ F₀ t ∧ u (1, t) ∈ F₁ t) :
    ∃ ξ : stripBoundarySpace F₀ F₁ p,
      ⇑(ξ : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
          fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1)) := by
  have he : Continuous fun x : ℝ × ℝ => Real.exp |x.2| := by fun_prop
  obtain ⟨C, hC⟩ := (he.smul hu.continuous).bounded_above_of_compact_support hc.smul_left
  obtain ⟨C', hC'⟩ := (he.smul (hu.continuous_fderiv one_ne_zero)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ)).smul_left
  have key : ∀ (a : ℝ) (x : ℝ × ℝ), Real.exp |x.2| * a ≤ max C C' →
      a ≤ max C C' * Real.exp (-1 * |x.2|) := fun a x h => by
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  refine exists_section_of_decay hu one_pos (C := max C C') (fun x _ => ⟨key _ x ?_, key _ x ?_⟩) hb
  · have h := hC x
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs, Real.abs_exp] at h
    exact h.trans (le_max_left _ _)
  · have h := hC' x
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs, Real.abs_exp] at h
    exact h.trans (le_max_right _ _)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The linear maps on jets of a family `A` of linear maps are essentially bounded exactly when the
family is. -/
theorem memLp_crJet_iff :
    MemLp (fun x => crJet (A x)) ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ↔
      MemLp A ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  constructor
  · intro h
    have h' := ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) _ (Fin d → ℂ)).flip
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' h
    refine h'.ae_eq (Filter.Eventually.of_forall fun x => ContinuousLinearMap.ext fun v => ?_)
    simp
  · intro h
    have h' := (memLp_top_const (crJet (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).add
      (((ContinuousLinearMap.compL ℝ _ (Fin d → ℂ) (Fin d → ℂ)).flip
        (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' h)
    refine h'.ae_eq (Filter.Eventually.of_forall fun x => ContinuousLinearMap.ext fun q => ?_)
    simp

/-- **The operators agree.**  For a measurable and essentially bounded family `A` of linear maps on
the strip, with any boundary conditions and any exponent, a bounded operator is the official
Cauchy-Riemann operator with the term `A` exactly when it is `FloerAnalysis.CR.crOperator A`. -/
theorem isCauchyRiemannOperator_iff_eq_crOperator
    (hA : MemLp A ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    {D : stripBoundarySpace F₀ F₁ p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))} :
    IsCauchyRiemannOperator A D ↔ D = crOperator A := by
  have h : IsCauchyRiemannOperator A (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A) := fun ξ =>
    (Published2.Links.FloerAnalysis.coeffMap_ae_eq_of_memLp (memLp_crJet_iff.2 hA) (jet ξ)).trans
      (Filter.Eventually.of_forall fun _ => crJet_apply _ _)
  exact ⟨fun h' => isCauchyRiemannOperator_unique h' h, fun h' => h' ▸ h⟩

/-- The zero operator is never a Cauchy-Riemann operator in positive dimension: it would kill a
bump map `u` and its product with the coordinate `s`, but the two values differ by `u`. -/
theorem not_isCauchyRiemannOperator_zero (hd : d ≠ 0) :
    ¬ IsCauchyRiemannOperator A (0 : stripBoundarySpace F₀ F₁ p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) := by
  intro h
  let k : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  let w : ContDiffBump ((1 / 2, 0) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let u : ℝ × ℝ → Fin d → ℂ := fun x => w x • Pi.single k 1
  have hw0 : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → w x = 0 := fun x hx => by
    refine w.zero_of_le_dist (le_trans ?_ (le_max_left _ _))
    rcases hx with hx | hx <;> rw [hx, Real.dist_eq] <;> norm_num [abs_of_pos, abs_of_neg]
  have hu : ContDiff ℝ 1 u := w.contDiff.smul contDiff_const
  have hc : HasCompactSupport u := w.hasCompactSupport.smul_right
  have hu0 : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → u x = 0 := fun x hx => by
    simp only [u, hw0 x hx, zero_smul]
  obtain ⟨ξ, hξ⟩ := exists_section_of_hasCompactSupport (p := p) (F₀ := F₀) (F₁ := F₁) hu hc
    fun t => ⟨by rw [hu0 _ (Or.inl rfl)]; exact zero_mem _,
      by rw [hu0 _ (Or.inr rfl)]; exact zero_mem _⟩
  obtain ⟨η, hη⟩ := exists_section_of_hasCompactSupport (p := p) (F₀ := F₀) (F₁ := F₁)
    (contDiff_fst.smul hu) hc.smul_left
    fun t => ⟨by rw [Pi.smul_apply', hu0 _ (Or.inl rfl), smul_zero]; exact zero_mem _,
      by rw [Pi.smul_apply', hu0 _ (Or.inr rfl), smul_zero]; exact zero_mem _⟩
  have key : u =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] 0 := by
    filter_upwards [hξ, hη, h ξ, h η, Lp.coeFn_zero (Fin d → ℂ) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))] with x h₁ h₂ h₃ h₄ h₀
    rw [zero_apply, h₀, h₁] at h₃
    rw [zero_apply, h₀, h₂] at h₄
    have hf : fderiv ℝ (Prod.fst • u) x =
        x.1 • fderiv ℝ u x + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (u x) :=
      (hasFDerivAt_fst.smul (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simp only [hf, Pi.smul_apply', Pi.zero_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul, zero_smul,
      add_zero, map_smul] at h₃ h₄ ⊢
    have h₅ : x.1 • (fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + A x (u x)) +
        u x = 0 := by
      rw [h₄, smul_add, smul_add, smul_comm Complex.I]
      abel
    rwa [← h₃, smul_zero, zero_add] at h₅
  have h1 := eqOn_strip key hu.continuous.continuousOn continuousOn_const
    (x := (1 / 2, 0)) ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  have h2 := congrFun h1 k
  simp only [u, w.one_of_mem_closedBall (Metric.mem_closedBall_self w.rIn_pos.le), one_smul,
    Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- The operator of the proofs for a family `A` of linear maps is the official Cauchy-Riemann
operator with the term `A` exactly when `A` is measurable and essentially bounded on the strip. -/
theorem isCauchyRiemannOperator_crOperator_iff :
    IsCauchyRiemannOperator A (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A) ↔
      MemLp A ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  refine ⟨fun h => ?_, fun hA => (isCauchyRiemannOperator_iff_eq_crOperator hA).2 rfl⟩
  by_contra hA
  obtain rfl | hd := eq_or_ne d 0
  · have h0 : A = fun _ => 0 :=
      funext fun x => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
    rw [h0] at hA
    exact hA (memLp_top_const 0)
  have h0 : crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A = 0 := by
    rw [crOperator, coeffMap, dif_neg fun h => hA (memLp_crJet_iff.1 h)]
    exact ContinuousLinearMap.zero_comp _
  exact not_isCauchyRiemannOperator_zero hd (h0 ▸ h)

end Published2.Links.StripOperator
