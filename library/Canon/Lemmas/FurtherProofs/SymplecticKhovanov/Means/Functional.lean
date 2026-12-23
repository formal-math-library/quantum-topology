/-
Functionals of the sections of a chart family that see a window in time.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Charts

/-!
# Functionals that see a window in time

Discs are glued with normalisations that see only a bounded part of the strip.  The values at points
are of this kind, and so are the derivatives of means.

## Main definitions and results

* `SeidelSmith.IsWindowForm`: functionals of the sections that see a window in time.
* `SeidelSmith.isWindowForm_evalForm`: values at points.
* `SeidelSmith.MeanCondition.exists_slopeForm`: the derivative of a mean.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- The functional `Λ` sees a window in time: on the sections that are bounded by `m` there it is
bounded by a multiple of `m`. -/
def IsWindowForm (Λ : StripSections d p →L[ℝ] G) : Prop :=
  ∃ R C : ℝ, ∀ (η : StripSections d p) (m : ℝ), 0 ≤ m →
    (∀ q ∈ strip, |q.2| ≤ R → ‖CR.rep η q‖ ≤ m) → ‖Λ η‖ ≤ C * m

namespace IsWindowForm

variable {Λ Λ' : StripSections d p →L[ℝ] G}

/-- The functional followed by a linear map. -/
theorem comp (h : IsWindowForm Λ) (L : G →L[ℝ] G') : IsWindowForm (L.comp Λ) := by
  obtain ⟨R, C, hC⟩ := h
  refine ⟨R, ‖L‖ * C, fun η m hm hη => (L.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC η m hm hη) (norm_nonneg _)

/-- The sum of two functionals. -/
theorem add (h : IsWindowForm Λ) (h' : IsWindowForm Λ') : IsWindowForm (Λ + Λ') := by
  obtain ⟨R, C, hC⟩ := h
  obtain ⟨R', C', hC'⟩ := h'
  refine ⟨max R R', C + C', fun η m hm hη => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC η m hm fun q hq hR => hη q hq (hR.trans (le_max_left _ _)))
    (hC' η m hm fun q hq hR => hη q hq (hR.trans (le_max_right _ _)))

/-- Finitely many functionals together. -/
theorem pi {n : ℕ} {Λ : Fin n → StripSections d p →L[ℝ] ℝ} (h : ∀ i, IsWindowForm (Λ i)) :
    IsWindowForm (ContinuousLinearMap.pi Λ) := by
  choose R C hC using h
  refine ⟨∑ i, |R i|, ∑ i, |C i|, fun η m hm hη =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  refine (hC i η m hm fun q hq hR => hη q hq (hR.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))))).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hm)

/-- The functional vanishes on the sections that vanish in a window. -/
theorem exists_window (h : IsWindowForm Λ) : ∃ w : ℝ, ∀ η : StripSections d p,
    (∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |q.2| ≤ w → CR.jet η q = 0) →
      Λ η = 0 := by
  obtain ⟨R, C, hC⟩ := h
  refine ⟨R + 1, fun η hη => norm_le_zero_iff.1 ((hC η 0 le_rfl fun q hq hR => ?_).trans_eq
    (mul_zero C))⟩
  exact GLUB.norm_rep_le_of_ae η (O := {q | |q.2| < R + 1})
    (isOpen_lt continuous_snd.abs continuous_const)
    (hη.mono fun q h hq => by rw [h (le_of_lt hq)]; simp) q hq (show |q.2| < R + 1 by linarith)

end IsWindowForm

/-- The value of a form at a point of the strip sees a window. -/
theorem isWindowForm_evalForm (hp : 2 < p) (hp' : p ≠ ⊤) (q : strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    IsWindowForm (Orientation.evalForm hp hp' q ℓ) :=
  ⟨|q.1.2|, ‖ℓ‖, fun _ _ _ hη => (ℓ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hη q q.2 le_rfl) (norm_nonneg _))⟩

/-- Means of linear forms over a compact part of the strip. -/
theorem exists_integralForm (hp : 2 < p) (hp' : p ≠ ⊤) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ strip) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] G} (hB : ContinuousOn B K) :
    ∃ Λ : StripSections d p →L[ℝ] G, IsWindowForm Λ ∧ ∀ η, Λ η = ∫ q, B q (CR.rep η q) ∂μ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hB
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨A, hA0, hA⟩ := TR.exists_norm_rep_le (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp hp'
  have hmem : ∀ᵐ q ∂μ, q ∈ K := hμ
  have hint : ∀ η : StripSections d p, Integrable (fun q => B q (CR.rep η q)) μ := fun η => by
    have h := (hB.clm_apply ((CR.continuousOn_rep η).mono hKs)).integrableOn_compact (μ := μ) hK
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
  have hle : ∀ (η : StripSections d p) (m : ℝ), 0 ≤ m → (∀ q ∈ K, ‖CR.rep η q‖ ≤ m) →
      ‖∫ q, B q (CR.rep η q) ∂μ‖ ≤ |M| * μ.real univ * m := fun η m hm hη => by
    refine (norm_integral_le_of_norm_le_const (C := |M| * m) (hmem.mono fun q hq => ?_)).trans_eq
      (by ring)
    exact ((B q).le_opNorm _).trans (mul_le_mul ((hM q hq).trans (le_abs_self M)) (hη q hq)
      (norm_nonneg _) (abs_nonneg M))
  let f : StripSections d p →ₗ[ℝ] G :=
    { toFun := fun η => ∫ q, B q (CR.rep η q) ∂μ
      map_add' := fun η η' => by
        rw [← integral_add (hint η) (hint η')]
        exact integral_congr_ae (.of_forall fun q => by simp)
      map_smul' := fun c η => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (.of_forall fun q => by simp) }
  refine ⟨f.mkContinuous (|M| * μ.real univ * A) fun η => ?_, ⟨R, |M| * μ.real univ,
    fun η m hm hη => hle η m hm fun q hq => hη q (hKs hq) ?_⟩, fun η => rfl⟩
  · refine (hle η (A * ‖η‖) (by positivity) fun q hq => hA η q (hKs hq)).trans_eq (by ring)
  · exact (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (mem_closedBall_zero_iff.1 (hR hq))

namespace MeanCondition

variable {k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {h : MeanCondition d X k} {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The derivative of the submersion along the fibres of a chart family is continuous. -/
theorem continuousOn_form_comp (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    ContinuousOn (fun a => (h.form a.1 (Φ a)).comp (GLUB.fibreDeriv Φ a))
      (V ∩ (fun a => (a.1, Φ a)) ⁻¹' h.source) := by
  have hg : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun a => (a.1, Φ a)) V := contDiffOn_fst.contMDiffOn.prodMk hΦ.contMDiffOn
  have hO := hg.continuousOn.isOpen_inter_preimage hΦ.isOpen_source h.isOpen_source
  have hf : ContDiffOn ℝ ∞ (fun a => h.toFun (a.1, Φ a))
      (V ∩ (fun a => (a.1, Φ a)) ⁻¹' h.source) := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_toFun.comp (hg.mono inter_subset_left) fun a ha => ha.2)
  refine ((hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).congr fun a ha =>
      (hasFDerivAt_fibre hΦ ha.1 ha.2).unique ?_
  exact HasFDerivAt.comp (f := fun w => (a.1, w)) a.2
    ((hf.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_right a.1 a.2)

/-- **The derivative of a mean** at a disc as a functional of the sections of a chart family. -/
theorem exists_slopeForm (hp : 2 < p) (hp' : p ≠ ⊤) (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hdef : h.IsDefinedAt (stripForm u)) :
    ∃ Λ : StripSections d p →L[ℝ] Fin k → ℝ, IsWindowForm Λ ∧ ∀ η, Λ η = h.slope (stripForm u)
      fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q) := by
  have hs : h.support ⊆ strip := h.support_subset.trans TR.openStrip_subset_strip
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  have hB : ContinuousOn (fun q => (h.coeff q).comp ((h.form q (Φ (q, CR.rep ξ q))).comp
      (GLUB.fibreDeriv Φ (q, CR.rep ξ q)))) h.support :=
    h.continuous_coeff.continuousOn.clm_comp ((continuousOn_form_comp hΦ).comp
      (continuousOn_id.prodMk ((CR.continuousOn_rep ξ).mono hs)) fun q hq =>
        ⟨hΦ.rep_mem_source hξ (hs hq), by
          have := hdef q hq
          rwa [hξ.2 q (hs hq)] at this⟩)
  obtain ⟨Λ, hΛ, h1⟩ := exists_integralForm hp hp' h.isCompact_support hs h.weight_compl_support hB
  refine ⟨Λ, hΛ, fun η => (h1 η).trans (integral_congr_ae ?_)⟩
  have hmem : ∀ᵐ q ∂h.weight, q ∈ h.support := h.weight_compl_support
  exact hmem.mono fun q hq => by simp [hξ.2 q (hs hq)]

end MeanCondition

end SeidelSmith
