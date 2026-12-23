/-
The projections onto a smooth path of totally real subspaces form a smooth family.
-/
import Canon.FloerAnalysis.TotallyReal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The real part for a totally real subspace

If `F` is a totally real subspace of `ℂ^d` of dimension `d`, then `ℂ^d` is the direct sum of `F` and
`i F`.  The projection onto `F` that vanishes on `i F` takes the real part with respect to `F`.
Along a smooth path of such subspaces these projections form a smooth family.

## Main results

* `Published2.Links.TotallyRealProjection.sup_eq_top`: a totally real subspace and its image under
  `i` span `ℂ^d`.
* `Published2.Links.TotallyRealProjection.exists_projection`: the smooth family of projections.
-/

open scoped ContDiff

open FloerAnalysis Set

noncomputable section

namespace Published2.Links.TotallyRealProjection

variable {d : ℕ} {F : Submodule ℝ (Fin d → ℂ)} {e : Fin d → Fin d → ℂ}

/-- The complex linear combination of the vectors `e k` with given coefficients. -/
private def combine (e : Fin d → Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ∑ k, (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ).smulRight (e k)

private theorem combine_apply (z : Fin d → ℂ) : combine e z = ∑ k, z k • e k := by
  simp [combine]

/-- The vector of the real parts of the entries. -/
private def realPart (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    (Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.proj k)

private theorem realPart_apply (z : Fin d → ℂ) (k : Fin d) : realPart d z k = ((z k).re : ℂ) :=
  rfl

private theorem injective_combine (hF : IsTotallyReal F)
    (he : Submodule.span ℝ (range e) = F) : Function.Injective (combine e) := by
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, he, hF.1, Fintype.card_fin]
  have hmem : ∀ x : Fin d → ℝ, ∑ k, x k • e k ∈ F := fun x => he ▸
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : ∑ k, (z k).re • e k + Complex.I • ∑ k, (z k).im • e k = 0 := by
    rw [← hz, combine_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im (z k)]
    ring
  have h2 : ∑ k, (z k).im • e k = 0 := hF.2 _ (hmem _) (by
    rw [eq_neg_of_add_eq_zero_right h1]
    exact neg_mem (hmem _))
  rw [h2, smul_zero, add_zero] at h1
  ext k
  exact Complex.ext (Fintype.linearIndependent_iff.1 hli _ h1 k)
    (Fintype.linearIndependent_iff.1 hli _ h2 k)

/-- The complex linear combinations as an isomorphism. -/
private def combineEquiv (he : Function.Injective (combine e)) :
    (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
  (LinearEquiv.ofInjectiveEndo (combine e : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
    he).toContinuousLinearEquiv

private theorem coe_combineEquiv (he : Function.Injective (combine e)) :
    (combineEquiv he : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = combine e := by
  ext v
  rfl

/-- A totally real subspace of dimension `d` and its image under `i` span `ℂ^d`. -/
theorem sup_eq_top (hF : IsTotallyReal F) :
    F ⊔ F.map ((Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) = ⊤ := by
  refine Submodule.eq_top_of_disjoint _ _ ?_ (Submodule.disjoint_def.2 fun v hv hv' => ?_)
  · have hi : Function.Injective ((Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) := fun v w h => by
      simpa using h
    rw [← (Submodule.equivMapOfInjective _ hi F).finrank_eq, hF.1, Module.finrank_pi_fintype]
    simp [mul_two]
  · obtain ⟨w, hw, rfl⟩ := hv'
    have : w = 0 := hF.2 w hw hv
    simp [this]

/-- **The real part with respect to a totally real subspace.**  Along a smooth path of totally real
subspaces `F t` the projections onto `F t` that vanish on `i F t` form a smooth family. -/
theorem exists_projection {F : ℝ → Submodule ℝ (Fin d → ℂ)} (hF : IsTotallyRealPath F) :
    ∃ P : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ P ∧ ∀ t,
      LinearMap.IsProj (F t) (P t) ∧ ∀ v ∈ F t, P t (Complex.I • v) = 0 := by
  obtain ⟨hT, e, he, hs⟩ := hF
  have hi := fun t => injective_combine (hT t) (hs t)
  have hE : ContDiff ℝ ∞ fun t => combine (e t) := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    simp only [combine_apply]
    exact ContDiff.sum fun k _ => (contDiff_pi.1 he k).const_smul (v k)
  refine ⟨fun t => (combine (e t)).comp ((realPart d).comp (combine (e t)).inverse), ?_,
    fun t => ?_⟩
  · refine hE.clm_comp (contDiff_const.clm_comp (contDiff_iff_contDiffAt.2 fun t => ?_))
    have := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (combineEquiv (hi t))
    rw [coe_combineEquiv] at this
    exact this.comp t hE.contDiffAt
  · have hinv : ∀ z, (combine (e t)).inverse (combine (e t) z) = z := fun z => by
      rw [← coe_combineEquiv (hi t), ContinuousLinearMap.inverse_equiv]
      exact (combineEquiv (hi t)).symm_apply_apply z
    have hreal : ∀ v ∈ F t, ∃ x : Fin d → ℝ, v = combine (e t) fun k => (x k : ℂ) :=
      fun v hv => by
        rw [← hs t] at hv
        obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
        exact ⟨x, by rw [← hx, combine_apply]; simp⟩
    refine ⟨⟨fun v => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
    · rw [← hs t]
      simp only [ContinuousLinearMap.comp_apply, combine_apply, realPart_apply]
      exact Submodule.sum_mem _ fun k _ => by
        rw [Complex.coe_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · obtain ⟨x, rfl⟩ := hreal v hv
      simp only [ContinuousLinearMap.comp_apply, hinv]
      congr 1
    · obtain ⟨x, rfl⟩ := hreal v hv
      have : Complex.I • combine (e t) (fun k => (x k : ℂ)) =
          combine (e t) fun k => Complex.I * (x k : ℂ) := by
        simp only [combine_apply, Finset.smul_sum, smul_smul]
      rw [this]
      simp only [ContinuousLinearMap.comp_apply, hinv]
      rw [show realPart d (fun k => Complex.I * (x k : ℂ)) = 0 by ext k; simp [realPart_apply],
        map_zero]

end Published2.Links.TotallyRealProjection
