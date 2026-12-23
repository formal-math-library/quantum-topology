/-
Values of a smooth one-form along a smooth path, and the existence of holonomies.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Parallel transport along smooth paths

The value of a smooth one-form on the velocity of a smooth path is continuous in the time. So a
connection with values in a finite-dimensional algebra has a holonomy along every smooth path.

## Main statements

* `FurtherTheory.BoundaryValues.continuousOn_apply_velocity`
* `FurtherTheory.BoundaryValues.exists_hasHolonomyAlong`
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace FurtherTheory.BoundaryValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value of a smooth one-form on the velocity of a smooth path depends continuously on the
time. -/
theorem continuousOn_apply_velocity {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm I η) {Γ : ℝ → M} (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) :
    ContinuousOn (fun t => η (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)])
      (Icc 0 1) := by
  intro t₀ ht₀
  set x₀ := Γ t₀ with hx₀
  set e := extChartAt I x₀ with he
  have hsrc : ∀ᶠ t in 𝓝[Icc 0 1] t₀, Γ t ∈ (chartAt H x₀).source :=
    (hΓ t₀ ht₀).continuousWithinAt.eventually
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  have hsm : ContDiffWithinAt ℝ ∞ (e ∘ Γ) (Icc 0 1) t₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (mem_chart_source H x₀)).comp_contMDiffWithinAt t₀ (hΓ t₀ ht₀))
  -- the velocity read in the chart
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (chartAt H x₀).source →
      HasDerivWithinAt (e ∘ Γ) (tangentCoordChange I (Γ t) x₀ (Γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ))) (Icc 0 1) t := by
    intro t ht hs
    have h1 := ((hΓ t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 := (hasMFDerivAt_extChartAt (I := I) hs).comp_hasMFDerivWithinAt t h1
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h2
    rw [mfderiv_chartAt_eq_tangentCoordChange hs] at h2
    have h3 : HasFDerivWithinAt (e ∘ Γ) ((tangentCoordChange I (Γ t) x₀ (Γ t)).comp
        (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t)) (Icc 0 1) t := h2
    exact h3.hasDerivWithinAt
  have hd : ContinuousWithinAt (fun t => derivWithin (e ∘ Γ) (Icc 0 1) t) (Icc 0 1) t₀ :=
    (hsm.fderivWithin_right (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)
      ht₀).continuousWithinAt.clm_apply continuousWithinAt_const
  have hform : ContinuousWithinAt (fun t => Manifold.formInChartB I x₀ η ((e ∘ Γ) t))
      (Icc 0 1) t₀ :=
    ContinuousWithinAt.comp (t := range I) (x := t₀) (f := e ∘ Γ)
      (hη.contDiffWithinAt x₀).continuousWithinAt hsm.continuousWithinAt fun t _ => by
      exact mem_range_self _
  have hev : Continuous fun p : (E [⋀^Fin 1]→L[ℝ] V) × (Fin 1 → E) => p.1 p.2 :=
    continuousOn_univ.1 ((ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
      (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
        (E [⋀^Fin 1]→L[ℝ] V) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) V))
      (s := univ)).contDiffOn (n := 0)).continuousOn
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (chartAt H x₀).source →
      η (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)] =
        Manifold.formInChartB I x₀ η ((e ∘ Γ) t) ![derivWithin (e ∘ Γ) (Icc 0 1) t] := by
    intro t ht hs
    rw [(hvel t ht hs).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    have hs' : Γ t ∈ e.source := by rwa [he, extChartAt_source]
    have hy : ∀ y, y = Γ t → ∀ w : E,
        η y (fun i => tangentCoordChange I x₀ y y ((![w] : Fin 1 → E) i)) =
          η (Γ t) ![(tangentCoordChange I x₀ (Γ t) (Γ t) w : E)] := by
      rintro y rfl w
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hv : tangentCoordChange I x₀ (Γ t) (Γ t) (tangentCoordChange I (Γ t) x₀ (Γ t)
        (show E from mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ))) =
          (show E from mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)) := by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hs'⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
    exact (congrArg (fun w : E => η (Γ t) ![w]) hv.symm).trans
      (hy (e.symm (e (Γ t))) (e.left_inv hs') _).symm
  have hd' : ContinuousWithinAt (fun t => (![derivWithin (e ∘ Γ) (Icc 0 1) t] : Fin 1 → E))
      (Icc 0 1) t₀ := continuousWithinAt_pi.2 fun i => by
    rw [Subsingleton.elim i 0]
    exact hd
  refine (hev.continuousAt.comp_continuousWithinAt (hform.prodMk hd')).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hsrc, self_mem_nhdsWithin] with t hs ht
    exact hval t ht hs
  · exact hval t₀ ht₀ (mem_chart_source H x₀)

omit [IsManifold I ∞ M] in
/-- The velocity of the path `t ↦ Γ (s t)` is `s` times that of `Γ`. -/
theorem mfderivWithin_comp_const_mul {Γ : ℝ → M} {s t : ℝ} {J : Set ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hmap : MapsTo (fun u : ℝ => s * u) (Icc 0 1) J)
    (hΓ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ J (s * t)) :
    (show E from mfderivWithin 𝓘(ℝ, ℝ) I (fun u => Γ (s * u)) (Icc 0 1) t (1 : ℝ)) =
      s • (show E from mfderivWithin 𝓘(ℝ, ℝ) I Γ J (s * t) (1 : ℝ)) := by
  have h : HasFDerivWithinAt (fun u : ℝ => s * u)
      (ContinuousLinearMap.toSpanSingleton ℝ s : ℝ →L[ℝ] ℝ) (Icc 0 1) t := by
    simpa using ((hasDerivAt_id t).const_mul s).hasDerivWithinAt.hasFDerivWithinAt
  have h' := (hΓ.hasMFDerivWithinAt.comp t
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h) hmap).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))
  have hL : ∀ L : ℝ →L[ℝ] E, L ((1 : ℝ) • s) = s • L 1 := fun L => by
    rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h').trans (hL _)

omit [IsManifold I ∞ M] in
/-- A one-form is linear on vectors of the model space. -/
theorem apply_smul_one (φ : E [⋀^Fin 1]→L[ℝ] V) (s : ℝ) (w : E) : φ ![s • w] = s • φ ![w] := by
  have h := φ.toContinuousMultilinearMap.map_smul_univ (fun _ => s) ![w]
  have he : (![s • w] : Fin 1 → E) = fun i => s • (![w] : Fin 1 → E) i := by
    funext i
    simp
  rw [he]
  simpa using h

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- A connection with values in a finite-dimensional algebra has a holonomy along every smooth
path, and the holonomies `k s` along its initial segments solve `k' = k A(Γ')`. -/
theorem exists_hasHolonomyAlong (A : Gauge.Connection I M G) {Γ : ℝ → M}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) :
    ∃ k : ℝ → 𝔸, k 0 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k
        (k t * A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, A.HasHolonomyAlong (fun t => Γ (s * t)) (k s) := by
  have hcoef : ∀ {Δ : ℝ → M}, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Δ (Icc 0 1) → ∃ K : ℝ,
      ∀ t ∈ Icc (0 : ℝ) 1, ‖A (Δ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Δ (Icc 0 1) t (1 : ℝ)]‖ ≤ K :=
    fun hΔ => isCompact_Icc.exists_bound_of_continuousOn (continuousOn_apply_velocity A.smooth' hΔ)
  set c : ℝ → 𝔸 := fun t => A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)] with hc
  have hcc : ContinuousOn c (Icc 0 1) := continuousOn_apply_velocity A.smooth' hΓ
  obtain ⟨K, hK⟩ := hcoef hΓ
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨k, ⟨h0, hk⟩, -⟩ := BoundedLinearEquation.existsUnique_solution
    (a := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict c)) (M := ⟨K, hK0⟩)
    (hcc.domRestrict.Icc_extend') (fun t => hK _ (projIcc 0 1 zero_le_one t).2) 1
  have hk' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k (k t * c t) t := fun t ht => by
    have := hk t
    rwa [IccExtend_of_mem _ _ ht] at this
  refine ⟨k, h0, fun t ht => (hk' t ht).hasDerivWithinAt, fun s hs => ?_⟩
  have hmap : MapsTo (fun t : ℝ => s * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  have hΔ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => Γ (s * t)) (Icc 0 1) :=
    hΓ.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn hmap
  -- the velocity of the initial segment
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      A (Γ (s * t)) ![mfderivWithin 𝓘(ℝ, ℝ) I (fun u => Γ (s * u)) (Icc 0 1) t (1 : ℝ)] =
        s • c (s * t) := by
    intro t ht
    exact (congrArg (fun w : E => A (Γ (s * t)) ![w]) (mfderivWithin_comp_const_mul ht hmap
      ((hΓ _ (hmap ht)).mdifferentiableWithinAt (by simp)))).trans
        (apply_smul_one (E := E) (A (Γ (s * t))) s _)
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => k (s * t)) (k (s * t) *
      A (Γ (s * t)) ![mfderivWithin 𝓘(ℝ, ℝ) I (fun u => Γ (s * u)) (Icc 0 1) t (1 : ℝ)])
      (Icc 0 1) t := fun t ht => by
    rw [hv t ht]
    have h := (hk' _ (hmap ht)).scomp t ((hasDerivAt_id t).const_mul s)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp
  obtain ⟨K', hK'⟩ := hcoef hΔ
  refine ⟨hΔ, fun t => k (s * t), by simp [h0], hsol, fun l hl0 hl => ?_, by simp⟩
  exact Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right hK' hl hsol (by simp [h0, hl0])

end FurtherTheory.BoundaryValues
