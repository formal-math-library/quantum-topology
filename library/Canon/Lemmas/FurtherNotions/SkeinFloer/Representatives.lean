/-
Representations whose classes lie in a chart of the twisted character variety.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Unique

/-!
# Representatives of the classes in a chart

The coordinates of a chart of the twisted character variety are the parameters of a holomorphic
family of representations.  In this chart the form is the cup product on the family.

## Main results

* `FurtherNotions.exists_representatives`: the holomorphic family.
* `FurtherNotions.apply_eq_twistedSurfaceForm`: the form in the chart.
-/

open Filter Function Manifold Topology
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions

open FurtherTheory.LagrangianFloer

universe u

/-- The inverse of the chart at a point has the identity as its derivative there. -/
theorem hasMFDerivAt_chartAt_symm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm (chartAt E x x)
      (ContinuousLinearMap.id ℂ E : E →L[ℂ] E) := by
  have hx : chartAt E x x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  refine ⟨(chartAt E x).symm.continuousAt hx, HasFDerivAt.hasFDerivWithinAt ?_⟩
  refine (hasFDerivAt_id (𝕜 := ℂ) _).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_target.mem_nhds hx] with u hu
  simp only [writtenInExtChartAt, (chartAt E x).left_inv (mem_chart_source E x), mfld_simps]
  exact (chartAt E x).right_inv hu

variable {π : Type u} [Group π] {n : ℕ} {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
  {c : TwistedRep e → M}

/-- **The coordinates at a point are the parameters of a holomorphic family** of representations. -/
theorem exists_representatives [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
    (hc : IsTwistedCharacterVariety σ c) (x : M) :
    ∃ r : Coord (n * 3) × Coord (n * 3) → TwistedRep e,
      ContDiffAt ℂ ω (fun u => (r u).matrices) (chartAt (Coord (n * 3) × Coord (n * 3)) x x) ∧
      ∀ᶠ u in 𝓝 (chartAt (Coord (n * 3) × Coord (n * 3)) x x),
        c (r u) = (chartAt (Coord (n * 3) × Coord (n * 3)) x).symm u := by
  obtain ⟨ρ, rfl⟩ := hc.1 x
  obtain ⟨ψ, hψ, h0, hψt, hψs⟩ := exists_symplecticFamily ρ.matrices_mem
  choose q hq using fun u => TwistedRep.exists_matrices_eq e (hψt u)
  have hqf : (fun u => (q u).matrices) = ψ := funext hq
  have hl := isLocalDiffeomorphAt_classes hc (r := q) (hqf ▸ hψ) (hqf ▸ hψs)
  have hx : c ρ = c (q 0) := (hc.2.1 _ _).2 ⟨1, TwistedRep.conjugation_matrices_eq_iff.1 (by
    rw [conjugation_one, hq, h0])⟩
  rw [hx]
  set φ := chartAt (Coord (n * 3) × Coord (n * 3)) (c (q 0))
  have hφ : φ.symm (φ (c (q 0))) = c (q 0) := φ.left_inv (mem_chart_source _ _)
  have h1 : ContMDiffAt 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω
      φ.symm (φ (c (q 0))) := contMDiffOn_chart_symm.contMDiffAt
    (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ _)))
  refine ⟨fun u => q (hl.localInverse (φ.symm u)), ?_, ?_⟩
  · have h2 : ContMDiffAt 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3 + n * 3)) ω
        (fun u => hl.localInverse (φ.symm u)) (φ (c (q 0))) :=
      hl.localInverse_contMDiffAt.comp_of_eq h1 hφ
    simp only [hq]
    refine ContDiffAt.comp _ ?_ h2.contDiffAt
    rw [hφ, hl.localInverse_left_inv hl.localInverse_mem_target]
    exact hψ.contDiffAt
  · have h2 : Tendsto φ.symm (𝓝 (φ (c (q 0)))) (𝓝 (c (q 0))) := by
      simpa only [hφ] using h1.continuousAt.tendsto
    exact h2.eventually hl.localInverse_eventuallyEq_right

/-- **The form in the chart at a point** is the cup product on such a family. -/
theorem apply_eq_twistedSurfaceForm (hc : IsTwistedCharacterVariety σ c) {x : M}
    {r : Coord (n * 3) × Coord (n * 3) → TwistedRep e}
    (hr : ContDiffAt ℂ ω (fun u => (r u).matrices) (chartAt (Coord (n * 3) × Coord (n * 3)) x x))
    (h : ∀ᶠ u in 𝓝 (chartAt (Coord (n * 3) × Coord (n * 3)) x x),
      c (r u) = (chartAt (Coord (n * 3) × Coord (n * 3)) x).symm u)
    (v w : Coord (n * 3) × Coord (n * 3)) :
    σ x ![v, w] = twistedSurfaceForm (fun u => (r u).matrices)
      (chartAt (Coord (n * 3) × Coord (n * 3)) x x) v w := by
  set φ := chartAt (Coord (n * 3) × Coord (n * 3)) x with hφ
  let L : Coord (n * 3 + n * 3) ≃L[ℂ] Coord (n * 3) × Coord (n * 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hL : L (L.symm (φ x)) = φ x := L.apply_symm_apply _
  have h1 : (fun t => c ((r ∘ L) t)) =ᶠ[𝓝 (L.symm (φ x))] φ.symm ∘ L := by
    have h2 : Tendsto L (𝓝 (L.symm (φ x))) (𝓝 (φ x)) := by
      simpa only [hL] using L.continuous.tendsto (L.symm (φ x))
    exact h2.eventually h
  have h2 : HasMFDerivAt 𝓘(ℂ, Coord (n * 3 + n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
      (fun t => c ((r ∘ L) t)) (L.symm (φ x))
      (L : Coord (n * 3 + n * 3) →L[ℂ] Coord (n * 3) × Coord (n * 3)) := by
    have h3 := hasMFDerivAt_chartAt_symm (E := Coord (n * 3) × Coord (n * 3)) x
    rw [← hφ, ← hL] at h3
    exact (h3.comp _ L.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h1
  have h3 := (hc.2.2 _ (r ∘ L) (L.symm (φ x))
    (ContDiffAt.comp _ (by rwa [hL]) L.contDiff.contDiffAt)).2 (L.symm v) (L.symm w)
  rw [h2.mfderiv] at h3
  have h4 : ∀ p : M, p = x → ∀ a b : Coord (n * 3) × Coord (n * 3), a = v → b = w →
      σ x ![v, w] = σ p ![a, b] := by
    rintro _ rfl _ _ rfl rfl
    rfl
  refine (h4 _ (h1.self_of_nhds.trans ((congrArg φ.symm hL).trans (φ.left_inv
    (mem_chart_source _ x)))) _ _ (L.apply_symm_apply v) (L.apply_symm_apply w)).trans (h3.trans ?_)
  have h5 : fderiv ℂ (fun t => (r (L t)).matrices) (L.symm (φ x)) =
      (fderiv ℂ (fun u => (r u).matrices) (φ x)).comp (L : Coord (n * 3 + n * 3) →L[ℂ] _) := by
    have h6 := (hr.differentiableAt (by simp)).hasFDerivAt
    nth_rw 2 [← hL] at h6
    exact (h6.comp (L.symm (φ x)) L.hasFDerivAt).fderiv
  simp [twistedSurfaceForm, h5]

end FurtherNotions

end
