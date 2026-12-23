/-
The field on a surface given by a tangent field of the three-manifold, near its zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.LinearFamily

/-!
# The zeros of a tangent field of a surface

A surface in a trivialised three-manifold is given a tangent field by a function on the manifold
whose values are tangent to it.  The field has a derivative at its zeros, and a determinant of the
derivative of the function gives its index.

## Main results

* `FurtherProofs.ContactClass.exists_hasFDerivAt_component`: the derivative at a zero.
* `FurtherProofs.ContactClass.eventually_winds_component`: the index of a zero.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix PoleDegree EulerVect HeegaardFloer FloerAnalysis
  FloerAnalysis.SpinClass FloerAnalysis.SpinPairing ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- **The derivative of a field on a surface at a zero**, read in the trivialisation, is that of the
function which gives the field. -/
theorem exists_hasFDerivAt_component (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {W : M → ℝ × ℂ} {q : S} (hW : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) W (ι q)) (h0 : W (ι q) = 0)
    {Y : S → ℂ} (hY : ∀ p, surfaceVel ι L p (Y p) = W (ι p)) :
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => TransverseField.component Y (chartAt ℂ q)
        ((chartAt ℂ q).symm z)) A (chartAt ℂ q q) ∧
      ∀ h : ℂ, surfaceVel ι L q (A h) =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) W (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h) := by
  set φ := chartAt ℂ q with hφ
  have hq := mem_chart_source ℂ q
  have hinv : φ.symm (φ q) = q := φ.left_inv hq
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  obtain ⟨T, hTc, hT⟩ := exists_chartVel_family hι hLc q
  have hvel : ∀ b : ℂ, T (φ q) b = surfaceVel ι L q b := fun b => by
    have := surfaceVel_eq_chartVel (L := L) hι hm hq fun _ => b
    rw [TransverseField.component_chartAt] at this
    rw [hT, this]
  -- the right side in the chart
  have hA : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ q) (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨φ.continuousAt_symm (φ.map_source hq), ?_⟩
    simp only [writtenInExtChartAt, mfld_simps, hinv]
    refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hq)] with z hz using φ.right_inv hz
  set D : ℂ →L[ℝ] ℝ × ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p => W (ι p)) q with hD
  have key : ∀ p, p = q → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p => W (ι p)) p D := by
    rintro _ rfl
    exact (hW.comp _ ((hι _).mdifferentiableAt (by simp))).hasMFDerivAt
  have hN : HasFDerivAt (fun z => W (ι (φ.symm z))) D (φ q) :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((key _ hinv).comp (φ q) hA)
  obtain ⟨A, hA1, hA2⟩ := exists_hasFDerivAt_of_injective_family
    (hTc.continuousAt (φ.open_target.mem_nhds (φ.map_source hq)))
    (fun a b hab => surfaceVel_injective hdι hLi q (by rw [← hvel, ← hvel, hab])) hN
    (by rw [hinv, h0]) (w := fun z => TransverseField.component Y φ (φ.symm z)) (by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hq)] with z hz
      rw [hT, ← hY, surfaceVel_eq_chartVel hι hm (φ.map_target hz) Y, φ.right_inv hz])
  refine ⟨A, hA1, fun h => ?_⟩
  rw [← hvel]
  refine (DFunLike.congr_fun hA2 h).trans ?_
  exact DFunLike.congr_fun (mfderiv_comp q hW ((hι q).mdifferentiableAt (by simp))) h

/-- **The index of a field on a surface at a zero**: the sign of the determinant of the derivative
against that of the surface. -/
theorem eventually_winds_component (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {W : M → ℝ × ℂ} {q : S} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ W) (h0 : W (ι q) = 0)
    {Y : S → ℂ} (hY : ∀ p, surfaceVel ι L p (Y p) = W (ι p)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {D : ℂ → ℝ × ℂ} (hD : ∀ h : ℂ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) W (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h) = D h) {N : ℝ × ℂ}
    (hdet : 0 < (σ : ℝ) * (triple N (D 1) (D Complex.I) *
      triple N (surfaceVel ι L q 1) (surfaceVel ι L q Complex.I))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) σ := by
  obtain ⟨A, hA, hAW⟩ := exists_hasFDerivAt_component hι hdι hLc hLi
    ((hW _).mdifferentiableAt (by simp)) h0 hY
  let B : ℂ →ₗ[ℝ] ℝ × ℂ :=
    { toFun := surfaceVel ι L q
      map_add' := surfaceVel_add q
      map_smul' := surfaceVel_smul q }
  have hB := triple_change N B (A 1) (A Complex.I)
  rw [← hD, ← hD, ← hAW, ← hAW, show triple N (surfaceVel ι L q (A 1))
    (surfaceVel ι L q (A Complex.I)) = _ from hB, mul_assoc, ← mul_assoc] at hdet
  have hpos : 0 < (σ : ℝ) * (conj (A 1) * A Complex.I).im :=
    pos_of_mul_pos_left hdet (mul_self_nonneg _)
  have hYq : Y q = 0 := surfaceVel_injective hdι hLi q (by
    rw [hY, h0]
    simpa using (surfaceVel_smul (ι := ι) (L := L) q 0 0).symm)
  have hc : ContinuousOn (fun z => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm z)) (chartAt ℂ q).target :=
    (continuousOn_component_of_surfaceVel hι hdι hLc hLi continuousOn_id
      (hW.continuous.comp hι.continuous).continuousOn (fun p _ => hY p)
      (IsManifold.chart_mem_maximalAtlas q) fun p hp => hp).comp
      (chartAt ℂ q).continuousOn_symm fun z hz => (chartAt ℂ q).map_target hz
  filter_upwards [eventually_winds_fderiv ((chartAt ℂ q).open_target.mem_nhds
    (mem_chart_target ℂ q)) hc hA hσ hpos] with r hr
  have h1 := hr.2
  rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q), TransverseField.component_chartAt, hYq] at h1
  simpa using h1

end FurtherProofs.ContactClass
