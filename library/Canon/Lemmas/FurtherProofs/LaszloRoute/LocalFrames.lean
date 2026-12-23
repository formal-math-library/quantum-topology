/-
Smooth frames of the Verlinde bundle from frames near every parameter.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFamily

/-!
# Local frames of the Verlinde bundle

Families of holomorphic sections over a neighbourhood of a parameter, cut off near its boundary, are
families over the whole parameter space.  So the Verlinde bundle has smooth frames as soon as it has
them over a neighbourhood of every parameter.

## Main results

* `LaszloRoute.hasSmoothFrames_of_local`
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {T : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T]

/-- The family `s` of functions on the irreducible part of the circle bundle is smooth in the
parameter and the point at the parameter `t`, and its derivatives in the parameter extend to the
whole circle bundle. -/
def IsSmoothAt (s : T → IrrTotal Q → ℂ) (t : T) : Prop :=
  (∀ p, ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
    (fun q : T × IrrTotal Q => s q.1 q.2) (t, p)) ∧
      ∀ v, HasContinuousExtension (fun p : IrrTotal Q => p.1) fun p => fderiv ℝ (fun τ => s τ p) t v

/-- The values at one point of a smooth family are smooth. -/
theorem IsSmoothAt.contDiffAt {s : T → IrrTotal Q → ℂ} {t : T} (hs : IsSmoothAt s t)
    (p : IrrTotal Q) : ContDiffAt ℝ ∞ (fun τ => s τ p) t := by
  have h1 : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, ℂ) ∞ (fun τ => s τ p) t :=
    ContMDiffAt.comp (g := fun q : T × IrrTotal Q => s q.1 q.2) t (hs.1 p)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  exact h1.contDiffAt

/-- The values at one point of a smooth family are differentiable. -/
theorem IsSmoothAt.differentiableAt {s : T → IrrTotal Q → ℂ} {t : T} (hs : IsSmoothAt s t)
    (p : IrrTotal Q) : DifferentiableAt ℝ (fun τ => s τ p) t :=
  (hs.contDiffAt p).differentiableAt (by simp)

/-- The product of a smooth family with a smooth function of the parameter. -/
theorem IsSmoothAt.smul {s : T → IrrTotal Q → ℂ} {t : T} (hs : IsSmoothAt s t)
    (hsc : HasContinuousExtension (fun p : IrrTotal Q => p.1) (s t)) {χ : T → ℂ}
    (hχ : ContDiffAt ℝ ∞ χ t) : IsSmoothAt (fun τ => χ τ • s τ) t := by
  refine ⟨fun p => ?_, fun v => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp (t, p)
      ((hχ.contMDiffAt.comp (t, p) contMDiffAt_fst).prodMk_space (hs.1 p))
  · have e : (fun p : IrrTotal Q => fderiv ℝ (fun τ => (χ τ • s τ) p) t v) =
        (fun _ => χ t) * (fun p => fderiv ℝ (fun τ => s τ p) t v) +
          s t * fun _ => fderiv ℝ χ t v := funext fun p => by
      change fderiv ℝ (fun τ => χ τ * s τ p) t v = _
      rw [fderiv_fun_mul (hχ.differentiableAt (by simp)) (hs.differentiableAt p)]
      rfl
    rw [e]
    exact hasContinuousExtension_add (hasContinuousExtension_mul
      ⟨fun _ => χ t, continuous_const, fun p => rfl⟩ (hs.2 v))
      (hasContinuousExtension_mul hsc ⟨fun _ => fderiv ℝ χ t v, continuous_const, fun p => rfl⟩)

/-- **Families of holomorphic sections near a parameter extend** to all parameters. -/
theorem exists_family_of_local {k : ℕ+}
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ) {z₀ : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z₀) {ι : Type*} {s : ι → ℝ × ℝ → IrrTotal Q → ℂ}
    (hs : ∀ z ∈ U, ∀ i, s i z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ∧
      IsSmoothAt (s i) z) :
    ∃ e : ι → ℝ × ℝ → IrrTotal Q → ℂ,
      (∀ i z, e i z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ∧ IsSmoothAt (e i) z) ∧
        ∀ᶠ z in 𝓝 z₀, ∀ i, e i z = s i z := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let χ : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ContDiff ℝ ∞ fun z => (χ z : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχU : tsupport χ ⊆ U := by rwa [χ.tsupport_eq]
  refine ⟨fun i z => (χ z : ℂ) • s i z, fun i z => ?_, ?_⟩
  · by_cases hz : z ∈ tsupport χ
    · obtain ⟨h1, h2⟩ := hs z (hχU hz) i
      exact ⟨Submodule.smul_mem _ _ h1, h2.smul h1.2.2 hχ.contDiffAt⟩
    · have h1 : ∀ᶠ z' in 𝓝 z, χ z' = 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      refine ⟨?_, fun p => (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_,
        fun v => ⟨0, continuous_const, fun p => ?_⟩⟩
      · change (χ z : ℂ) • s i z ∈ _
        rw [h1.self_of_nhds, Complex.ofReal_zero, zero_smul]
        exact zero_mem _
      · filter_upwards [prod_mem_nhds h1 univ_mem] with q hq
        have h2 : χ q.1 = 0 := hq.1
        rw [h2, Complex.ofReal_zero, zero_smul, Pi.zero_apply]
      · have h2 : (fun z' => ((χ z' : ℂ) • s i z') p) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [h1] with z' hz'
          rw [hz', Complex.ofReal_zero, zero_smul, Pi.zero_apply]
        change (0 : ℂ) = fderiv ℝ (fun z' => ((χ z' : ℂ) • s i z') p) z v
        rw [h2.fderiv_eq]
        simp
  · filter_upwards [Metric.closedBall_mem_nhds z₀ (half_pos hr)] with z hz i
    rw [χ.one_of_mem_closedBall hz, Complex.ofReal_one, one_smul]

/-- **Smooth frames of the Verlinde bundle from local ones.** -/
theorem hasSmoothFrames_of_local {k : ℕ+}
    (H : ∀ (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hΓ : IsSmoothMarkingFamily Γ)
      (z₀ : ℝ × ℝ), ∃ U ∈ 𝓝 z₀, ∃ (N : ℕ) (s : Fin N → ℝ × ℝ → IrrTotal Q → ℂ), ∀ z ∈ U,
        (∀ i, s i z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ∧ IsSmoothAt (s i) z) ∧
          LinearIndependent ℂ (fun i => s i z) ∧
            Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ≤
              Submodule.span ℂ (Set.range fun i => s i z)) : HasSmoothFrames Q k := by
  intro Γ hΓ z₀
  obtain ⟨U, hU, N, s, hs⟩ := H Γ hΓ z₀
  obtain ⟨e, he, hes⟩ := exists_family_of_local hΓ hU fun z hz => (hs z hz).1
  refine ⟨N, e, fun i q => (he i q.1).2.1 q.2, fun i z => (he i z).1, fun i z => (he i z).2.2, ?_⟩
  filter_upwards [hes, hU] with z hz hzU
  simpa only [hz] using (hs z hzU).2

end LaszloRoute

end
