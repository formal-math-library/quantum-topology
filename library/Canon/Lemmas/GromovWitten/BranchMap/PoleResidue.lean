/-
The residue at a pole in a coordinate in which the auxiliary function is affine.
-/
import Canon.Lemmas.GromovWitten.BranchMap.ResidueSum
import Canon.Lemmas.GromovWitten.BranchMap.MarkPowerSum

/-!
# Residues at the poles in a local coordinate

The contribution of a pole of `f` to the power sums of critical values is the residue of
`f ^ m d log (df / df₀)`.  In a coordinate in which the auxiliary function `f₀` is affine, and in
all its multiples, the function `f₀` drops out.

## Main definitions

* `GromovWitten.poleResidue`.

## Main results

* `GromovWitten.neg_poleResidue_eq_markPowerSum`.
-/

open Set Filter Topology
open StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The residue of `f ^ m d log (df / df₀)` at a point. -/
def poleResidue (m : ℕ) (f f₀ : X → ℂ) (p : X) : ℂ :=
  residue (fun z => f ((chartAt ℂ p).symm z) ^ m * logRatio f f₀ (chartMem p) z) (chartAt ℂ p p)

/-- The contribution of a mark does not see the scale of the coordinate. -/
theorem markPowerSum_comp_mul {F : ℂ → ℂ} (hF : MeromorphicAt F 0) {u : ℂ} (hu : u ≠ 0) (m : ℕ) :
    markPowerSum m (fun s => F (u * s)) = markPowerSum m F := by
  have hd : HasDerivAt (fun s : ℂ => u * s) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have h := residue_comp_mul_deriv (ψ := fun s => u * s) (b := 0) (a := 0) (by fun_prop) (by simp)
    (by rwa [hd.deriv]) ((hF.pow m).mul (hF.deriv.deriv.div hF.deriv))
  rw [markPowerSum, markPowerSum, neg_inj]
  refine Eq.trans (congrArg (residue · 0) (funext fun s => ?_)) h
  have h1 : deriv (fun s => F (u * s)) = fun s => u * deriv F (u * s) := by
    funext t
    rw [deriv_comp_mul_left, smul_eq_mul]
  have h2 : deriv (fun s : ℂ => u * s) s = u := by simp
  rw [logDeriv_apply, h1, deriv_const_mul_field, deriv_comp_mul_left, h2]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, smul_eq_mul]
  by_cases h0 : deriv F (u * s) = 0
  · simp [h0]
  · field_simp

variable [RiemannSurface X]

/-- A local parameter, read in the chart at its centre, is analytic with nonzero derivative. -/
theorem analyticAt_chart_comp {d : ℂ → X} (hd : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω d 0) :
    AnalyticAt ℂ (chartAt ℂ (d 0) ∘ d) 0 ∧ deriv (chartAt ℂ (d 0) ∘ d) 0 ≠ 0 := by
  set φ := chartAt ℂ (d 0)
  have ha : AnalyticAt ℂ (φ ∘ d) 0 := by
    have h := (contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas (d 0))
      (mem_chart_source ℂ (d 0))).comp (0 : ℂ) hd.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h).analyticAt
  refine ⟨ha, fun h0 => ?_⟩
  have he : ∀ z ∈ φ.target, φ ((chartAt ℂ (d 0)).symm z) = z := fun z hz => φ.right_inv hz
  have h1 : RiemannSurface.order (fun y => φ y - φ (d 0)) (d 0) = ((1 : ℤ) : WithTop ℤ) := by
    refine (meromorphicOrderAt_eq_int_iff ?_).2 ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
    · refine (AnalyticAt.congr (f := fun z => z - φ (d 0)) (by fun_prop) ?_).meromorphicAt
      filter_upwards [φ.open_target.mem_nhds (mem_chart_target ℂ (d 0))] with z hz
      simp [he z hz]
    · filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds (mem_chart_target ℂ (d 0)))]
        with z hz
      simp [he z hz, φ]
  rw [← order_comp_isLocalDiffeomorphAt hd, order_eq_of_plane] at h1
  have h2 : analyticOrderAt (fun ζ => (φ ∘ d) ζ - (φ ∘ d) 0) 0 = 1 := by
    have h3 := (ha.sub (analyticAt_const (v := (φ ∘ d) 0))).meromorphicOrderAt_eq
    rw [show meromorphicOrderAt (φ ∘ d - fun _ => (φ ∘ d) 0) 0 = ((1 : ℤ) : WithTop ℤ)
      from h1] at h3
    change analyticOrderAt (φ ∘ d - fun _ => (φ ∘ d) 0) 0 = 1
    generalize analyticOrderAt (φ ∘ d - fun _ => (φ ∘ d) 0) 0 = k at h3 ⊢
    cases k with
    | top => simp at h3
    | coe k => simpa using h3.symm
  rw [← ha.analyticOrderAt_deriv_add_one] at h2
  have h3 : analyticOrderAt (deriv (φ ∘ d)) 0 ≠ 0 := fun h =>
    ha.deriv.analyticOrderAt_eq_zero.1 h h0
  generalize analyticOrderAt (deriv (φ ∘ d)) 0 = k at h2 h3
  cases k with
  | top => simp at h2
  | coe k => exact h3 (by simpa using h2)

/-- **The contribution of a pole in a local coordinate** `ζ` in which `f₀` is affine, and in the
coordinate `ζ / u`. -/
theorem neg_poleResidue_eq_markPowerSum {f f₀ : X → ℂ} {d : ℂ → X}
    (hd : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω d 0) (hf : RiemannSurface.order f (d 0) < 0)
    (hhol₀ : ∀ᶠ x in 𝓝 (d 0), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x) {c r : ℂ} (hr : r ≠ 0)
    (hf₀ : ∀ᶠ ζ in 𝓝 0, f₀ (d ζ) = c + r * ζ) {u : ℂ} (hu : u ≠ 0) (m : ℕ) :
    -poleResidue m f f₀ (d 0) = markPowerSum m fun s => f (d (u * s)) := by
  obtain ⟨hψ, hψ0⟩ := analyticAt_chart_comp hd
  set φ := chartAt ℂ (d 0)
  set H := f ∘ φ.symm with hHdef
  set H₀ := f₀ ∘ φ.symm with hH₀def
  have hH : MeromorphicAt H ((φ ∘ d) 0) := meromorphicAt_of_meromorphicOrderAt_ne_zero hf.ne
  have hH₀ : AnalyticAt ℂ H₀ ((φ ∘ d) 0) := analyticAt_chart (mem_chart_source ℂ (d 0)) hhol₀
  -- near the centre
  have hsrc : ∀ᶠ w in 𝓝 (0 : ℂ), φ.symm (φ (d w)) = d w := by
    filter_upwards [hd.contMDiffAt.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ (d 0)))] with w hw using φ.left_inv hw
  have hcomp : ∀ h : X → ℂ, ∀ᶠ w in 𝓝 (0 : ℂ), (fun w => h (d w)) =ᶠ[𝓝 w]
      (h ∘ φ.symm) ∘ (φ ∘ d) := fun h => by
    filter_upwards [hsrc.eventually_nhds] with w hw
    filter_upwards [hw] with v hv
    simp [hv]
  have hF : MeromorphicAt (fun w => f (d w)) 0 :=
    (hH.comp_analyticAt hψ).congr ((hcomp f).self_of_nhds.symm.filter_mono nhdsWithin_le_nhds)
  have hψne : Tendsto (φ ∘ d) (𝓝[≠] 0) (𝓝[≠] ((φ ∘ d) 0)) :=
    hψ.differentiableAt.hasDerivAt.tendsto_nhdsNE hψ0
  have hdH : ∀ᶠ z in 𝓝[≠] ((φ ∘ d) 0), AnalyticAt ℂ H z ∧ deriv H z ≠ 0 := by
    refine hH.eventually_analyticAt.and
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hH.deriv).1 ?_)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hf.ne_top
    have hk0 : k ≠ 0 := fun h => by
      rw [← hk, h] at hf
      exact absurd hf (by simp)
    exact ne_of_eq_of_ne (meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.2 hk0) hk.symm)
      WithTop.coe_ne_top
  rw [markPowerSum_comp_mul hF hu, poleResidue, markPowerSum, neg_inj]
  have hΘ : MeromorphicAt (fun z => H z ^ m * (logDeriv (deriv H) z - logDeriv (deriv H₀) z))
      ((φ ∘ d) 0) :=
    (hH.pow m).mul ((hH.deriv.deriv.div hH.deriv).sub
      (hH₀.deriv.deriv.meromorphicAt.div hH₀.deriv.meromorphicAt))
  refine (residue_comp_mul_deriv hψ rfl hψ0 hΘ).symm.trans (residue_congr ?_)
  filter_upwards [hψne.eventually hdH, nhdsWithin_le_nhds hψ.eventually_analyticAt,
    nhdsWithin_le_nhds (hψ.deriv.continuousAt.eventually_ne hψ0), nhdsWithin_le_nhds (hcomp f),
    nhdsWithin_le_nhds (hcomp f₀), nhdsWithin_le_nhds hf₀.eventually_nhds,
    nhdsWithin_le_nhds (hψ.continuousAt.eventually hH₀.eventually_analyticAt)]
    with w hw hψw hψw0 hfw hf₀w haff hH₀w
  have haff' : H₀ ∘ (φ ∘ d) =ᶠ[𝓝 w] fun w => c + r * w := hf₀w.symm.trans haff
  have hderiv : deriv (H₀ ∘ (φ ∘ d)) =ᶠ[𝓝 w] fun _ => r := by
    refine haff'.deriv.trans (Eventually.of_forall fun v => ?_)
    simp
  have hH₀0 : deriv H₀ ((φ ∘ d) w) ≠ 0 := fun h0 => hr <| by
    have h := hderiv.self_of_nhds
    rwa [deriv_comp _ hH₀w.differentiableAt hψw.differentiableAt, h0, zero_mul, eq_comm] at h
  have h1 := logDeriv_deriv_comp hw.1 hw.2 hψw hψw0
  have h2 := logDeriv_deriv_comp hH₀w hH₀0 hψw hψw0
  rw [(logDeriv_congr_nhds hderiv).eq_of_nhds, logDeriv_const] at h2
  have h3 : f (d w) = H ((φ ∘ d) w) := hfw.self_of_nhds
  rw [(logDeriv_congr_nhds hfw.deriv).eq_of_nhds, h1, h3]
  simp only [Pi.zero_apply] at h2
  linear_combination H ((φ ∘ d) w) ^ m * h2

end GromovWitten
