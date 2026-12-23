/-
Multivalued maps from the strip to a surface and sums over their branches.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ChartTerm

/-!
# Sums over branches

A multivalued map on a part of the closed strip has near each point finitely many branches, which
are those near the neighbouring points up to the order.  The sum over the branches of a chart term
is a function on the strip, as regular as the branches.

## Main definitions

* `BorderedFloer.Isotopy.IsBranching`: a multivalued map, smooth over a chart.
* `BorderedFloer.Isotopy.branchSum`: the sum of a chart term.

## Main results

* `BorderedFloer.Isotopy.IsBranching.continuousOn_branchSum`: continuity.
* `BorderedFloer.Isotopy.IsBranching.curl_branchSum`: the curl of a pullback.
* `BorderedFloer.Isotopy.IsBranching.hasDerivAt_branchSum`: the derivative on the left edge.
-/

open scoped Topology Manifold ContDiff
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {φ : OpenPartialHomeomorph S ℂ}
  {d : ℕ} {O : Set ℂ} {f : ℂ → Fin d → ℂ → S} {Θ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ} {K : Set ℂ} {z : ℂ}

/-- Branches `f z` near the points `z` of a part of the closed strip, which are smooth where the
value lies in the chart `φ`. -/
structure IsBranching (φ : OpenPartialHomeomorph S ℂ) (O : Set ℂ) (f : ℂ → Fin d → ℂ → S) :
    Prop where
  /-- They are given over a part of the strip. -/
  subset : O ⊆ planeStrip
  /-- It is relatively open. -/
  mem_nhdsWithin : ∀ z ∈ O, O ∈ 𝓝[planeStrip] z
  /-- The branches near a point are those near the neighbouring points. -/
  exists_perm : ∀ z ∈ O, ∀ᶠ w in 𝓝[planeStrip] z, ∃ π : Equiv.Perm (Fin d),
    ∀ j, f w j =ᶠ[𝓝[planeStrip] w] f z (π j)
  /-- They are continuous. -/
  continuousWithinAt : ∀ z ∈ O, ∀ j, ContinuousWithinAt (f z j) planeStrip z
  /-- They are smooth over the chart. -/
  contMDiffWithinAt : ∀ z ∈ O, ∀ j, f z j z ∈ φ.source →
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f z j) planeStrip z

/-- The sum of a chart term over the branches at a point. -/
def branchSum (φ : OpenPartialHomeomorph S ℂ) (Θ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ)
    (f : ℂ → Fin d → ℂ → S) (z : ℂ) : ℝ := ∑ j, chartTerm φ Θ (f z j) z

namespace IsBranching

variable (h : IsBranching φ O f)
include h

/-- Near a point the sum may be taken over the branches there. -/
theorem branchSum_eventuallyEq (hz : z ∈ O) :
    branchSum φ Θ f =ᶠ[𝓝[planeStrip] z] fun w => ∑ j, chartTerm φ Θ (f z j) w := by
  filter_upwards [h.exists_perm z hz, self_mem_nhdsWithin] with w ⟨π, hπ⟩ hw
  rw [branchSum, ← Equiv.sum_comp π fun j => chartTerm φ Θ (f z j) w]
  exact Finset.sum_congr rfl fun j _ => chartTerm_congr hw (hπ j)

variable [T2Space S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hK : IsCompact K)
  (hKt : K ⊆ φ.target)
include hφ hK hKt

/-- **The sum over the branches is continuous.** -/
theorem continuousOn_branchSum (hΘ : Continuous Θ) (h0 : ∀ z, ∀ y ∉ K, ∀ L, Θ (z, y, L) = 0) :
    ContinuousOn (branchSum φ Θ f) O := fun z hz => by
  have hz' := h.subset hz
  have h1 : ContinuousWithinAt (fun w => ∑ j, chartTerm φ Θ (f z j) w) planeStrip z :=
    tendsto_finsetSum _ fun j _ => continuousWithinAt_chartTerm hφ hΘ hK hKt h0 hz'
      (h.continuousWithinAt z hz j) (h.contMDiffWithinAt z hz j)
  exact (h1.congr_of_eventuallyEq (h.branchSum_eventuallyEq hz) rfl).mono h.subset

/-- **The curl of the pullback** of a form `A dx` of the chart, summed over the branches. -/
theorem curl_branchSum {A : ℂ × ℂ → ℝ} (hA : ContDiff ℝ 1 A) (h0 : ∀ z, ∀ y ∉ K, A (z, y) = 0)
    (hz : z ∈ O) (hzi : z.re ∈ Ioo (0 : ℝ) 1) :
    let P := branchSum φ (fun q => A (q.1, q.2.1) * (q.2.2 1).re) f
    let Q := branchSum φ (fun q => A (q.1, q.2.1) * (q.2.2 Complex.I).re) f
    DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z ∧
      fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I =
        branchSum φ (fun q => fderiv ℝ A (q.1, q.2.1) (1, q.2.2 1) * (q.2.2 Complex.I).re -
          fderiv ℝ A (q.1, q.2.1) (Complex.I, q.2.2 Complex.I) * (q.2.2 1).re) f z := by
  have hN := planeStrip_mem_nhds hzi
  have hc := fun j => curl_chartTerm hφ hA hK hKt h0 hzi
    ((h.continuousWithinAt z hz j).continuousAt hN)
    fun hs => (h.contMDiffWithinAt z hz j hs).contMDiffAt hN
  have hev : ∀ {Θ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ},
      branchSum φ Θ f =ᶠ[𝓝 z] fun w => ∑ j, chartTerm φ Θ (f z j) w := fun {Θ} => by
    have := h.branchSum_eventuallyEq (Θ := Θ) hz
    rwa [nhdsWithin_eq_nhds.2 hN] at this
  intro P Q
  have hP := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hc j).1.hasFDerivAt
  have hQ := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hc j).2.1.hasFDerivAt
  refine ⟨(hP.congr_of_eventuallyEq hev).differentiableAt,
    (hQ.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  rw [(hP.congr_of_eventuallyEq hev).fderiv, (hQ.congr_of_eventuallyEq hev).fderiv]
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (hc j).2.2

/-- **The derivative on the left edge** of a function of the chart, summed over the branches. -/
theorem hasDerivAt_branchSum {Φ : ℂ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (h0 : ∀ y ∉ K, Φ y = 0) {t : ℝ}
    (ht : (t * Complex.I : ℂ) ∈ O) :
    HasDerivAt (fun s : ℝ => branchSum φ (fun q => Φ q.2.1) f (s * Complex.I))
      (branchSum φ (fun q => fderiv ℝ Φ q.2.1 (q.2.2 Complex.I)) f (t * Complex.I)) t := by
  set z : ℂ := t * Complex.I
  have hι : ContinuousAt (fun s : ℝ => (s * Complex.I : ℂ)) t := by fun_prop
  have hmaps : ∀ s : ℝ, (s * Complex.I : ℂ) ∈ planeStrip := fun s => by simp [planeStrip]
  have hι' : Tendsto (fun s : ℝ => (s * Complex.I : ℂ)) (𝓝 t) (𝓝[planeStrip] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hι, .of_forall hmaps⟩
  have hev := hι'.eventually (h.branchSum_eventuallyEq (Θ := fun q => Φ q.2.1) ht)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_).congr_of_eventuallyEq hev
  by_cases hs : f z j z ∈ φ.source
  · have h1 := (contDiffWithinAt_chart hφ (h.contMDiffWithinAt z ht j hs) hs).differentiableWithinAt
      (by simp)
    have h2 : HasDerivAt (fun s : ℝ => (φ ∘ f z j) (s * Complex.I))
        (fderivWithin ℝ (φ ∘ f z j) planeStrip z Complex.I) t := by
      have h3 : HasDerivAt (fun s : ℝ => (s * Complex.I : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact hasDerivWithinAt_univ.1 (h1.hasFDerivWithinAt.comp_hasDerivWithinAt (s := univ) t
        h3.hasDerivWithinAt fun s _ => hmaps s)
    have h3 := (hΦ.differentiable one_ne_zero ((φ ∘ f z j) z)).hasFDerivAt.comp_hasDerivAt t h2
    rw [chartTerm, if_pos hs]
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hι'.eventually ((h.continuousWithinAt z ht j).eventually
      (φ.open_source.mem_nhds hs))] with s hs'
    exact if_pos hs'
  · rw [chartTerm, if_neg hs]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    exact hι'.eventually (chartTerm_eventually_eq_zero hK hKt (fun z y hy L => h0 y hy)
      (h.continuousWithinAt z ht j) hs)

end IsBranching

end BorderedFloer.Isotopy
