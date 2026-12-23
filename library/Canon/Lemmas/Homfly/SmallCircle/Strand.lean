/-
A strand of a framed tangle bent in a coordinate cube.
-/
import Canon.Lemmas.Homfly.SmallCircle.Bend

/-!
# A bent strand

A framed curve that runs along the axis of a coordinate cube wherever it meets the cube is bent
there along a strip.

## Main results

* `Homfly.SmallCircle.IsStrand.contDiff_bentCurve`, `contDiff_bentField`: families of strips give
  smooth families of framed curves.
* `Homfly.SmallCircle.IsStrand.on`: the bent curve follows the core of the strip.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein FurtherTheory.CrossingCurl
open scoped ContDiff Topology Manifold

open Classical in
/-- The curve `γ`, bent in the cube at the parameters in `I`. -/
def bentCurve (ψ : E3 → E3) (S : ℝ × ℝ → E3) (I : Set ℝ) (γ : ℝ → E3) (τ : ℝ) : E3 :=
  if τ ∈ I then bend ψ S (γ τ) else γ τ

open Classical in
/-- The field `f` along `γ`, carried along at the parameters in `I`. -/
def bentField (ψ : E3 → E3) (S : ℝ × ℝ → E3) (I : Set ℝ) (γ f : ℝ → E3) (τ : ℝ) : E3 :=
  if τ ∈ I then fderiv ℝ (bend ψ S) (γ τ) (f τ) else f τ

/-- The framed curve `γ`, `f` runs along the axis of the cube `ψ`, with vertical field, at the
parameters in `I` where it meets the cube, which are interior points of `I`. -/
structure IsStrand (ψ : E3 → E3) (I : Set ℝ) (γ f : ℝ → E3) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  contDiff_field : ContDiff ℝ ∞ f
  isClosed : IsClosed I
  nhds : ∀ τ ∈ I, γ τ ∈ ψ '' standardBall → I ∈ 𝓝 τ
  axis : ∀ τ ∈ I, γ τ ∈ ψ '' standardBall → ∃ t : ℝ, |t| ≤ 3 ∧ ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
    γ τ = ψ !₂[t, 0, 0] ∧ deriv γ τ = fderiv ℝ ψ !₂[t, 0, 0] (a • !₂[1, 0, 0]) ∧
    f τ = fderiv ℝ ψ !₂[t, 0, 0] (e • vertical + b • !₂[1, 0, 0])

variable {ψ : E3 → E3} {I : Set ℝ} {γ f : ℝ → E3}

/-- Away from the cube nothing is bent, in the cube everything near the parameter is. -/
theorem IsStrand.cases_nhds (h : IsStrand ψ I γ f) (hc : Continuous ψ) (τ : ℝ) :
    (∀ᶠ σ in 𝓝 τ, ∀ S, bentCurve ψ S I γ σ = γ σ ∧ bentField ψ S I γ f σ = f σ) ∨
      I ∈ 𝓝 τ ∧ τ ∈ I ∧ γ τ ∈ ψ '' standardBall := by
  by_cases hτ : τ ∈ I
  · by_cases hm : γ τ ∈ ψ '' standardBall
    · exact Or.inr ⟨h.nhds τ hτ hm, hτ, hm⟩
    · left
      have ho := (isClosed_image_standardBall hc).isOpen_compl.mem_nhds hm
      filter_upwards [h.contDiff.continuous.continuousAt.preimage_mem_nhds ho] with σ hσ S
      have hid : fderiv ℝ (bend ψ S) (γ σ) = ContinuousLinearMap.id ℝ E3 := by
        have he : bend ψ S =ᶠ[𝓝 (γ σ)] id := by
          filter_upwards [eventually_bend_off hc hσ] with p hp using hp S
        rw [he.fderiv_eq, fderiv_id]
      by_cases hI : σ ∈ I <;> simp [bentCurve, bentField, hI, bend_of_notMem S hσ, hid]
  · left
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hτ] with σ hσ S
    simp [bentCurve, bentField, show σ ∉ I from hσ]

/-- Away from the cube the bent curve is the old one. -/
theorem IsStrand.off (h : IsStrand ψ I γ f) (hc : Continuous ψ) (S : ℝ × ℝ → E3) {τ : ℝ}
    (hτ : τ ∈ I → γ τ ∉ ψ '' standardBall) : bentCurve ψ S I γ τ = γ τ ∧
      deriv (bentCurve ψ S I γ) τ = deriv γ τ ∧ bentField ψ S I γ f τ = f τ := by
  rcases h.cases_nhds hc τ with h' | ⟨-, hI, hm⟩
  · have he : bentCurve ψ S I γ =ᶠ[𝓝 τ] γ := by
      filter_upwards [h'] with σ hσ using (hσ S).1
    exact ⟨(h'.self_of_nhds S).1, he.deriv_eq, (h'.self_of_nhds S).2⟩
  · exact absurd hm (hτ hI)

section Smooth

variable (h : IsStrand ψ I γ f) (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ)
  (hinj : Function.Injective ψ)
include h hψ hinj

/-- In the cube the bent curve runs along the core of the strip, with its normal as field. -/
theorem IsStrand.on {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (hf : IsFlat S) {τ : ℝ} (hτ : τ ∈ I)
    (hm : γ τ ∈ ψ '' standardBall) : ∃ t : ℝ, |t| ≤ 3 ∧ γ τ = ψ !₂[t, 0, 0] ∧
      bentCurve ψ S I γ τ = ψ (S (t, 0)) ∧ ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
        deriv (bentCurve ψ S I γ) τ = fderiv ℝ ψ (S (t, 0)) (a • coreVel S t) ∧
        bentField ψ S I γ f τ =
          fderiv ℝ ψ (S (t, 0)) (e • coreField S t + b • coreVel S t) := by
  obtain ⟨t, ht, a, e, b, ha, he, h1, h2, h3⟩ := h.axis τ hτ hm
  have hq : (!₂[t, 0, 0] : E3) ∈ standardBall := fun k => by
    fin_cases k <;> simp [ht]
  have hev : bentCurve ψ S I γ =ᶠ[𝓝 τ] fun σ => bend ψ S (γ σ) := by
    filter_upwards [h.nhds τ hτ hm] with σ hσ
    simp [bentCurve, hσ]
  have hd := differentiableAt_bend hψ hinj hS hf t
  rw [← h1] at hd
  have hd' := hd.hasFDerivAt.comp_hasDerivAt τ
    ((h.contDiff.differentiable (by simp)).differentiableAt (x := τ)).hasDerivAt
  refine ⟨t, ht, h1, ?_, a, e, b, ha, he, ?_, ?_⟩
  · rw [hev.eq_of_nhds, h1, bend_apply hinj S hq, thick_axis]
  · rw [hev.deriv_eq]
    refine hd'.deriv.trans ?_
    rw [h2, h1, fderiv_bend hψ hinj hS hf, fderiv_thick hS]
    simp
  · rw [bentField, if_pos hτ, h3, h1, fderiv_bend hψ hinj hS hf, fderiv_thick hS]
    simp [vertical, add_comm]

/-- A smooth family of strips gives a smooth family of bent curves. -/
theorem IsStrand.contDiff_bentCurve {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) (hf : ∀ u, IsFlat (S u)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bentCurve ψ (S p.1) I γ p.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, τ⟩ => ?_
  have hγ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => γ p.2) (u, τ) :=
    (h.contDiff.comp contDiff_snd).contDiffAt
  rcases h.cases_nhds hψ.1.continuous τ with h' | ⟨hI, hτ, hm⟩
  · refine hγ.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually h'] with p hp using (hp _).1
  · obtain ⟨t, -, -, -, -, -, -, ht, -⟩ := h.axis τ hτ hm
    have h1 := contDiffAt_bend hψ hinj hS hf u t
    rw [← ht] at h1
    have h2 := ContDiffAt.comp (f := fun p : ℝ × ℝ => (p.1, γ p.2)) (u, τ) h1
      (contDiffAt_fst.prodMk hγ)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hI] with p hp
    simp [bentCurve, show p.2 ∈ I from hp]

/-- A smooth family of strips gives a smooth family of bent fields. -/
theorem IsStrand.contDiff_bentField {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) (hf : ∀ u, IsFlat (S u)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bentField ψ (S p.1) I γ f p.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, τ⟩ => ?_
  have hγ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => γ p.2) (u, τ) :=
    (h.contDiff.comp contDiff_snd).contDiffAt
  have hff : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => f p.2) (u, τ) :=
    (h.contDiff_field.comp contDiff_snd).contDiffAt
  rcases h.cases_nhds hψ.1.continuous τ with h' | ⟨hI, hτ, hm⟩
  · refine hff.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually h'] with p hp using (hp _).2
  · obtain ⟨t, -, -, -, -, -, -, ht, -⟩ := h.axis τ hτ hm
    have h1 := contDiffAt_bend hψ hinj hS hf u t
    rw [← ht] at h1
    have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun p : ℝ × ℝ => bend ψ (S p.1))
        ((u, τ), γ τ) :=
      ContDiffAt.comp (f := fun p : (ℝ × ℝ) × E3 => (p.1.1, p.2)) ((u, τ), γ τ) h1
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have h3 := (ContDiffAt.fderiv (g := fun p : ℝ × ℝ => γ p.2) (x₀ := (u, τ)) (m := ∞) h2 hγ
      le_rfl).clm_apply hff
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hI] with p hp
    simp [bentField, show p.2 ∈ I from hp]

end Smooth

end Homfly.SmallCircle
