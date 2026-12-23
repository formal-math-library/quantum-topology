/-
A corner in space is no smooth curve.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Web

/-!
# A corner is no smooth edge

The corner `x₁ = |x₀|`, `x₂ = 0` is carried onto a line by a homeomorphism of space, but by no
diffeomorphism near the origin.  So it is what separates the smooth local models of webs from
topological ones.

* `GaugeAnalysis.WebsExamples.not_hasLocalModel_corner`: the corner has no smooth line as local model.
* `GaugeAnalysis.WebsExamples.not_carrier_eq_corner_near`: no web looks like it off its vertices.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter InstantonWeb

namespace GaugeAnalysis.WebsExamples

/-- The corner `x₁ = |x₀|` in the plane `x₂ = 0`. -/
def corner : Set Space := {x | x 1 = |x 0| ∧ x 2 = 0}

/-- **No diffeomorphism carries the corner at the origin onto a line.** -/
theorem not_hasLocalModel_corner :
    ¬ HasLocalModel corner (0 : Space) {x | x 1 = 0 ∧ x 2 = 0} := by
  rintro ⟨φ, hp, hp0, hφ, hψ, hmem⟩
  set c : ℝ → Space := fun s => s • EuclideanSpace.single (0 : Fin 3) 1 with hc
  set γ : ℝ → Space := fun s => φ.symm (c s) with hγ
  have hc0 : c 0 = 0 := by simp [c]
  have h0 : (0 : Space) ∈ φ.target := hp0 ▸ φ.map_source hp
  have hγ0 : γ 0 = 0 := by
    simp only [γ, hc0]
    have h := φ.left_inv hp
    rwa [hp0] at h
  have hcd : HasDerivAt c (EuclideanSpace.single (0 : Fin 3) 1) 0 := by
    simpa [c] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  obtain ⟨v, hv⟩ : ∃ v, HasDerivAt γ v 0 := by
    have hd : DifferentiableAt ℝ φ.symm (c 0) := by
      rw [hc0]
      exact (hψ.contDiffAt (φ.open_target.mem_nhds h0)).differentiableAt (by simp)
    exact ⟨_, (hd.comp 0 hcd.differentiableAt).hasDerivAt⟩
  have htarget : ∀ᶠ s in 𝓝 0, c s ∈ φ.target := by
    refine hcd.continuousAt.preimage_mem_nhds ?_
    rw [hc0]
    exact φ.open_target.mem_nhds h0
  have hcorner : ∀ᶠ s in 𝓝 0, γ s 1 = |γ s 0| ∧ γ s 2 = 0 := by
    filter_upwards [htarget] with s hs
    refine (hmem (γ s) (φ.map_target hs)).2 ?_
    rw [φ.right_inv hs]
    simp [c]
  have hcoord : ∀ k : Fin 3, HasDerivAt (fun s => γ s k) (v k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hv
  have h2 : v 2 = 0 := ((hcoord 2).congr_of_eventuallyEq
    (hcorner.mono fun s hs => hs.2.symm)).unique (hasDerivAt_const 0 0)
  have hmin : ∀ w, (∀ᶠ s in 𝓝 0, w s ≤ γ s 1) → w 0 = γ 0 1 → ∀ d, HasDerivAt w d 0 →
      d = v 1 := by
    intro w hle heq d hd
    have hext : IsLocalMin (fun s => γ s 1 - w s) 0 := by
      filter_upwards [hle] with s hs
      simp only [heq, sub_self]
      linarith
    linarith [hext.hasDerivAt_eq_zero ((hcoord 1).sub hd)]
  have hz : γ 0 1 = 0 ∧ γ 0 0 = 0 := by simp [hγ0]
  have ha : v 0 = v 1 := hmin _ (hcorner.mono fun s hs => hs.1 ▸ le_abs_self _)
    (by simp [hz]) _ (hcoord 0)
  have hb : -v 0 = v 1 := hmin _ (hcorner.mono fun s hs => hs.1 ▸ neg_le_abs _)
    (by simp [hz]) _ (hcoord 0).neg
  have hv0 : v = 0 := by
    ext k
    fin_cases k <;> simp [h2] <;> linarith
  have hφd : DifferentiableAt ℝ φ (γ 0) := by
    rw [hγ0]
    exact (hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasDerivAt c (fderiv ℝ φ (γ 0) v) 0 :=
    (hφd.hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq
      (htarget.mono fun s hs => (φ.right_inv hs).symm)
  have := congrArg (fun x : Space => x 0) (hcd.unique (hv0 ▸ hcomp))
  simp at this

/-- No web is the corner near the origin with the origin off its vertices. -/
theorem not_carrier_eq_corner_near (K : Web) {U : Set Space} (hU : IsOpen U) (h0 : (0 : Space) ∈ U)
    (hK : K.carrier ∩ U = corner ∩ U) : (0 : Space) ∈ K.vertices := by
  by_contra hv
  have h0c : (0 : Space) ∈ K.carrier := by
    have : (0 : Space) ∈ corner ∩ U := ⟨by simp [corner], h0⟩
    exact (hK ▸ this).1
  obtain ⟨φ, hp, hp0, hφ, hψ, hmem⟩ := K.smooth_edge 0 ⟨h0c, hv⟩
  refine not_hasLocalModel_corner ⟨φ.restrOpen U hU, ⟨hp, h0⟩, hp0, hφ.mono inter_subset_left,
    hψ.mono inter_subset_left, fun x hx => ?_⟩
  have := Set.ext_iff.1 hK x
  simp only [mem_inter_iff, hx.2, and_true] at this
  exact this.symm.trans (hmem x hx.1)

end GaugeAnalysis.WebsExamples
