/-
Square roots of coordinates of a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# Square roots of coordinates

If a complex function is one of the coordinates of a manifold, then the double cover which is
branched along its zeros has the square root of this coordinate as a coordinate.

* `FurtherProofs.Orbifold.isRootAt_fst`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

namespace FurtherProofs.Orbifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {T : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The square root in coordinates of which the first one is the function. -/
theorem isRootAt_fst {f : M → ℂ}
    {Φ : PartialDiffeomorph J (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) M (ℂ × T) ∞}
    (hf : ∀ u ∈ Φ.source, (Φ u).1 = f u) {q : ℂ × T} (hq : (q.1 ^ 2, q.2) ∈ Φ.target) :
    IsRootAt 𝓘(ℝ, ℂ × T) J (fun q => Φ.symm (q.1 ^ 2, q.2)) f Prod.fst q := by
  have hc : Continuous fun q : ℂ × T => (q.1 ^ 2, q.2) := by fun_prop
  have h1 : ∀ᶠ z : ℂ × T in 𝓝 q, (z.1 ^ 2, z.2) ∈ Φ.target :=
    hc.continuousAt.eventually (Φ.open_target.mem_nhds hq)
  have h2 : ∀ᶠ z in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℂ × T) J ∞ (fun q => Φ.symm (q.1 ^ 2, q.2)) z := by
    filter_upwards [h1] with z hz
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).comp z
      ((contDiff_fst.pow 2).contMDiff.prodMk contDiff_snd.contMDiff).contMDiffAt
  refine ⟨h2, .of_forall fun z => contDiff_fst.contMDiff.contMDiffAt, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [h1] with z hz
    exact (congrArg Prod.fst (Φ.right_inv hz)).symm.trans (hf _ (Φ.map_target hz))
  · have h3 : MDifferentiableAt J 𝓘(ℝ, T) (fun u => (Φ u).2) (Φ.symm (q.1 ^ 2, q.2)) :=
      ((contMDiff_snd (n := ∞)).contMDiffAt.comp _ (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds (Φ.map_target hq)))).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp q h3 (h2.self_of_nhds.mdifferentiableAt (by simp))
    have h5 : (fun u => (Φ u).2) ∘ (fun q : ℂ × T => Φ.symm (q.1 ^ 2, q.2)) =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [h1] with z hz
      exact (congrArg Prod.snd (Φ.right_inv hz)).trans rfl
    rw [h5.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at h4
    rw [mfderiv_eq_fderiv, fderiv_fst] at hv'
    refine Prod.ext hv' ((congrArg (fun L : ℂ × T →L[ℝ] T => L v) h4).trans ?_)
    exact (congrArg (mfderiv J 𝓘(ℝ, T) _ _) hv).trans (map_zero _)

end FurtherProofs.Orbifold
