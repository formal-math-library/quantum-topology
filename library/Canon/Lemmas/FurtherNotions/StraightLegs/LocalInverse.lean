/-
Smooth inverses near a point of space, and differentials of maps along curves.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local inverses of maps of space

## Main statements

* `FurtherNotions.StraightLegs.eventually_mem_of_isCompact`: near a point of a compact image only the
  parameters near those of the point matter.
* `FurtherNotions.StraightLegs.exists_two_sided_inverse`: a smooth map of space that keeps the
  orientation at a point has a smooth inverse on both sides there.
* `FurtherNotions.StraightLegs.fderiv_apply_deriv_of_eqOn`: a map that carries a curve to a curve
  carries the velocity along.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.StraightLegs

open RibbonGraphB

/-- Only the parameters in an open set that contains the parameters of a point `p` give points
near `p`. -/
theorem eventually_mem_of_isCompact {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [T2Space E] {f : X → E} (hf : Continuous f) {K N : Set X} (hK : IsCompact K) (hN : IsOpen N)
    {p : E} (h : ∀ x ∈ K, f x = p → x ∈ N) : ∀ᶠ y in 𝓝 p, ∀ x ∈ K, f x = y → x ∈ N := by
  have hc : IsClosed (f '' (K \ N)) := ((hK.diff hN).image hf).isClosed
  have hp : p ∉ f '' (K \ N) := by
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (h x hx.1 rfl)
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with y hy x hx hxy
  by_contra hxN
  exact hy ⟨x, ⟨hx, hxN⟩, hxy⟩

/-- Near a point at which a smooth map of space keeps the orientation it has a smooth inverse on
both sides. -/
theorem exists_two_sided_inverse {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {p : ℝ × ℝ × ℝ} (hdet : 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    ∃ (O : Set (ℝ × ℝ × ℝ)) (inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen O ∧ Φ p ∈ O ∧
      ContDiffOn ℝ ∞ inv O ∧ inv (Φ p) = p ∧ (∀ y ∈ O, Φ (inv y) = y) ∧
      ∀ᶠ v in 𝓝 p, inv (Φ v) = v := by
  obtain ⟨O, inv, hO, hpO, hinv, hp, hright⟩ := Pushdown.exists_smooth_inverse hΦ hdet
  refine ⟨O, inv, hO, hpO, hinv, hp, hright, ?_⟩
  -- the map is injective near the point
  have hinj := injective_of_det3_pos _ hdet
  set e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearEquiv.ofInjectiveEndo
    ((fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      hinj).toContinuousLinearEquiv with he
  have hd : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
    rw [show (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ Φ p from
      ContinuousLinearMap.ext fun _ => rfl]
    exact hΦ.contDiffAt.hasStrictFDerivAt (by simp)
  set h := hd.toOpenPartialHomeomorph Φ with hh
  have hcoe : (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = Φ := hd.toOpenPartialHomeomorph_coe
  have hsrc : h.source ∈ 𝓝 p := h.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have hci : ContinuousAt (fun v => inv (Φ v)) p :=
    (hinv.continuousOn.continuousAt (hO.mem_nhds hpO)).comp hΦ.continuous.continuousAt
  have hsrc' : ∀ᶠ v in 𝓝 p, inv (Φ v) ∈ h.source := by
    have := hci.tendsto
    rw [hp] at this
    exact this.eventually_mem hsrc
  filter_upwards [hsrc, hsrc', hΦ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)]
    with v hv hv' hvO
  refine h.injOn hv' hv ?_
  rw [hcoe]
  exact hright _ hvO

/-- A map that carries a curve to a curve carries its velocity to the velocity, also at the ends
of the interval of parameters. -/
theorem fderiv_apply_deriv_of_eqOn {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ γ' : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hg : DifferentiableAt ℝ g (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (hγ' : DifferentiableAt ℝ γ' s) (h : ∀ᶠ u in 𝓝[Icc 0 1] s, g (γ u) = γ' u) :
    fderiv ℝ g (γ s) (deriv γ s) = deriv γ' s := by
  have h1 : HasDerivWithinAt (fun u => g (γ u)) (fderiv ℝ g (γ s) (deriv γ s)) (Icc 0 1) s :=
    (hg.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u => g (γ u)) (deriv γ' s) (Icc 0 1) s :=
    hγ'.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hs)
  exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ h1 h2

end FurtherNotions.StraightLegs

end
