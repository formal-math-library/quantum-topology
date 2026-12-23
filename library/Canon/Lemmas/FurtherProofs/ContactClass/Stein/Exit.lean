/-
The exit map of a radial flow.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.HittingTime
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.RadialFlow

/-!
# The exit map of a radial flow

The orbits of a radial flow on the domain `{ρ ≤ c}` leave the domain at points that depend smoothly
on the orbit.

## Main definitions

* `FurtherProofs.ContactClass.IsLevelMap ρ c ι`: the map `ι` parametrises the level `{ρ = c}`.
* `FurtherProofs.ContactClass.exitPoint Θ F ι`: the exit map.

## Main results

* `FurtherProofs.ContactClass.IsRadialFlow.exitPoint_eq`: the value of the exit map.
* `FurtherProofs.ContactClass.IsRadialFlow.contMDiffAt_exitPoint`: the exit map is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.ContactClass

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `ι` of a three-manifold is a smooth embedding onto the level `{ρ = c}`. -/
structure IsLevelMap (ρ : V → ℝ) (c : ℝ) (ι : M → V) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ ι
  /-- The differentials are injective. -/
  injective_mfderiv : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y)
  /-- The image is the level. -/
  range_eq : range ι = {x | ρ x = c}

omit [ChartedSpace (ℂ × ℂ) V] [TopologicalSpace V] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
open scoped Classical in
/-- The point at which the orbit of a point under the flow `Θ` meets the image of `ι` off the zeros
of `F`, if there is one. -/
def exitPoint [Nonempty M] (Θ : ℝ → V → V) (F : V → ℂ) (ι : M → V) (x : V) : M :=
  if h : ∃ y t, Θ t x = ι y ∧ F (ι y) ≠ 0 then h.choose else Classical.arbitrary M

namespace IsRadialFlow

variable {ρ : V → ℝ} {c : ℝ} {F : V → ℂ} {C : Set V} {Θ : ℝ → V → V} {ι : M → V}

/-- The value of `ρ` on the level. -/
theorem _root_.FurtherProofs.ContactClass.IsLevelMap.apply_eq (hι : IsLevelMap ρ c ι) (y : M) :
    ρ (ι y) = c := by
  have : ι y ∈ range ι := ⟨y, rfl⟩
  rwa [hι.range_eq] at this

/-- The orbits near an orbit that leaves the domain leave the domain as well. -/
theorem eventually_exists_apply_eq_level [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
    (h : IsRadialFlow ρ c F C Θ) (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hFc : Continuous F) (hι : IsLevelMap ρ c ι)
    {x : V} {t : ℝ} {y : M} (hy : Θ t x = ι y) (hF : F (ι y) ≠ 0) :
    ∃ τ : V → ℝ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ τ x ∧ τ x = t ∧
      ∀ᶠ z in 𝓝 x, ∃ y', Θ (τ z) z = ι y' ∧ F (ι y') ≠ 0 := by
  obtain ⟨τ, hτ, hτx, hev⟩ := exists_contMDiffAt_time h.contMDiff hρ (x := x) (t := t)
    (c := c) (by rw [hy, hι.apply_eq]) (by
      have := h.deriv_pos _ (hι.apply_eq y) hF
      rw [← hy] at this
      simp only [← h.map_add] at this
      rwa [deriv_comp_add_const (fun s => ρ (Θ s x)), zero_add] at this)
  refine ⟨τ, hτ, hτx, ?_⟩
  have hc : ContinuousAt (fun z => F (Θ (τ z) z)) x :=
    hFc.continuousAt.comp (h.contMDiff.continuous.continuousAt.comp
      (hτ.continuousAt.prodMk continuousAt_id))
  filter_upwards [hev, hc.eventually_ne (show F (Θ (τ x) x) ≠ 0 by rwa [hτx, hy])] with z hz hz'
  have hmem : Θ (τ z) z ∈ range ι := by
    rw [hι.range_eq]
    exact hz
  obtain ⟨y', hy'⟩ := hmem
  exact ⟨y', hy'.symm, by rwa [hy']⟩

variable [Nonempty M]

/-- The value of the exit map. -/
theorem exitPoint_eq (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) (hι : IsLevelMap ρ c ι)
    {x : V} {t : ℝ} {y : M} (hy : Θ t x = ι y) (hF : F (ι y) ≠ 0) : exitPoint Θ F ι x = y := by
  have hex : ∃ y t, Θ t x = ι y ∧ F (ι y) ≠ 0 := ⟨y, t, hy, hF⟩
  obtain ⟨s, hs, -⟩ := hex.choose_spec
  rw [exitPoint, dif_pos hex]
  refine hι.isEmbedding.injective ?_
  rw [← hs, ← hy, h.eq_of_apply_eq hρ (s := t) (t := s) (by rw [hy, hι.apply_eq])
    (by rw [hs, hι.apply_eq]) (by rwa [hy])]

/-- The exit map is constant on orbits. -/
theorem exitPoint_apply (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) (hι : IsLevelMap ρ c ι)
    {x : V} {t : ℝ} {y : M} (hy : Θ t x = ι y) (hF : F (ι y) ≠ 0) (s : ℝ) :
    exitPoint Θ F ι (Θ s x) = exitPoint Θ F ι x := by
  rw [h.exitPoint_eq hρ hι hy hF]
  refine h.exitPoint_eq hρ hι (t := t - s) ?_ hF
  rw [← h.map_add, sub_add_cancel, hy]

variable [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]

/-- The exit map is smooth. -/
theorem contMDiffAt_exitPoint (h : IsRadialFlow ρ c F C Θ)
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hFc : Continuous F) (hι : IsLevelMap ρ c ι)
    {x : V} {t : ℝ} {y : M} (hy : Θ t x = ι y) (hF : F (ι y) ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (exitPoint Θ F ι) x := by
  obtain ⟨τ, hτ, -, hev⟩ := h.eventually_exists_apply_eq_level hρ hFc hι hy hF
  refine Manifold.contMDiffAt_of_immersion_comp hι.contMDiff hι.isEmbedding.isInducing
    (hι.injective_mfderiv _) ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => Θ (τ z) z) x :=
    h.contMDiff.contMDiffAt.comp x (hτ.prodMk contMDiffAt_id)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  obtain ⟨y', hy', hF'⟩ := hz
  rw [Function.comp_apply, h.exitPoint_eq hρ.continuous hι hy' hF', hy']

end IsRadialFlow

end FurtherProofs.ContactClass
