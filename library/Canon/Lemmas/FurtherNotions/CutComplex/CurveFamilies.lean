/-
Isotopies of families of curves.
-/
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing
import Canon.Lemmas.FurtherNotions.CutComplex.Capping
import Canon.Lemmas.FurtherNotions.CutComplex.ESurfaces
import Canon.Lemmas.Surface.NormalCurveNull
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Isotopies of families of curves

Disjoint curves that bound no discs move to others together when they move there one by one.  On a
surface of genus `g` this holds for `g` disjoint curves that together do not separate.

## Main results

* `FurtherNotions.CutComplex.isotopicWithCompactSupport_iUnion_of_forall`: isotopic one by one,
  isotopic together.
* `FurtherNotions.CutComplex.curveClass_injective`: curves that together do not separate are pairwise
  not isotopic.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace Surface FurtherTheory

noncomputable section

namespace FurtherNotions.CutComplex

section Oriented

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- Disjoint smooth simple closed curves form a curve system. -/
theorem exists_isCurveSystem {n : ℕ} {c : Fin n → Set S}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c)) :
    ∃ γ : Fin n → ℝ → S, IsCurveSystem γ ∧ ∀ i, range (γ i) = c i := by
  choose γ hγ hp hm hi hint hr using hc
  refine ⟨γ, ⟨hγ, hp, fun i t h0 => ?_, fun i j s t h => ?_, hint⟩, hr⟩
  · have h1 := hm i t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl)
    exact one_ne_zero (α := ℝ) h1
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hr i ▸ mem_range_self s) (hr j ▸ h ▸ mem_range_self t)
    exact ⟨rfl, hi i s t h⟩

/-- **Isotopic one by one, isotopic together.**  Let the surface be compact and oriented.  Disjoint
simple closed curves in its interior that bound no discs are isotopic to others, taken together,
when each of them is isotopic to the corresponding one. -/
theorem isotopicWithCompactSupport_iUnion_of_forall [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} {c d : Fin n → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, c i ⊆ (𝓡∂ 2).interior S)
    (hcd : Pairwise (Disjoint on c)) (hcb : ∀ i, ¬ BoundsDisk (c i))
    (hd : ∀ i, IsSimpleClosedCurve (d i)) (hdi : ∀ i, d i ⊆ (𝓡∂ 2).interior S)
    (hdd : Pairwise (Disjoint on d)) (h : ∀ i, IsotopicWithCompactSupport (c i) (d i)) :
    IsotopicWithCompactSupport (⋃ i, c i) (⋃ i, d i) := by
  obtain ⟨C, hC, hCd, hcC, hcCU⟩ := Checks.exists_isSmoothSimpleClosedCurve_isotopic o hc hci hcd
  obtain ⟨D, hD, hDd, hdD, hdDU⟩ := Checks.exists_isSmoothSimpleClosedCurve_isotopic o hd hdi hdd
  refine hcCU.trans (.trans ?_ hdDU.symm)
  obtain ⟨γ, hγ, hγC⟩ := exists_isCurveSystem hC hCd
  obtain ⟨δ, hδ, hδD⟩ := exists_isCurveSystem hD hDd
  -- the curves are homotopic one by one
  have hH : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (γ i) fun s => δ i (ε * s) := fun i => by
    obtain ⟨F, hF, h0, -, h1⟩ := ((hcC i).symm.trans (h i)).trans (hdD i)
    have hγc := (hγ.contMDiff i).continuous
    obtain ⟨ε, hε, hε'⟩ := LoopHomotopic.of_range_subset_range (α := F 1 ∘ γ i) (β := δ i)
      ((F 1).continuous.comp hγc) (fun t => congrArg (F 1) (hγ.periodic i t))
      (fun s t e => (hγ.eq_imp i i s t ((F 1).injective e)).2) (hδ.contMDiff i).continuous
      (hδ.periodic i) (fun s t e => (hδ.eq_imp i i s t e).2)
      (by rw [range_comp, hγC, h1, hδD])
    refine ⟨ε, hε, .trans ?_ hε'⟩
    refine ⟨fun q => F (projIcc 0 1 (zero_le_one' ℝ) q.1) (γ i q.2), hF.comp
      (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        (hγc.comp continuous_snd)), fun t => ?_, fun t => ?_,
      fun u t => congrArg _ (hγ.periodic i t)⟩
    · show F (projIcc (0 : ℝ) 1 zero_le_one 0) (γ i t) = γ i t
      rw [projIcc_left]
      exact congrArg (fun k : S ≃ₜ S => k (γ i t)) h0
    · show F (projIcc (0 : ℝ) 1 zero_le_one 1) (γ i t) = F 1 (γ i t)
      rw [projIcc_right]
      rfl
  choose ε hε hεH using hH
  obtain ⟨hδ', hδU⟩ := hδ.comp_equiv_mul (.refl _) hε
  have hm : IsSmoothMulticurve (⋃ i, range (γ i)) := by
    refine ⟨n, C, fun i => ⟨hC i, fun hb => hcb i ?_⟩, hCd, by simp only [hγC]⟩
    obtain ⟨k, hk⟩ := (hcC i).exists_homeomorph
    exact (boundsDisk_image_homeomorph k _).1 (hk ▸ hb.boundsDisk)
  have hS := (hγ.smoothIsotopic_of_forall_not_loopHomotopic o hδ' (hγ.not_nullHomotopic o hm) hεH).2
  rw [hδU] at hS
  simp only [hγC, hδD] at hS
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hS
  refine .of_ambientIsotopic ⟨fun t => Skein.SurfaceDiagram.timeMap Φ.toHomeomorph hΦ t,
    continuous_snd.comp (Φ.continuous.comp (by fun_prop)), ?_, ?_⟩
  · exact Homeomorph.ext fun x => congrArg Prod.snd (hΦ0 x)
  · exact hΦ1

end Oriented

section Types

variable {S : Type*} [TopologicalSpace S] {g n : ℕ} (hS : IsOfType S g n 0) {k : ℕ}
  {c : Fin k → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, ∀ x ∈ c i, IsPlanarAt x)
  (hcd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ)

include hS hcd hci hconn

/-- Disjoint simple closed curves in the interior of a compact surface whose complement is connected
lie in different isotopy classes. -/
theorem curveClass_injective : Injective fun i => CurveClass.mk (c i) (hc i) := by
  have := hS.t2Space
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
  obtain ⟨A, hA, hAd, hAc⟩ := CurveSurgery.exists_collars_interior Y.orientation hc
    (fun i x hx => (isPlanarAt_iff_isInteriorPoint _ (by simp)).1 (hci i x hx)) hcd
  exact CurveSurgery.curveClass_injective_of_collars hc hconn.isPreconnected hA hAd hAc

include hc in
/-- Disjoint simple closed curves in the interior of a compact surface whose complement is connected
are isotopic to others, taken together, when each of them is isotopic to the corresponding one. -/
theorem isotopicWithCompactSupport_iUnion_of_isConnected {d : Fin k → Set S}
    (hd : ∀ i, IsSimpleClosedCurve (d i)) (hdi : ∀ i, ∀ x ∈ d i, IsPlanarAt x)
    (hdd : Pairwise (Disjoint on d)) (h : ∀ i, IsotopicWithCompactSupport (c i) (d i)) :
    IsotopicWithCompactSupport (⋃ i, c i) (⋃ i, d i) := by
  have := hS.t2Space
  have := hS.compactSpace
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
  exact isotopicWithCompactSupport_iUnion_of_forall Y.orientation hc
    (fun i x hx => (isPlanarAt_iff_isInteriorPoint _ (by simp)).1 (hci i x hx)) hcd
    (not_boundsDisk_of_isConnected_compl hS hc hci hconn) hd
    (fun i x hx => (isPlanarAt_iff_isInteriorPoint _ (by simp)).1 (hdi i x hx)) hdd h

end Types

end FurtherNotions.CutComplex
