/-
Signs of strips and families near their images.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Signs of strips depend on the family near the image

A strip sees a family of structures only near its image: two families that agree on an open set
around the image give it the same signs.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 6.

## Main results

* `FloerTheory.TriangleSystems.hasStripSign_iff_of_eqOn`: signs depend on the family near the image.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FloerTheory.TriangleSystems

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem familyOperator_congr {r : StripRep d X}
    (h : ∀ p ∈ HeegaardFloer.strip, K p.1 p.2 (r.map p) = K' p.1 p.2 (r.map p)) :
    familyOperator r K = familyOperator r K' := by
  funext ξ p
  simp only [familyOperator, StripRep.operator]
  split_ifs with hp
  · rw [h p hp]
  · rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem isFamilyLinearization_congr {U : Set X} (hU : IsOpen U) {r : StripRep d X}
    (hr : ∀ p ∈ HeegaardFloer.strip, r.map p ∈ U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, K s t q = K' s t q)
    (hl : IsFamilyLinearization r K) : IsFamilyLinearization r K' := by
  intro ξ hξ p hp
  have hp' : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
  have e : familyOperator r K' = familyOperator r K :=
    familyOperator_congr fun q hq => (h q.1 hq.1 q.2 _ (hr q hq)).symm
  have hn : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K' s p.2) (r.map p) (p.1, z)) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p))]
      fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K s p.2) (r.map p) (p.1, z) := by
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).symm
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) := continuousAt_extChartAt_symm _
    have hmem := hc.preimage_mem_nhds (by
      rw [extChartAt_to_inv]
      exact hU.mem_nhds (hr p hp'))
    filter_upwards [hmem] with z hz
    simp only [pathInChart, h p.1 hp'.1 p.2 _ hz]
    rfl
  rw [e, ← h p.1 hp'.1 p.2 _ (hr p hp'), hn.fderiv_eq]
  exact hl ξ hξ p hp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem cutPath_congr {U : Set X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, K s t q = K' s t q) (τ : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, cutPath K T τ s t q = cutPath K' T τ s t q :=
  fun s hs _ q hq => h s hs _ q hq

/-- **The signs of a strip depend on the family near its image alone.** -/
theorem hasStripSign_of_eqOn {U : Set X} (hU : IsOpen U) (hu : ∀ z, u z ∈ U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, K s t q = K' s t q)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') {ε : ℤ}
    (hs : HasStripSign o J K T φ u ε) : HasStripSign o J K' T φ u ε := by
  obtain ⟨hJ, ⟨-, hw, hq, hc, hd⟩, r, f, σ, hr, hmap, hl, he, hf, hσ, hε⟩ := hs
  have hdu : ∀ z, diskExtension u z ∈ U := fun z => by
    simp only [diskExtension]
    split <;> exact hu _
  have hrU : ∀ p ∈ HeegaardFloer.strip, r.map p ∈ U := fun p hp => hmap p hp ▸ hdu _
  refine ⟨hJ, ⟨hK', hw, hq, hc, fun z hz => ?_⟩, r, f, σ, hr, hmap,
    isFamilyLinearization_congr hU hrU h hl, ?_, hf, ?_, hε⟩
  · rw [hd z hz, h _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ _ (hdu z)]
  · rwa [← familyOperator_congr fun p hp => h p.1 hp.1 p.2 _ (hrU p hp)]
  · rwa [show (fun τ => familyOperator r (cutPath K' T τ)) =
      fun τ => familyOperator r (cutPath K T τ) from funext fun τ =>
        (familyOperator_congr fun p hp => cutPath_congr h τ p.1 hp.1 p.2 _ (hrU p hp)).symm]

/-- Two families of almost complex structures that agree around the image of a strip give it the
same signs. -/
theorem hasStripSign_iff_of_eqOn {U : Set X} (hU : IsOpen U) (hu : ∀ z, u z ∈ U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, K s t q = K' s t q)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ HasStripSign o J K' T φ u ε :=
  ⟨hasStripSign_of_eqOn hU hu h hK',
    hasStripSign_of_eqOn hU hu (fun s hs t q hq => (h s hs t q hq).symm) hK⟩

end FloerTheory.TriangleSystems

end
