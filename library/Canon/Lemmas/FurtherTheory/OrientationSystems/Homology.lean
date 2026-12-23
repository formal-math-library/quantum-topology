/-
Equivalent systems of orientations give isomorphic Heegaard Floer homology.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Classes
import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# Equivalent systems and the homology

Two equivalent systems of orientations differ over a class from `x` to `y` by `e x * e y` for signs
`e` of the generators, so the signed counts of disks are conjugate: Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Lemma 4.16.

## Main results

* `FurtherTheory.OrientationSystems.exists_signs_of_areEquivalent`: the signs of the generators.
* `FurtherTheory.OrientationSystems.diskSign_eq`: the signs of the disks.
* `FurtherTheory.OrientationSystems.nonempty_integralHomology_equiv`: the homology.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherTheory.OrientationSystems

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  (hg : 0 < D.genus) {or or₂ : D.Orientations} {x y : D.Generator} {G : Set D.Generator}
include hg

omit hg in
/-- A sign is the product of two others when the three multiply to one. -/
theorem eq_mul_of_mul_mul_eq_one : ∀ a b c : ℤˣ, a * b * c = 1 → b = a * c := by decide

/-- **Equivalent systems differ by signs of the generators**, when these are joined. -/
theorem exists_signs_of_areEquivalent
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (DiskClass D x y)) (h : D.AreEquivalent or or₂ G) :
    ∃ e : D.Generator → ℤˣ, ∀ x ∈ G, ∀ y ∈ G, ∀ φ : DiskClass D x y,
      ratio or or₂ φ = e x * e y := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨1, fun x hx => absurd hx (notMem_empty x)⟩
  rw [areEquivalent_iff_ratio hg] at h
  refine ⟨fun y => if hy : y ∈ G then ratio or or₂ (hjoin z hz y hy).some else 1,
    fun x hx y hy φ => ?_⟩
  simp only [dif_pos hx, dif_pos hy]
  have e := h z hz (juxtapose (juxtapose (hjoin z hz x hx).some φ)
    (exists_inverse hg (hjoin z hz y hy).some).choose)
  rw [ratio_juxtapose hg, ratio_juxtapose hg,
    (exists_inverse hg (hjoin z hz y hy).some).choose_spec.2] at e
  exact eq_mul_of_mul_mul_eq_one _ _ _ e

/-- The signs of a rigid disk for two systems differ by the ratio over its class. -/
theorem diskSign_eq (J : D.StructurePath) (φ : DiskClass D x y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :
    CoherentOrientation.diskSign or₂ J φ O =
      ratio or or₂ φ * CoherentOrientation.diskSign or J φ O := by
  have key : ∀ {or or₂ : D.Orientations} {n : ℤ}, CoherentOrientation.HasDiskSign or J φ O n →
      CoherentOrientation.HasDiskSign or₂ J φ O (ratio or or₂ φ * n) := by
    rintro or or₂ n ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv,
      hasSignRatio_ratio hg or or₂ φ J r hJ hr.1 b hb⟩
  by_cases hn : ∃ n, CoherentOrientation.HasDiskSign or J φ O n
  · obtain ⟨n, hn⟩ := hn
    rw [Orientation.diskSign_eq or hn, Orientation.diskSign_eq or₂ (key hn)]
  · have h' : ∀ n, ¬ CoherentOrientation.HasDiskSign or₂ J φ O n := fun n hn' => hn ⟨_, key hn'⟩
    push Not at hn
    simp [CoherentOrientation.diskSign, hn, h']

/-- **Equivalent systems give isomorphic homology**, for every path and flavour. -/
theorem nonempty_integralHomology_equiv
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (DiskClass D x y)) (h : D.AreEquivalent or or₂ G)
    (J : D.StructurePath) (f : Flavour) :
    Nonempty (D.integralHomology or J f G ≃ₗ[ℤ[X]] D.integralHomology or₂ J f G) := by
  obtain ⟨e, he⟩ := exists_signs_of_areEquivalent hg hjoin h
  refine FlavourLevels.nonempty_linearEquiv_of_units (Equiv.refl G) (fun x => e x.1) fun x y n => ?_
  have hc : AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      (fun φ O => CoherentOrientation.diskSign or₂ J φ O) n =
      (e x.1 * e y.1 : ℤˣ) *
        AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or J φ O) n := by
    simp only [AnalyticDiagram.integralHomology.count]
    split_ifs
    · simp
    · rw [mul_finsum]
      refine finsum_congr fun φ => ?_
      split_ifs
      · rw [mul_finsum_mem, ← he x.1 x.2 y.1 y.2 φ]
        exact finsum_congr fun O => finsum_congr fun _ => diskSign_eq hg J φ O
      · simp
  refine (congrArg (_ * ·) hc).trans ?_
  rw [← mul_assoc, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]

end FurtherTheory.OrientationSystems
