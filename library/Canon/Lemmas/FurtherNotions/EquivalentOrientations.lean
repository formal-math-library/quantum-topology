/-
Equivalent systems of orientations give isomorphic homology on any set of generators.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Homology

/-!
# Equivalent systems of orientations

Two equivalent systems of orientations differ over a class of disks by signs of its corners, also
when not all generators are joined by classes: the signs are chosen on each class of joined
generators.  So the signed counts of disks are conjugate, and the homology over the integers of
every flavour is the same: Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Lemma 4.16.

## Main results

* `FurtherNotions.exists_signs_of_areEquivalent`: the signs of the generators.
* `FurtherNotions.nonempty_integralHomology_equiv`: the isomorphism.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation
open FurtherTheory.OrientationSystems
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  (hg : 0 < D.genus) {or or₂ : D.Orientations} {G : Set D.Generator}
include hg

/-- **Equivalent systems differ by signs of the generators.** -/
theorem exists_signs_of_areEquivalent (h : D.AreEquivalent or or₂ G) :
    ∃ e : D.Generator → ℤˣ, ∀ x ∈ G, ∀ y ∈ G, ∀ φ : DiskClass D x y,
      ratio or or₂ φ = e x * e y := by
  let s : Setoid D.Generator :=
    { r := fun x y => Nonempty (DiskClass D x y)
      iseqv := ⟨fun x => ⟨Quot.mk _ ⟨ContinuousMap.const _ x.1, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩⟩,
        fun ⟨φ⟩ => ⟨(exists_inverse hg φ).choose⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩ }
  have key : ∀ c : Quotient s, ∃ e : D.Generator → ℤˣ, ∀ x ∈ G, ∀ y ∈ G, Quotient.mk s x = c →
      Quotient.mk s y = c → ∀ φ : DiskClass D x y, ratio or or₂ φ = e x * e y := fun c => by
    obtain ⟨e, he⟩ := FurtherTheory.OrientationSystems.exists_signs_of_areEquivalent hg
      (G := {x ∈ G | Quotient.mk s x = c}) (or := or) (or₂ := or₂)
      (fun x hx y hy => Quotient.exact (hx.2.trans hy.2.symm)) fun x hx => h x hx.1
    exact ⟨e, fun x hx y hy hxc hyc => he x ⟨hx, hxc⟩ y ⟨hy, hyc⟩⟩
  choose e he using key
  refine ⟨fun x => e (Quotient.mk s x) x, fun x hx y hy φ => ?_⟩
  have hxy : Quotient.mk s x = Quotient.mk s y := Quotient.sound ⟨φ⟩
  exact (he _ x hx y hy hxy rfl φ).trans (by simp only [hxy])

/-- **Equivalent systems give isomorphic homology**, for every path, flavour and set of
generators. -/
theorem nonempty_integralHomology_equiv (h : D.AreEquivalent or or₂ G) (J : D.StructurePath)
    (f : Flavour) :
    Nonempty (D.integralHomology or J f G ≃ₗ[ℤ[X]] D.integralHomology or₂ J f G) := by
  obtain ⟨e, he⟩ := exists_signs_of_areEquivalent hg h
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

end FurtherNotions
