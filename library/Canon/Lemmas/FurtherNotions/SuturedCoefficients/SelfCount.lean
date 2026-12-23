/-
Lemmas only: no signed disks join a generator to itself.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscHalfTurn
import Canon.Lemmas.Sutured.Orientations.FramedTori
import Canon.Lemmas.Sutured.Orientations.TamedPaths

/-!
# No signed disks from a generator to itself

The index of the linearised operator of a disk from a generator to itself is even, and a disk with
a sign has index one.  So disks that join a generator to itself, the constant one among them, have
no sign, and their signed count is zero.

## Main results

* `FurtherNotions.SuturedCoefficients.diskSign_self`: such a disk has no sign.
* `FurtherNotions.SuturedCoefficients.signedCount_self`: the count is zero, whatever the classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Sutured FloerAnalysis.Orientation FloerTheory.RectangleSigns

namespace FurtherNotions.SuturedCoefficients

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] [NeZero D.size]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **A disk from a generator to itself has no sign.** -/
theorem diskSign_self (J : T.Path) (or : T.Orientations) {x : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :
    or.diskSign (x := x) (y := x) J.1 φ O = 0 := by
  have h : ∀ ε, ¬or.HasDiskSign (x := x) (y := x) J.1 φ O ε := by
    rintro ε ⟨hJ, -, -, -, r, b, hr, -, -, hm, hn, hb, -⟩
    obtain ⟨F, hF⟩ := D.exists_framedTori
    obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr.1
    have := gauge_shift_index hF (SurfaceFloerData.isTamedPath hJ) hr.1 hG hb
    omega
  simp [CoherentOrientation.diskSign, h]

/-- **No signed disks from a generator to itself**, in any classes. -/
theorem signedCount_self (J : T.Path) (or : T.Orientations) (x : D.Generator)
    (P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x →
      Prop) : or.signedCount J.1 x x P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · exact finsum_mem_eq_zero_of_forall_eq_zero fun O _ => diskSign_self J or φ O
  · rfl

end FurtherNotions.SuturedCoefficients
