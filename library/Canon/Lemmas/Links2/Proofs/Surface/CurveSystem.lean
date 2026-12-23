/-
Systems of disjoint curves that do not separate an open subset of a surface.
-/
import Canon.Lemmas.Links2.Proofs.Surface.DualCurves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SystemLinks
import Canon.Published2.CurveSystem

/-!
# Non-separating systems of curves

The proofs consider systems of disjoint curves in a subset `V` of a surface that do not separate it.
They are the official non-separating systems, except that the curves may fill `V`.  They cannot fill
a nonempty open set.

## Main results

* `Published2.Links.Surface.isNonseparatingIn_iff`: for every subset.
* `Published2.Links.Surface.isSystemIn_iff`: for the nonempty open subsets.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Surface

open Canon (SimpleClosedCurve)

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- **Systems of curves.**  Curves form an official non-separating system in `V` exactly when they
are disjoint curves that do not separate `V` in the sense of the proofs, and `V` has points on none
of them. -/
theorem isNonseparatingIn_iff {V : Set F} {m : ℕ} {x : Fin m → SimpleClosedCurve (𝓡 2) F} :
    CurveSystem.IsNonseparatingIn (𝓡 2) V (fun i => onCircle (x i)) ↔
      Canon.IsSystemIn V x ∧ (V \ ⋃ i, (x i).range).Nonempty := by
  constructor
  · intro h
    have h1 := h.range_subset
    have h2 := h.disjoint
    have h3 := h.isConnected_diff
    simp only [range_onCircle] at h1 h2 h3
    exact ⟨⟨h1, fun i j hij => h2 i j hij, h3.isPreconnected⟩, h3.nonempty⟩
  · rintro ⟨h, hne⟩
    refine ⟨fun i => isSmoothEmbedding_onCircle (x i), fun i => ?_, fun i j hij => ?_, ?_⟩
    · rw [range_onCircle]
      exact h.subset i
    · rw [range_onCircle, range_onCircle]
      exact h.disjoint hij
    · simp only [range_onCircle]
      exact ⟨hne, h.isPreconnected⟩

/-- Disjoint curves do not separate the nonempty open set `V` in the sense of the proofs exactly
when they form an official non-separating system in `V`. -/
theorem isSystemIn_iff {V : Set F} (hV : IsOpen V) (hV' : V.Nonempty) {m : ℕ}
    {x : Fin m → SimpleClosedCurve (𝓡 2) F} :
    Canon.IsSystemIn V x ↔ CurveSystem.IsNonseparatingIn (𝓡 2) V fun i => onCircle (x i) := by
  refine (isNonseparatingIn_iff.trans (and_iff_left ?_)).symm
  by_contra hne
  have hint : interior V = ∅ := Canon.interior_eq_empty_of_subset_curves (I := 𝓡 2)
    (γ := fun i => (x i).toFun) (s := fun _ => univ) (by simp)
    (fun i t _ => ((x i).contMDiff_toFun t).of_le (by simp)) (by
      simpa [SimpleClosedCurve.range, not_nonempty_iff_eq_empty, sdiff_eq_empty] using hne)
  rw [hV.interior_eq] at hint
  exact hV'.ne_empty hint

end Published2.Links.Surface
