/-
Reversing the orientation of a surgery.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Surgery with the orientations reversed

The same embedding of the complement, with the new solid tori entered backwards, makes a surgery
of `(Y, oY)` with coefficient `p / q` one of `(Y, -oY)` with coefficient `-p / q`, measured on
the conjugate tube.

## Main results

* `FloerTheory.SlopeFillings.isOrientedDehnSurgery_reversed`
-/

open scoped Manifold ContDiff
open Manifold3

noncomputable section

namespace FloerTheory.SlopeFillings

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y k} {T : Knot.Tube L}
  {p q : Fin k → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **Reversed orientations.** -/
theorem isOrientedDehnSurgery_reversed (hs : IsOrientedDehnSurgery oY T p q oM) :
    IsOrientedDehnSurgery (-oY) T.conj (fun i => -p i) q (-oM) := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, ⟨oU, hoU, hoe⟩, hgs, hgo, hcov, hdet, hglue⟩ := hs
  have hflip : Function.Surjective fun x : ℝ × ℂ => angleChange (-1) 0 0 1 x :=
    fun x => ⟨(-x.1, x.2), by simp [angleChange_neg_one_one]⟩
  refine ⟨hM, fun i => Knot.Tube.conj_preserves_neg (hT i), e,
    fun i x => g i (angleChange (-1) 0 0 1 x), r, fun i => -s i, he, hes,
    ⟨-oU, Manifold.Orientation.preserves_neg_neg_iff.2 hoU,
      Manifold.Orientation.preserves_neg_neg_iff.2 hoe⟩,
    fun i => (hgs i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff,
    fun i x => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hgo i _))
      (preservesAt_neg_angleChange (by norm_num) x) ((hgs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt,
    ?_, fun i => by rw [neg_mul_neg]; exact hdet i, fun i y t u θ hy => ?_⟩
  · rw [← hcov]
    congr 1
    exact Set.iUnion_congr fun i => hflip.range_comp (g i)
  · change e y = g i (angleChange (-1) 0 0 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    rw [angleChange_neg_one_one]
    refine hglue i y (-t) u θ (hy.trans ?_)
    rw [Knot.Tube.conj_apply, ← Complex.exp_conj]
    congr 3
    · push_cast
      ring
    · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring

end FloerTheory.SlopeFillings

end
