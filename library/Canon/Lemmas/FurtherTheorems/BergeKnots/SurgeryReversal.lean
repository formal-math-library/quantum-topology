/-
Surgery maps with the orientations reversed.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold3.SurgeryMap

/-!
# Surgery maps and the reversed orientations

## Main results

* `FurtherTheorems.BergeKnots.isSurgeryMap_reversed`: a surgery map is one for the reversed orientations, the
  conjugate tube and the opposite coefficients.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BergeKnots

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- A surgery map is one for the reversed orientations, the conjugate tube and the opposite
coefficients. -/
theorem isSurgeryMap_reversed (hg : IsSurgeryMap oY T p q oM g) :
    IsSurgeryMap (-oY) T.conj (fun i => -p i) q (-oM) g := by
  obtain ⟨hM, hT, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  have hflip : Function.Surjective fun x : ℝ × ℂ => angleChange (-1) 0 0 1 x :=
    fun x => ⟨(-x.1, x.2), by simp [angleChange_neg_one_one]⟩
  refine ⟨hM, fun i => Knot.Tube.conj_preserves_neg (hT i),
    fun i x => h i (angleChange (-1) 0 0 1 x), r, fun i => -s i, he, hes,
    ⟨-oU, Manifold.Orientation.preserves_neg_neg_iff.2 hoU,
      Manifold.Orientation.preserves_neg_neg_iff.2 hoe⟩,
    fun i => (hhs i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff,
    fun i x => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hho i _))
      (preservesAt_neg_angleChange (by norm_num) x) ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt,
    ?_, fun i => by rw [neg_mul_neg]; exact hdet i, fun i y t u θ hy => ?_,
    fun i j t t' w w' hx => ?_, fun i t => ?_⟩
  · rw [← hcov]
    congr 1
    exact Set.iUnion_congr fun i => hflip.range_comp (h i)
  · change g y = h i (angleChange (-1) 0 0 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    rw [angleChange_neg_one_one]
    refine hglue i y (-t) u θ (hy.trans ?_)
    rw [Knot.Tube.conj_apply, ← Complex.exp_conj]
    congr 3
    · push_cast
      ring
    · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
  · simp only [angleChange_neg_one_one] at hx
    obtain ⟨hij, hw, k, hk⟩ := hinj _ _ _ _ _ _ hx
    exact ⟨hij, hw, -k, by push_cast; linarith⟩
  · simp only [angleChange_neg_one_one]
    exact hcore i (-t)

end FurtherTheorems.BergeKnots

end
