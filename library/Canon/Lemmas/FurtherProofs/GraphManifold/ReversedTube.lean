/-
Surgery along the tube of a reversed link.
-/
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Manifold3.OrientedSurgery

/-!
# Surgery on a reversed link

The tube of a link run backwards is one of the reversed link, and it gives the same surgeries.

## Main results

* `GraphManifold.isOrientedDehnSurgery_rev`
-/

open scoped Manifold ContDiff
open Manifold3

noncomputable section

namespace FurtherProofs.GraphManifold

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **Reversed links** have the same surgeries. -/
theorem isOrientedDehnSurgery_rev (h : IsOrientedDehnSurgery oY T p q oM) :
    IsOrientedDehnSurgery oY T.rev p q oM := by
  obtain ⟨hM, hT, hs⟩ := h
  have hL : L.reverse.complement = L.complement := TopologicalSpace.Opens.ext
    (congrArg compl L.carrier_reverse)
  suffices ∀ U : TopologicalSpace.Opens Y, U = L.complement →
      ∃ (e : U → M) (h : Fin n → ℝ × ℂ → M) (r s : Fin n → ℤ),
        Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
        (∃ oU : Manifold.Orientation (𝓡 3) U, oU.Preserves oY Subtype.val ∧ oU.Preserves oM e) ∧
        (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i)) ∧
        (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
          oM (h i)) ∧
        (Set.range e ∪ ⋃ i, Set.range (h i)) = Set.univ ∧
        (∀ i, s i * p i - q i * r i = 1) ∧
        ∀ (i : Fin n) (y : U) (t u θ : ℝ),
          (y : Y) = T.rev i ((q i : ℝ) * θ + (s i : ℝ) * t,
            Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
          e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from
    ⟨hM, fun i => Knot.Tube.rev_preserves (hT i), this _ hL⟩
  rintro _ rfl
  obtain ⟨e, g, r, s, he, hes, ho, hgs, hgo, hcov, hdet, hglue⟩ := hs
  have hturn : Function.Surjective fun x : ℝ × ℂ => angleChange (-1) 0 0 (-1) x := fun x =>
    ⟨_, angleChange_neg_one_neg_one_involutive x⟩
  refine ⟨e, fun i x => g i (angleChange (-1) 0 0 (-1) x), r, s, he, hes, ho,
    fun i => (hgs i).comp (angleChange (-1) 0 0 (-1)).contDiff.contMDiff,
    fun i x => Manifold.Orientation.PreservesAt.comp (hgo i _)
      (preservesAt_angleChange (by norm_num) x) ((hgs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt,
    ?_, hdet, fun i y t u θ hy => ?_⟩
  · rw [← hcov]
    congr 1
    exact Set.iUnion_congr fun i => hturn.range_comp (g i)
  · change e y = g i (angleChange (-1) 0 0 (-1) (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    rw [angleChange_neg_one_neg_one, ← Complex.exp_conj]
    have h := hglue i y (-t) u (-θ) (hy.trans ?_)
    · rw [h]
      congr 3
      simp
    · rw [Knot.Tube.rev_apply, ← Complex.exp_conj]
      congr 3
      · ring
      · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring

end FurtherProofs.GraphManifold

end
