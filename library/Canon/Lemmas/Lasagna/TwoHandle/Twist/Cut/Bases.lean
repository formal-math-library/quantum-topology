/-
The diagrams of the born band and of the finger before the tube is put in.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Tubes

/-!
# The diagrams of the bases of the cut

With the field that turns on the strand and is parallel on the band, the born band is a diagram
to the cable with one more pair and the finger one from the cable to itself.  The cut diagrams
are these with two balls taken out.

## Main results

* `Lasagna.TwistModel.exists_bornBase`, `Lasagna.TwistModel.exists_fingerBase`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-- On a base of the cut the turning and parallel field is nowhere tangent. -/
theorem isTransverse_cutBaseField {B : Slice → ℝ} (hB : IsCutBase B) (hΦ : IsPairChart a Φ)
    (p n : ℤ) : IsTransverse B (cutBaseField Φ p n) :=
  isTransverse_iff.2 fun _ hq =>
    code_cutBaseField_ne_zero hΦ (hB.line_cases hB.contDiff (fun _ => rfl) hq.1)

/-- **The born band is a diagram.** -/
theorem exists_bornBase (hΦ : IsPairChart a Φ) (p n : ℤ) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
      IsPieces T (cutPieces a Φ bornFn (cutBaseField Φ p n)) D :=
  exists_bornDiagram hΦ isSheet_bornFn (contDiff_cutBaseField hΦ p n)
    (isTransverse_cutBaseField isCutBase_bornFn hΦ p n) (fun _ _ => EventuallyEq.rfl)
    fun _ hq hx => cutBaseField_eq_laneVec hΦ hq hx

/-- **The finger is a diagram.** -/
theorem exists_fingerBase (hΦ : IsPairChart a Φ) (p n : ℤ) :
    ∃ G : Diagram (fun _ : Unit => cable T k) (cable T k),
      IsPieces T (cutPieces a Φ fingerFn (cutBaseField Φ p n)) G := by
  have hfn : ∀ q : Slice, windowFun q = 0 → fingerFn =ᶠ[𝓝 q] fun y => y.2 ^ 3 + 1 := fun q hq =>
    (fingerFn_eventuallyEq_edge
      (by rw [bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hq)]; norm_num)).trans
      (Eventually.of_forall fun y => by ring)
  refine exists_cutDiagram hΦ isSheet_fingerFn (contDiff_cutBaseField hΦ p n)
    (isTransverse_cutBaseField isCutBase_fingerFn hΦ p n) hfn fun q hq h0 => ?_
  have hx : q.2 = -1 := by
    rw [(hfn q hq).self_of_nhds] at h0
    have h' : (q.2 + 1) * (q.2 ^ 2 - q.2 + 1) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (q.2 - 1 / 2)]))
  rw [cutBaseField_eq_laneVec hΦ hq (Or.inl hx), hx]

end Lasagna.TwistModel

end
