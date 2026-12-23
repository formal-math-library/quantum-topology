/-
Loops on the concentric tori of a solid torus, carried to the boundary torus.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.TubeScale

/-!
# The radial path of a solid torus

The loops of the slope `(a, b)` on two concentric tori of a solid torus are carried into each
other by the radial path between their base points.

## Main results

* `Knot.Tube.exists_path_transport_radial`
-/

open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The radial path carries the loops of the concentric torus of radius `c` to the loops of the
boundary torus. -/
theorem exists_path_transport_radial (T : Tube L) (i : Fin n) {c : ℝ} (hc : 0 < c)
    {y : L.complement} (hy : (y : M) = T i (0, (c : ℂ))) :
    ∃ δ : Path y (T.basePoint i), ∀ (a b : ℤ) (p : Path y y),
      (∀ s : I, (p s : M) = T i (b * (2 * Real.pi * s),
        (c : ℂ) * Complex.exp (a * (2 * Real.pi * s) * Complex.I))) →
      fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk p)) =
        fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a b)) := by
  have hpos : ∀ r : I, 0 < (1 - (r : ℝ)) * c + r := fun r => by
    rcases eq_or_lt_of_le r.2.1 with h | h
    · rw [← h]; simpa using hc
    · have : 0 ≤ (1 - (r : ℝ)) * c := mul_nonneg (by linarith [r.2.2]) hc.le
      linarith
  let δ : Path y (T.basePoint i) :=
    { toFun := fun r => ⟨T i (0, (((1 - (r : ℝ)) * c + r : ℝ) : ℂ)),
        T.mem_complement i 0 (Complex.ofReal_ne_zero.2 (hpos r).ne')⟩
      continuous_toFun := Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
      source' := Subtype.ext (by simp [hy])
      target' := Subtype.ext (by simp [basePoint]) }
  refine ⟨δ, fun a b p hp => ?_⟩
  let G : C(I × I, L.complement) :=
    ⟨fun x => ⟨T i (b * (2 * Real.pi * x.2), (((1 - (x.1 : ℝ)) * c + x.1 : ℝ) : ℂ) *
        Complex.exp (a * (2 * Real.pi * x.2) * Complex.I)),
      T.mem_complement i _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1).ne')
        (Complex.exp_ne_zero _))⟩,
      Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _⟩
  refine transport_of_freeHomotopy G (fun r => ?_) p (T.torusLoop i a b) δ
    (fun s => Subtype.ext ((hp s).trans ?_)) (fun s => Subtype.ext ?_) fun r => Subtype.ext ?_
  · have h := ((T.scale _ (hpos r).ne').torusLoop i a b).source.trans
      ((T.scale _ (hpos r).ne').torusLoop i a b).target.symm
    exact Subtype.ext (congrArg Subtype.val h :)
  · simp [G]
  · show T i _ = _
    simp [G]
  · simp [G, δ]

end Knot.Tube
