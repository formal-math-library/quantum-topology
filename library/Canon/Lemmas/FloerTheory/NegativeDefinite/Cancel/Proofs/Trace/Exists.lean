/-
The trace of a knot with any twist of its tube.
-/
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Twist
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.NegativeDefiniteFilling.OneTwo

/-!
# Traces of the twists of a tube

For every twist of a tube of a knot the surgery on the framed knot has a trace with a height of
one critical point, of index two, and the lines of a field of it.

## Main results

* `FloerTheory.NegativeDefinite.Trace.exists_trace`: the trace.
* `FloerTheory.NegativeDefinite.Trace.IsTraceFlow.hasTwoHandles`: it is made of one two-handle.
-/

open scoped Manifold ContDiff
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace FloerTheory.NegativeDefinite.Trace

variable {N N' : BordismB.ClosedOrientedManifold 3}

/-- The trace is made of one two-handle. -/
theorem IsTraceFlow.hasTwoHandles {τ : Circle × ℂ → N.carrier} {ψ : N.carrier → N'.carrier}
    {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V} {δ : ℝ}
    {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
    {e : ℂ × ℂ → V.carrier} {r : ℝ} (h : IsTraceFlow τ ψ V F δ Z L e r) :
    FloerAnalysis.HasTwoHandles V 1 := by
  refine ⟨F, fun x hx => ((h.isCriticalPoint_iff x).1 hx).symm ▸ h.morseIndexB_center, ?_⟩
  rw [show {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} = {e 0} from
    Set.ext h.isCriticalPoint_iff]
  exact Set.ncard_singleton _

/-- In terms of the tube: off the ascending disc the coordinates lie on the lines over it. -/
theorem IsTraceFlow.coord_eq_line_tube {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
    {ψ : N.carrier → N'.carrier} {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V}
    {δ : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
    {e : ℂ × ℂ → V.carrier} {r : ℝ} (h : IsTraceFlow (T.circleTube 0) ψ V F δ Z L e r)
    {p : ℂ × ℂ} (hp : p ∈ Metric.ball 0 r) (hp0 : p.1 ≠ 0) :
    e p = L (1 / 2 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, T 0 (Complex.arg p.1, (‖p.1‖ : ℂ) * p.2)) := by
  refine (h.coord_eq_line p hp hp0).trans (congrArg (fun y => L (_, y)) ?_)
  have ha : Complex.arg (Canon.circleDir p.1 : ℂ) = Complex.arg p.1 := by
    rw [Canon.circleDir_coe hp0, ← Complex.ofReal_inv,
      Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 hp0))]
  exact congrArg (fun a => T 0 (a, (‖p.1‖ : ℂ) * p.2)) ha

/-- **Every twist of a tube has a trace with such a flow.** -/
theorem exists_trace {K : Knot.Link (𝓡 3) N.carrier 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation N.orientation) (n : ℤ) :
    ∃ (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier) (V : BordismB N N')
      (F : BordismB.AdaptedMorseFunction V) (δ : ℝ) (Z : V.carrier → EuclideanSpace ℝ (Fin 4))
      (L : ℝ × N.carrier → V.carrier) (e : ℂ × ℂ → V.carrier) (r : ℝ),
      Manifold3.IsOrientedDehnSurgery N.orientation (twist T n) (fun _ => 0) (fun _ => 1)
        N'.orientation ∧
      IsTraceFlow ((twist T n).circleTube 0) ψ V F δ Z L e r := by
  have : Nonempty N.carrier := ⟨K 0 0⟩
  obtain ⟨N', hN'⟩ := Manifold3.exists_closed_isOrientedDehnSurgery N (twist T n)
    (preservesOrientation_twist hT n) (p := fun _ => 0) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨σ, ψ, g⟩ := Manifold3.isFramedSurgery_of_isOrientedDehnSurgery (twist T n) hN'
  rw [show (twist T n).circleTube = fun _ : Fin 1 => (twist T n).circleTube 0 from
    funext fun i => by rw [Subsingleton.elim i 0]] at g
  obtain ⟨V, -, δ, F, Z, L, e, r, -, h⟩ := exists_isTraceFlow g
  exact ⟨N', ψ, V, F, δ, Z, L, e, r, hN', h⟩

end FloerTheory.NegativeDefinite.Trace

end
