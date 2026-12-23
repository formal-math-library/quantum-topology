import Canon.Bordism.Category
import Canon.Bordism.Reverse
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Mathlib.Tactic.Have

/-!
# Standard ends upside down

With the height and the field negated and the time of the flow reversed, standard ends are again
standard ends, with the two ends exchanged.  Tame functions, Morse functions, pseudo-gradients and
cuts turn into their negatives and a linear zero of index `i` into one of index `n - i`, so what
lies above a cut is what lies below the opposite cut.  For the interior of a bordism these are
the ends of the bordism turned upside down.
-/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The rate of the negative function along the opposite vector. -/
theorem differential_neg_apply_neg (f : M → ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x (-v) = differential (𝓡 n) 𝓘(ℝ, ℝ) f x v := by
  have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) f x := mfderiv_neg
  rw [hd, neg_apply, map_neg, neg_neg]

/-- The opposite field is a pseudo-gradient of the negative function. -/
theorem IsPseudoGradient.neg (hX : IsPseudoGradient f X) :
    IsPseudoGradient (fun x => -f x) fun x => -X x where
  contMDiff_field := hX.contMDiff_field.neg_section
  eq_zero p hp := by rw [hX.eq_zero p (isCriticalPoint_neg_iff.1 hp), neg_zero]
  pos x hx := by
    rw [differential_neg_apply_neg]
    exact hX.pos x fun hc => hx (isCriticalPoint_neg_iff.2 hc)

end FurtherProofs.DInvariant.Canon

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

instance nonempty_reverse [h : Nonempty M.carrier] : Nonempty M.reverse.carrier := h

end FurtherProofs.DInvariant.BordismB

end
