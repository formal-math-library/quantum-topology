import Canon.Lemmas.Surface.NormalCurve

/-!
# Reparametrisation of closed curves

Two strictly increasing sequences `t`, `t'` of real numbers which increase by `1` every `m`
steps are matched by a continuous map `φ` of the line with `φ (s + 1) = φ s + 1`: the map which
is affine on every interval `[t j, t (j + 1)]`, onto `[t' j, t' (j + 1)]`.  A closed curve of
period `1` is freely homotopic to its composition with such a map.  This moves the cut times of
one closed curve to those of another (Bonahon–Wong, *Quantum traces*, Proposition 29: two
closed curves which cross the faces of an ideal triangulation in the same order are homotopic).

## Main statements

* `FurtherProofs.DInvariant.Surface.LoopHomotopic.comp_reparam`: a closed curve composed with a
  continuous map `φ` with `φ (s + 1) = φ s + 1` is freely homotopic to the curve. -/

open Set

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

/-- **A reparametrised closed curve is freely homotopic to the curve.**  If the continuous map
`φ` of the line commutes with the translation by `1`, then the closed curve `γ'` of period `1`
composed with `φ` is freely homotopic to `γ'`, by the straight homotopy from `φ` to the
identity. -/
theorem LoopHomotopic.comp_reparam {X : Type*} [TopologicalSpace X] {γ' : ℝ → X}
    (hγ' : Continuous γ') (hp' : Function.Periodic γ' 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ s, φ (s + 1) = φ s + 1) : LoopHomotopic (fun s => γ' (φ s)) γ' := by
  refine ⟨fun p => γ' ((1 - p.1) * φ p.2 + p.1 * p.2), hγ'.comp (by fun_prop), fun s => ?_,
    fun s => ?_, fun u s => ?_⟩
  · simp
  · simp
  · simp only
    rw [hφ1, show (1 - u) * (φ s + 1) + u * (s + 1) = (1 - u) * φ s + u * s + 1 by ring]
    exact hp' _

end FurtherProofs.DInvariant.Surface
