import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.DualTurn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeCoordinates
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The coordinates of a two-handle at a tube

For a tube `T` the point `(a, b)` of the handle coordinates with `a ≠ 0` goes to the point
`T (arg a, conj b)`, and for `1 ≤ ‖a‖` to the time `2 - ‖a‖` of the cylinder.  On the image of the
tube these maps are inverted by the functions `handleCoord` and `toHandle`.

## Main definitions

* `FloerAnalysis.attach T`, `FloerAnalysis.handleCoord T`, `FloerAnalysis.toHandle T`.
-/

open Set Filter Function

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-! ### The cylinder -/

/-! ### The coordinates at the tube -/

/-- The attaching map in handle coordinates, `(a, b) ↦ T (arg a, conj b)`. -/
def attach (q : ℂ × ℂ) : X.carrier := T 0 (Complex.arg q.1, conj q.2)

/-- The handle coordinates `(exp (i t), conj w)` of the point `T (t, w)`. -/
def handleCoord : X.carrier → ℂ × ℂ :=
  T.dualDescend fun p => (Complex.exp (p.1 * Complex.I), conj p.2)

/-- The handle coordinates of a point of the tube. -/
theorem handleCoord_apply (p : ℝ × ℂ) :
    handleCoord T (T 0 p) = (Complex.exp (p.1 * Complex.I), conj p.2) := by
  refine T.dualDescend_apply (fun t w => ?_) p
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The attaching map undoes the handle coordinates. -/
theorem attach_smul_handleCoord {y : X.carrier} (hy : y ∈ range (T 0)) {r : ℝ} (hr : 0 < r) :
    attach T (r • (handleCoord T y).1, (handleCoord T y).2) = y := by
  obtain ⟨⟨t, w⟩, rfl⟩ := hy
  rw [attach, handleCoord_apply, Complex.real_smul, Complex.arg_real_mul _ hr,
    Complex.arg_exp_mul_I, Complex.conj_conj]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, toIocMod Real.two_pi_pos (-Real.pi) t = t + k * (2 * Real.pi) :=
    ⟨-toIocDiv Real.two_pi_pos (-Real.pi) t, by rw [toIocMod]; simp [sub_eq_add_neg]⟩
  rw [hk]
  exact T.apply_add_two_pi_int t k w

/-- The handle coordinates undo the attaching map up to the length of the first coordinate. -/
theorem handleCoord_attach (q : ℂ × ℂ) :
    handleCoord T (attach T q) = (Complex.exp (Complex.arg q.1 * Complex.I), q.2) := by
  rw [attach, handleCoord_apply, Complex.conj_conj]

/-- The attaching map is smooth away from `a = 0`. -/
theorem contMDiffAt_attach {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (attach T) q := by
  obtain ⟨V, A, hV, hqV, -, hA, hk, -⟩ := Complex.exists_contDiffOn_arg_branch hq
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (A p.1, conj p.2)) q :=
    ((hA.contDiffAt (hV.mem_nhds hqV)).comp q contDiffAt_fst).prodMk
      (Complex.conjCLE.contDiff.contDiffAt.comp q contDiffAt_snd)
  refine ((T.contMDiff_self 0).contMDiffAt.comp q hs.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hV.preimage continuous_fst).mem_nhds hqV] with p hp
  obtain ⟨k, hk⟩ := hk p.1 hp
  rw [comp_apply, attach, show A p.1 = Complex.arg p.1 + k * (2 * Real.pi) by linarith]
  exact (T.apply_add_two_pi_int _ k _).symm

end FurtherProofs.DInvariant.FloerAnalysis

end
