/-
Points of the upper half-space as vectors on the hyperboloid.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The vector of a point on the hyperboloid

A point `X` of the metric upper half-space has the vector `sheetVector X` on the upper sheet of the
hyperboloid, and the pairing of two vectors is the hyperbolic cosine of the distance.

## Main results

* `Hyperbolic.UpperHalfSpace.cosh_dist_eq_pairing`: the distance of two points.
* `Hyperbolic.UpperHalfSpace.exists_isometry_sheetVector_eq`: linear maps preserving the pairing
  and the sheet are isometries.
-/

noncomputable section

open Real Set Topology Filter

namespace Hyperbolic.UpperHalfSpace

open _root_.UpperHalfSpace (minkowskiPairing toMinkowski toCoord)

/-- The vector of a point on the upper sheet of the hyperboloid. -/
def sheetVector (X : UpperHalfSpace) : Fin 4 → ℝ := toMinkowski (toCoord.symm X)

/-- The hyperbolic cosine of the distance is the pairing of the vectors. -/
theorem cosh_dist_eq_pairing (X Y : UpperHalfSpace) :
    cosh (dist X Y) = minkowskiPairing (sheetVector X) (sheetVector Y) := by
  rw [sheetVector, sheetVector, ← _root_.UpperHalfSpace.cosh_dist_toCoord]
  simp

/-- The vectors have square one. -/
theorem sheetVector_self (X : UpperHalfSpace) :
    minkowskiPairing (sheetVector X) (sheetVector X) = 1 :=
  _root_.UpperHalfSpace.toMinkowski_self _

/-- The vectors point to the future. -/
theorem sheetVector_zero_pos (X : UpperHalfSpace) : 0 < sheetVector X 0 :=
  _root_.UpperHalfSpace.toMinkowski_zero_pos _

/-- A point is determined by its vector. -/
theorem sheetVector_injective : Function.Injective sheetVector :=
  _root_.UpperHalfSpace.toMinkowski_injective.comp toCoord.symm.injective

/-- Every future vector of square one is the vector of a point. -/
theorem exists_sheetVector_eq {x : Fin 4 → ℝ} (hx : minkowskiPairing x x = 1) (h0 : 0 < x 0) :
    ∃ X, sheetVector X = x := by
  obtain ⟨p, hp⟩ := _root_.UpperHalfSpace.exists_toMinkowski_eq hx h0
  exact ⟨toCoord p, by simpa [sheetVector] using hp⟩

/-- The vector depends continuously on the point. -/
theorem continuous_sheetVector : Continuous sheetVector := by
  have hz : Continuous fun q : UpperHalfSpace => q.z :=
    continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun q : UpperHalfSpace => q.t :=
    continuous_snd.comp continuous_subtype_val
  have hr := Complex.continuous_re.comp hz
  have hi := Complex.continuous_im.comp hz
  have hne : ∀ q : UpperHalfSpace, (2 : ℝ) * q.t ≠ 0 := fun q => by
    have := q.t_pos; positivity
  have hne' : ∀ q : UpperHalfSpace, q.t ≠ 0 := fun q => q.t_pos.ne'
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((((hr.pow 2).add (hi.pow 2)).add (ht.pow 2)).add continuous_const).div
      (continuous_const.mul ht) hne
  · exact hr.div ht hne'
  · exact hi.div ht hne'
  · exact ((((hr.pow 2).add (hi.pow 2)).add (ht.pow 2)).sub continuous_const).div
      (continuous_const.mul ht) hne

/-- A map into hyperbolic space is continuous if its vectors are. -/
theorem continuous_of_continuous_sheetVector {Z : Type*} [TopologicalSpace Z]
    {f : Z → UpperHalfSpace} (h : Continuous fun z => sheetVector (f z)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have hc : Continuous fun w => minkowskiPairing (sheetVector (f w)) (sheetVector (f z)) := by
    simp only [minkowskiPairing]
    fun_prop
  have h1 : Tendsto (fun w => cosh (dist (f w) (f z))) (𝓝 z) (𝓝 1) := by
    simp only [cosh_dist_eq_pairing]
    exact hc.tendsto' z 1 (sheetVector_self _)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun w => ha.trans_le dist_nonneg,
    fun a ha => ?_⟩
  filter_upwards [(tendsto_order.1 h1).2 _ (one_lt_cosh.2 ha.ne')] with w hw
  rw [cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos ha] at hw
  exact hw

/-- **A map of the sheet that preserves the pairing is an isometry.** -/
theorem exists_isometry_sheetVector_eq (L : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hp : ∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y)
    (h0 : ∀ X : UpperHalfSpace, 0 < L (sheetVector X) 0) :
    ∃ G : UpperHalfSpace → UpperHalfSpace, Isometry G ∧
      ∀ X, sheetVector (G X) = L (sheetVector X) := by
  choose G hG using fun X : UpperHalfSpace =>
    exists_sheetVector_eq (by rw [hp, sheetVector_self X]) (h0 X)
  refine ⟨G, Isometry.of_dist_eq fun X Y => ?_, hG⟩
  have : cosh (dist (G X) (G Y)) = cosh (dist X Y) := by
    rw [cosh_dist_eq_pairing, cosh_dist_eq_pairing, hG, hG, hp]
  simpa [abs_of_nonneg dist_nonneg] using
    le_antisymm (cosh_le_cosh.1 this.le) (cosh_le_cosh.1 this.ge)

end Hyperbolic.UpperHalfSpace
