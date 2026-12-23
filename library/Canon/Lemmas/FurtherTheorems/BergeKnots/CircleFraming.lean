/-
The framing of the unknot by a surface of genus two that carries it.
-/
import Canon.Lemmas.FurtherTheorems.BergeKnots.TrefoilFraming

/-!
# The surface framing of the circle

The circle `Manifold3.TunnelOne.circleKnot`, an unknot, lies on the common surface of the two sides
of the splitting of genus two and is primitive in both.  The framing of the surface is `1`.

## Main results

* `hasLinking_circleKnot`: the surface framing of the circle is `1`.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush FloerLinks.Greene
open scoped Manifold Real

noncomputable section

namespace FurtherTheorems.BergeKnots

open FloerLinks.Greene.SolidTorusBraid FloerLinks.Greene.Sporadic

/-- The circle as a curve of the second side. -/
def outerCircle : C(ℝ, ↥sideTwo) :=
  ⟨fun t => ⟨circleKnot 0 t, (circleKnot_mem t).2⟩,
    (circleKnot.contMDiff 0).continuous.subtype_mk _⟩

/-- The circle as a curve of the first side. -/
def innerCircle : C(ℝ, ↥sideOne) :=
  ⟨fun t => ⟨circleKnot 0 t, (circleKnot_mem t).1⟩,
    (circleKnot.contMDiff 0).continuous.subtype_mk _⟩

/-- The circle closes up after one period. -/
theorem circleKnot_two_pi : circleKnot 0 (2 * π) = circleKnot 0 0 := by
  rw [← circleKnot.periodic 0 0, zero_add]

/-- On the second side the circle winds once around `0` and does not wind around `1`. -/
theorem hasWinding_outerCircle (i : Fin 2) :
    HasWinding (fun t => puncturePhase i (outerMap (outerCircle t))) (1 - i) := by
  have hval := fun t => outerMap_circleKnot t (circleKnot_mem t).2
  refine hasWinding_puncturePhase_of_crossings i (z := outerMap.comp outerCircle) (n := 1)
    (congrArg outerMap (Subtype.ext circleKnot_two_pi)) one_pos (fun t => ?_)
    (e := fun j => if j = 1 then 1 else i) (fun j hj => ?_) ?_
  · refine ⟨1 - Real.cos t / 2, by linarith [Real.cos_le_one t], ?_⟩
    refine (congrArg Complex.im (hval t)).trans ?_
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Nat.cast_one, one_mul]
  · have hre : ((outerMap.comp outerCircle) (j * π / (1 : ℕ)) : ℂ).re =
        (1 - Real.cos (j * π) / 2) * Real.cos (j * π) := by
      refine (congrArg Complex.re (hval _)).trans ?_
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Nat.cast_one, div_one]
    rw [hre, Real.cos_nat_mul_pi]
    have hi : (i : ℝ) = 0 ∧ (i : ℤ) = 0 ∨ (i : ℝ) = 1 ∧ (i : ℤ) = 1 := by fin_cases i <;> simp
    interval_cases j <;> rcases hi with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rw [hi] <;> norm_num [hi']
  · fin_cases i <;> simp [Finset.sum_range_succ]

/-- On the first side the circle winds backwards once around `0` and once around `1`. -/
theorem hasWinding_innerCircle (i : Fin 2) :
    HasWinding (fun t => sidePhase i (innerCircle t)) (-1) := by
  refine hasWinding_puncturePhase_of_crossings i (z := sideOneMap.comp innerCircle) (n := 1)
    (congrArg sideOneMap (Subtype.ext circleKnot_two_pi)) one_pos
    (fun t => ?_) (e := fun j => if j = 1 then 0 else 1) (fun j hj => ?_) ?_
  · obtain ⟨-, h, -⟩ := side_spec
    refine ⟨side, by linarith, ?_⟩
    rw [Nat.cast_one, one_mul]
    rfl
  · have hre : ((sideOneMap.comp innerCircle) (j * π / (1 : ℕ)) : ℂ).re =
        bendReal (1 / 2 + -(side * Real.cos (j * π))) := by
      rw [Nat.cast_one, div_one]
      rfl
    rw [hre, Real.cos_nat_mul_pi]
    obtain ⟨-, h, -⟩ := side_spec
    obtain ⟨-, -, -, b2, b3⟩ := bendReal_spec
    have hi : (0 : ℝ) ≤ i ∧ (i : ℝ) ≤ 1 := by fin_cases i <;> simp
    interval_cases j
    · exact Or.inr ⟨rfl, (b2 _ (by norm_num; linarith)).trans_le hi.1⟩
    · exact Or.inl ⟨rfl, hi.2.trans_lt (b3 _ (by norm_num; linarith))⟩
    · exact Or.inr ⟨rfl, (b2 _ (by norm_num; linarith)).trans_le hi.1⟩
  · simp [Finset.sum_range_succ]

/-- **The surface framing of the circle is `1`.** -/
theorem hasLinking_circleKnot {U : Knot.Tube circleKnot}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube sideOne sideTwo U) :
    HasLinking circleKnot (fun t => U 0 (t, -Complex.I)) 1 := by
  have hper : outerCircle (2 * π) = outerCircle 0 := Subtype.ext circleKnot_two_pi
  have h0 := hasWinding_lineAngle_of_outer hper (hasWinding_outerCircle 0)
  have h1 := hasWinding_roundAngle_of_outer hper (hasWinding_outerCircle 1)
  have h2 := hasWinding_innerCircle 0
  have h3 := hasWinding_innerCircle 1
  simp only [outerCircle, innerCircle, ContinuousMap.coe_mk] at h0 h1 h2 h3
  have h := hasLinking_pushOff_of_windings circleKnot_mem h2 h3 h0 h1 hU hUs
  exact h

end FurtherTheorems.BergeKnots
