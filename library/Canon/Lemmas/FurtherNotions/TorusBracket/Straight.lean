/-
The product of the classes of the straight curves of the torus.
-/
import Canon.Lemmas.Checks.MarkedSurface.TorusPositivity
import Canon.Lemmas.FurtherNotions.Band.TransverseFamily
import Canon.Lemmas.Skein.TorusProductToSum
import Canon.Lemmas.Topology.TorusUntwist

/-!
# The straight curves of the torus

On the torus without marked points let `x_v`, for a pair `v = (p, q)` of coprime integers, be the
class of the curve `ζ ↦ (ζ ^ p, ζ ^ q)` in the skein algebra at `q = 1`, and let `t_v` be the value
of the Chebyshev polynomial `T_n` at `x_u` for `v = n u` with a coprime pair `u`.  The two
products of curves that cross once and twice determine all products:
`t_v t_w = t_(v + w) + t_(v - w)`.

* `FurtherNotions.TorusBracket.straight`: the classes of the straight curves.
* `FurtherNotions.TorusBracket.thr_mul_thr`: the product.
-/

open Set MarkedSurface Skein.TorusProductToSum

namespace FurtherNotions.TorusBracket

/-- The straight curve of the opposite pair is the same curve run backwards. -/
theorem range_zpow_neg (v : ℤ × ℤ) : (range fun ζ : Circle => (ζ ^ (-v).1, ζ ^ (-v).2)) =
    range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2) := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨ζ, rfl⟩ <;> exact ⟨ζ⁻¹, by simp⟩

/-- The class of the curve `ζ ↦ (ζ ^ p, ζ ^ q)` of the torus without marked points in the skein
algebra, for coprime `p` and `q`.  For other pairs it is the class of the image, which is not that
of the multiple curve and not used. -/
noncomputable def straight (v : ℤ × ℤ) : SkeinAlgebra (∅ : Set (Circle × Circle)) :=
  SkeinAlgebra.mk ∅ (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2))

/-- Opposite pairs give the same class. -/
theorem straight_neg (v : ℤ × ℤ) : straight (-v) = straight v :=
  congrArg (SkeinAlgebra.mk ∅) (range_zpow_neg v)

/-- The two coordinate circles and the two diagonals are straight curves. -/
theorem straight_eq :
    straight (1, 0) = SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ∧
      straight (0, 1) = SkeinAlgebra.mk ∅ {q : Circle × Circle | q.1 = 1} ∧
      straight (1, 1) = SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1} ∧
      straight (1, -1) = SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = q.1⁻¹} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold straight <;> congr 1 <;> ext ⟨z, w⟩ <;>
    simp [eq_comm]

/-- The product of the two coordinate circles, which cross once. -/
theorem straight_mul_straight_axes :
    straight (1, 0) * straight (0, 1) = straight (1, 1) + straight (1, -1) := by
  obtain ⟨h1, h2, h3, h4⟩ := straight_eq
  obtain ⟨hK, hm⟩ := isCurveDiagram_union_and_mk isIrreducible_torus_loop.1
    isCurveDiagram_torus_loop_swap (disjoint_empty _) (disjoint_empty _)
    fun p hp => transverse_torusAxes.1 p hp (notMem_empty p)
  rw [h1, h2, h3, h4, ← hm, SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 hK isResolution_torusAxes,
    SkeinAlgebra.mk_eq_of_ambientIsotopic (isResolution_torusAxes.isCurveDiagram_left hK)
      isCurveDiagram_torusAntidiagonal ambientIsotopic_torusAxesSmoothing_one,
    SkeinAlgebra.mk_eq_of_ambientIsotopic (isResolution_torusAxes.isCurveDiagram_right hK)
      isCurveDiagram_torusDiagonal ambientIsotopic_torusAxesSmoothing_neg_one, add_comm]

/-- An automorphism of the torus acts on the classes of the straight curves. -/
theorem exists_ringEquiv_straight {p q r s : ℤ} (h : p * s - q * r = 1) :
    ∃ e : SkeinAlgebra (∅ : Set (Circle × Circle)) ≃+* SkeinAlgebra (∅ : Set (Circle × Circle)),
      ∀ v : ℤ × ℤ, e (straight v) = straight (p * v.1 + r * v.2, q * v.1 + s * v.2) := by
  obtain ⟨A, hA⟩ := Circle.exists_homeomorph_torus_of_det_eq_one p r q s (by linarith)
  have key := SkeinAlgebra.exists_ringEquiv_image A (∅ : Set (Circle × Circle))
  rw [image_empty] at key
  obtain ⟨e, he⟩ := key
  refine ⟨e, fun v => (he _).trans ?_⟩
  unfold straight
  rw [← range_comp]
  congr 2
  funext ζ
  rw [Function.comp_apply, hA]
  simp only [← zpow_mul, ← zpow_add, mul_comm]

/-- **The product of the classes of the torus.**  The elements `t_v` multiply by the rule
`t_v t_w = t_(v + w) + t_(v - w)`. -/
theorem thr_mul_thr (v w : ℤ × ℤ) :
    thr ℤ straight v * thr ℤ straight w = thr ℤ straight (v + w) + thr ℤ straight (v - w) := by
  have h := product_to_sum (R := ℤ) 1 straight (fun p q _ => straight_neg (p, q))
    (fun p q r s h => ?_) (fun p q r s h => ?_) v.1 v.2 w.1 w.2
  · simp only [one_zpow, Units.val_one, one_smul] at h
    exact h
  · obtain ⟨e, he⟩ := exists_ringEquiv_straight h
    have h1 := congrArg e straight_mul_straight_axes
    rw [map_mul, map_add, he, he, he, he] at h1
    simpa [sub_eq_add_neg] using h1
  · obtain ⟨e, he⟩ := exists_ringEquiv_straight h
    have h1 := Checks.MarkedSurface.mk_torusDiagonal_mul_mk_torusAntidiagonal_eq
    rw [← straight_eq.1, ← straight_eq.2.1, ← straight_eq.2.2.1, ← straight_eq.2.2.2] at h1
    have h2 := congrArg e h1
    rw [map_mul, map_sub, map_add, map_pow, map_pow, he, he, he, he, map_ofNat] at h2
    simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, ← sub_eq_add_neg] at h2
    rw [h2]
    simp only [one_zpow, Units.val_one, one_smul]
    ring

end FurtherNotions.TorusBracket
