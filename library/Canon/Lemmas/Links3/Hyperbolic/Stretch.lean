/-
A homeomorphism of hyperbolic space that stretches the hyperbolic line.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.ManifoldStructure

/-!
# Stretching the hyperbolic line

* `Published3.Hyperbolic.stretch d`: a homeomorphism of the hyperbolic space of dimension `d`, which
  for `d = 1` multiplies the distances by 2 and is no isometry.
* `Published3.Hyperbolic.exists_stretch_comm`, `Published3.Hyperbolic.exists_comm_stretch`: it
  normalises the group of isometries.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- A homeomorphism of hyperbolic space that in dimension one multiplies the distances by 2, and is
the identity in the other dimensions. -/
noncomputable def stretch : (d : ℕ) → Space d ≃ₜ Space d
  | 1 => HalfSpaceModel.heightScale
  | 0 => .refl _
  | _ + 2 => .refl _

/-- On the hyperbolic line, the half line of the heights, squaring the height doubles the
distances. -/
theorem dist_heightScale (x y : HalfSpaceModel 0) :
    dist (HalfSpaceModel.heightScale x) (HalfSpaceModel.heightScale y) = 2 * dist x y := by
  refine Real.cosh_strictMonoOn.injOn dist_nonneg (mul_nonneg two_pos.le dist_nonneg) ?_
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hn : ∀ a b : HalfSpaceModel 0, ‖a.1 - b.1‖ ^ 2 = (a.height - b.height) ^ 2 := by
    intro a b
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  have hh : ∀ a : HalfSpaceModel 0, (HalfSpaceModel.heightScale a).height = a.height ^ 2 :=
    fun a => (sq a.height).symm
  rw [Real.cosh_two_mul, Real.sinh_sq, HalfSpaceModel.cosh_dist, HalfSpaceModel.cosh_dist, hn, hn,
    hh, hh]
  field_simp
  ring

/-- The homeomorphism multiplies all distances by a constant. -/
theorem exists_dist_stretch (d : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : Space d, dist (stretch d x) (stretch d y) = c * dist x y := by
  match d with
  | 1 => exact ⟨2, two_ne_zero, dist_heightScale⟩
  | 0 => exact ⟨1, one_ne_zero, fun x y => (one_mul _).symm⟩
  | _ + 2 => exact ⟨1, one_ne_zero, fun x y => (one_mul _).symm⟩

/-- An isometry may be moved from before the homeomorphism to after it. -/
theorem exists_stretch_comm (d : ℕ) (k : Space d ≃ᵢ Space d) :
    ∃ k' : Space d ≃ᵢ Space d, ∀ x, k' (stretch d x) = stretch d (k x) := by
  obtain ⟨c, -, hc⟩ := exists_dist_stretch d
  refine ⟨⟨(stretch d).symm.toEquiv.trans (k.toEquiv.trans (stretch d).toEquiv),
    Isometry.of_dist_eq fun x y => ?_⟩, fun x => ?_⟩
  · change dist (stretch d (k ((stretch d).symm x))) (stretch d (k ((stretch d).symm y))) = _
    rw [hc, k.dist_eq, ← hc, (stretch d).apply_symm_apply, (stretch d).apply_symm_apply]
  · change stretch d (k ((stretch d).symm (stretch d x))) = _
    rw [(stretch d).symm_apply_apply]

/-- An isometry may be moved from after the homeomorphism to before it. -/
theorem exists_comm_stretch (d : ℕ) (k : Space d ≃ᵢ Space d) :
    ∃ k' : Space d ≃ᵢ Space d, ∀ x, stretch d (k' x) = k (stretch d x) := by
  obtain ⟨c, hc0, hc⟩ := exists_dist_stretch d
  refine ⟨⟨(stretch d).toEquiv.trans (k.toEquiv.trans (stretch d).symm.toEquiv),
    Isometry.of_dist_eq fun x y => mul_left_cancel₀ hc0 ?_⟩, fun x => ?_⟩
  · change c * dist ((stretch d).symm (k (stretch d x))) ((stretch d).symm (k (stretch d y))) = _
    rw [← hc, (stretch d).apply_symm_apply, (stretch d).apply_symm_apply, k.dist_eq, hc]
  · exact (stretch d).apply_symm_apply _

end Published3.Hyperbolic
