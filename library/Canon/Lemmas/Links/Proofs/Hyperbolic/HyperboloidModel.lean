import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace
import Canon.Published.Hyperbolic.HyperboloidModel

/-!
# Hyperboloid coordinates: the two definitions agree

A metric space is hyperbolic `n`-space when it is isometric to the upper sheet of the hyperboloid in
`ℝⁿ⁺¹`. `Published.Hyperbolic.IsHyperboloidCoordinates` describes the isometry by all `n + 1`
coordinates of a point, and `Hyperbolic.HyperboloidCoord.IsModel` by the vector of the space
coordinates, which determines the time coordinate. This vector may lie in any real inner product
space `E`, so that the second notion also covers hyperbolic spaces of infinite dimension.

## Main results

* `Published.Links.HyperboloidModel.isModel_iff`: for `E` of dimension `n` the two notions agree.
* `Published.Links.HyperboloidModel.isHyperboloidCoordinates_iff`: the same for given coordinates in
  `ℝⁿ⁺¹`.
-/

noncomputable section

open Hyperbolic.HyperboloidCoord Published.Hyperbolic Hyperboloid
open scoped RealInnerProductSpace

namespace Published.Links.HyperboloidModel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The vector of `ℝⁿ⁺¹` with given space coordinates that lies on the upper sheet of the
hyperboloid. -/
def sheetVector (v : E) : Fin (n + 1) → ℝ :=
  Fin.cons (time v) fun i => e v i

/-- The Minkowski form of two vectors of the upper sheet in terms of their space coordinates. -/
theorem minkowskiForm_sheetVector (v w : E) :
    minkowskiForm (sheetVector e v) (sheetVector e w) = -(time v * time w - ⟪v, w⟫) := by
  rw [← e.inner_map_map, PiLp.inner_apply]
  simp only [minkowskiForm, sheetVector, Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply,
    conj_trivial, mul_comm (e w _)]
  ring

/-- The vector `sheetVector` lies on the upper sheet. -/
theorem sheetVector_mem (v : E) : sheetVector e v ∈ upperSheet n := by
  refine ⟨?_, time_pos v⟩
  rw [minkowskiForm_sheetVector, real_inner_self_eq_norm_sq, ← sq, time_sq]
  ring

/-- Every vector of the upper sheet is the vector of its space coordinates. -/
theorem sheetVector_symm_tail {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) :
    sheetVector e (e.symm (WithLp.toLp 2 (Fin.tail x))) = x := by
  obtain ⟨h1, h0⟩ := hx
  have ht : time (e.symm (WithLp.toLp 2 (Fin.tail x))) = x 0 := by
    rw [time, e.symm.norm_map, EuclideanSpace.real_norm_sq_eq,
      Real.sqrt_eq_iff_mul_self_eq_of_pos h0]
    simp only [minkowskiForm] at h1
    simp only [Fin.tail, sq]
    linarith
  rw [sheetVector, ht, e.apply_symm_apply]
  exact Fin.cons_self_tail x

/-- The space coordinates determine a vector of the upper sheet. -/
theorem sheetVector_injective : Function.Injective (sheetVector e) := fun v w h =>
  e.injective (PiLp.ext fun i => by simpa [sheetVector] using congrFun h i.succ)

variable {X : Type*} [MetricSpace X]

/-- **The two notions of hyperboloid coordinates agree.** Let `c` be a map from a metric space to a
real inner product space of dimension `n`, identified with `ℝⁿ` by a linear isometry `e`. Then `c`
satisfies `Hyperbolic.HyperboloidCoord.IsModel` exactly when the vectors of the upper sheet with the
space coordinates `c` satisfy `Published.Hyperbolic.IsHyperboloidCoordinates`. -/
theorem isModel_iff (c : X → E) :
    IsModel c ↔ IsHyperboloidCoordinates fun p => sheetVector e (c p) := by
  constructor
  · intro hm
    have hi : Isometry fun p => HyperboloidModel.mk (sheetVector e (c p)) (sheetVector_mem e _) :=
      Isometry.of_dist_eq fun p q => by
        refine Real.cosh_injOn dist_nonneg dist_nonneg ?_
        rw [HyperboloidModel.cosh_dist, HyperboloidModel.coord_mk, HyperboloidModel.coord_mk,
          minkowskiForm_sheetVector, neg_neg, hm.cosh_dist]
    refine ⟨⟨Equiv.ofBijective _ ⟨hi.injective, fun y => ?_⟩, hi⟩, fun _ => rfl⟩
    obtain ⟨p, hp⟩ := hm.surjective (e.symm (WithLp.toLp 2 (Fin.tail y.coord)))
    exact ⟨p, HyperboloidModel.ext
      ((congrArg (sheetVector e) hp).trans (sheetVector_symm_tail e y.coord_mem))⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun p q => ?_, fun v => ?_⟩
    · rw [← f.dist_eq, HyperboloidModel.cosh_dist, ← hf, ← hf, minkowskiForm_sheetVector, neg_neg]
    · refine ⟨f.symm (.mk _ (sheetVector_mem e v)), sheetVector_injective e ((hf _).trans ?_)⟩
      rw [f.apply_symm_apply, HyperboloidModel.coord_mk]

/-- A map from a metric space to `ℝⁿ⁺¹` satisfies `Published.Hyperbolic.IsHyperboloidCoordinates`
exactly when its values lie on the upper sheet and its space coordinates satisfy
`Hyperbolic.HyperboloidCoord.IsModel`. -/
theorem isHyperboloidCoordinates_iff (x : X → Fin (n + 1) → ℝ) :
    IsHyperboloidCoordinates x ↔ (∀ p, x p ∈ upperSheet n) ∧
      IsModel fun p => (WithLp.toLp 2 (Fin.tail (x p)) : EuclideanSpace ℝ (Fin n)) := by
  have key (h : ∀ p, x p ∈ upperSheet n) : x = fun p =>
      sheetVector (LinearIsometryEquiv.refl ℝ _) (WithLp.toLp 2 (Fin.tail (x p))) :=
    funext fun p => (sheetVector_symm_tail (LinearIsometryEquiv.refl ℝ _) (h p)).symm
  rw [isModel_iff (LinearIsometryEquiv.refl ℝ _)]
  constructor
  · intro hx
    have h (p) : x p ∈ upperSheet n := by
      obtain ⟨f, hf⟩ := hx
      exact hf p ▸ (f p).coord_mem
    exact ⟨h, key h ▸ hx⟩
  · rintro ⟨h, hx⟩
    rwa [key h]

end Published.Links.HyperboloidModel
