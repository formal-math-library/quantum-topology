/-
Balls of the 3-sphere around the pole of the stereographic projection, the point at infinity of
Euclidean 3-space.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.Knot.SphereRotation

/-!
# Balls around the point at infinity of the 3-sphere

The 3-sphere is `ℝ³` together with the pole `(0, 0, 0, 1)`, through the inverse stereographic
projection `Knot.stereoInv`.  This file builds balls of the 3-sphere away from a link of `ℝ³`
whose centre is the pole.

* `SingularInstanton.farMap R c`: the map `p ↦ ρ (stereoInv ((p - c) / R))` of `ℝ³` into the
  3-sphere, where `ρ` is the reflection that exchanges the pole and the opposite point.  It sends
  `c` to the pole, and a point `p ≠ c` to the image of the point of `ℝ³` that the inversion in the
  sphere of radius `√R` around the origin makes of `p - c`.
* `SingularInstanton.farBall K R`: for a link `K` of `ℝ³` inside the open ball of radius `R`, the
  ball of the 3-sphere that is the pole together with the points of `ℝ³` of norm at least `R`.
* `SingularInstanton.emptyFarBall R c` and `SingularInstanton.stereoBall`: balls away from the
  empty link, with centre `farMap R c 0` and with centre the point `(0, 0, 0, -1)`.
* `SingularInstanton.HopfBall.toSphere`: a ball of `ℝ³` away from a link, seen in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- The reflection of `ℝ⁴` in the hyperplane `x₃ = 0`.  It exchanges the pole `(0, 0, 0, 1)` of
the stereographic projection and the opposite point `(0, 0, 0, -1)`. -/
def flipPole : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The reflection `flipPole` changes the sign of the last coordinate. -/
theorem flipPole_apply (y : EuclideanSpace ℝ (Fin 4)) :
    flipPole y = !₂[y 0, y 1, y 2, -y 3] := by
  ext i
  fin_cases i <;> simp [flipPole]

/-- The inverse stereographic projection from the point `(0, 0, 0, -1)`: the map
`x ↦ (2x, 1 - ‖x‖²) / (‖x‖² + 1)` of `ℝ³` into the 3-sphere, which sends the origin to the pole
`(0, 0, 0, 1)`. -/
def southInv (x : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv flipPole (Knot.stereoInv x)

/-- The map `southInv` in coordinates. -/
theorem southInv_coe (x : EuclideanSpace ℝ (Fin 3)) :
    (southInv x : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * x 0 / (‖x‖ ^ 2 + 1), 2 * x 1 / (‖x‖ ^ 2 + 1), 2 * x 2 / (‖x‖ ^ 2 + 1),
        (1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 + 1)] := by
  change flipPole (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) = _
  rw [flipPole_apply, Knot.stereoInv_apply]
  ext i
  fin_cases i <;> simp
  ring

/-- The map `southInv` is smooth. -/
theorem contMDiff_southInv : ContMDiff (𝓡 3) (𝓡 3) ∞ southInv := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  exact ((Manifold.contMDiff_sphereEquiv flipPole).of_le le_top).comp Knot.contMDiff_stereoInv

/-- The map `southInv` is injective. -/
theorem southInv_injective : Function.Injective southInv :=
  (Manifold.sphereEquiv flipPole).injective.comp Knot.stereoInv_injective

/-- The differential of `southInv` is injective at every point. -/
theorem mfderiv_southInv_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) southInv x) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have h : southInv = Manifold.sphereEquiv flipPole ∘ Knot.stereoInv := rfl
  rw [h, mfderiv_comp x
    ((Manifold.contMDiff_sphereEquiv (n := 3) flipPole).mdifferentiableAt (by simp))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))]
  exact (Knot.Link.injective_mfderiv_sphereEquiv flipPole _).comp
    (Knot.mfderiv_stereoInv_injective x)

/-- The origin goes to the pole `(0, 0, 0, 1)`. -/
theorem southInv_zero : (southInv 0 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := by
  rw [southInv_coe]
  ext i
  fin_cases i <;> simp

/-- Away from the origin, `southInv` is the inverse stereographic projection after the inversion
in the unit sphere of `ℝ³`. -/
theorem southInv_eq_stereoInv {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    southInv x = Knot.stereoInv ((‖x‖ ^ 2)⁻¹ • x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hy : ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm, mul_pow]
    field_simp
  apply Subtype.ext
  rw [southInv_coe, Knot.stereoInv_apply, hy]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The map `p ↦ southInv ((p - c) / R)` of `ℝ³` into the 3-sphere: the point `c` goes to the
pole `(0, 0, 0, 1)`, and the closed ball of radius `R` around `c` goes onto the closed half of
the 3-sphere around the pole. -/
def farMap (R : ℝ) (c p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  southInv (R⁻¹ • (p - c))

/-- The map `farMap R c` sends `c` to the pole `(0, 0, 0, 1)`. -/
theorem farMap_self (R : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    (farMap R c c : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := by
  rw [farMap, sub_self, smul_zero, southInv_zero]

/-- Away from `c`, the map `farMap R c` is the inverse stereographic projection of the point
`(R / ‖p - c‖²) (p - c)`. -/
theorem farMap_eq_stereoInv {R : ℝ} (hR : R ≠ 0) {c p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ c) :
    farMap R c p = Knot.stereoInv ((R / ‖p - c‖ ^ 2) • (p - c)) := by
  have hpc : p - c ≠ 0 := sub_ne_zero.2 hp
  have hn : ‖p - c‖ ≠ 0 := norm_ne_zero_iff.2 hpc
  rw [farMap, southInv_eq_stereoInv (smul_ne_zero (inv_ne_zero hR) hpc)]
  congr 1
  rw [smul_smul, norm_smul, norm_inv, mul_pow, Real.norm_eq_abs, inv_pow, sq_abs]
  congr 1
  field_simp

/-- The map `farMap R c` is smooth. -/
theorem contMDiff_farMap (R : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (farMap R c) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => R⁻¹ • (p - c) :=
    (contDiff_id.sub contDiff_const).const_smul R⁻¹
  exact contMDiff_southInv.comp h.contMDiff

/-- For `R ≠ 0` the map `farMap R c` is injective. -/
theorem farMap_injective {R : ℝ} (hR : R ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (farMap R c) := by
  intro p q h
  have h1 := southInv_injective h
  have h2 := smul_right_injective (EuclideanSpace ℝ (Fin 3)) (inv_ne_zero hR) h1
  exact sub_left_injective h2

/-- For `R ≠ 0` the differential of `farMap R c` is injective at every point. -/
theorem mfderiv_farMap_injective {R : ℝ} (hR : R ≠ 0) (c p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (farMap R c) p) := by
  have hs : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => R⁻¹ • (p - c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
    ((hasFDerivAt_id p).sub_const c).const_smul R⁻¹
  have h : farMap R c = southInv ∘ fun p : EuclideanSpace ℝ (Fin 3) => R⁻¹ • (p - c) := rfl
  rw [h, mfderiv_comp p (contMDiff_southInv.mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt]
  refine (mfderiv_southInv_injective _).comp ?_
  rw [mfderiv_eq_fderiv, hs.fderiv]
  intro u v e
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (inv_ne_zero hR) e

/-- The last coordinate of a point `farMap R c p`. -/
theorem farMap_apply_three (R : ℝ) (c p : EuclideanSpace ℝ (Fin 3)) :
    (farMap R c p : EuclideanSpace ℝ (Fin 4)) 3 =
      (1 - ‖R⁻¹ • (p - c)‖ ^ 2) / (‖R⁻¹ • (p - c)‖ ^ 2 + 1) := by
  rw [farMap, southInv_coe]
  simp

/-- A point of `ℝ³` of norm less than `R` is not in the image under `farMap R c` of the closed
unit ball around `c`: that image is the pole together with the points of norm at least `R`. -/
theorem farMap_ne_stereoInv {R : ℝ} (hR : 0 < R) {c p x : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p - c‖ ≤ 1) (hx : ‖x‖ < R) : farMap R c p ≠ Knot.stereoInv x := by
  intro e
  have e3 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (y : EuclideanSpace ℝ (Fin 4)) 3) e
  simp only [farMap_apply_three, Knot.stereoInv_apply, Matrix.cons_val] at e3
  have ha : ‖R⁻¹ • (p - c)‖ ^ 2 * R ^ 2 ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    have h : ‖p - c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p - c)]
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    rw [mul_right_comm, inv_mul_cancel₀ hR2, one_mul]
    exact h
  have hb : ‖x‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg x]
  have hab : ‖R⁻¹ • (p - c)‖ ^ 2 * ‖x‖ ^ 2 < 1 := by
    rcases (sq_nonneg ‖R⁻¹ • (p - c)‖).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact one_pos
    · exact (mul_lt_mul_of_pos_left hb h0).trans_le ha
  have h1 : (0 : ℝ) < ‖R⁻¹ • (p - c)‖ ^ 2 + 1 := by positivity
  have h2 : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at e3
  nlinarith

variable {n : ℕ}

/-- A link of `ℝ³` lies inside an open ball around the origin: its components are compact. -/
theorem exists_norm_lt (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ R : ℝ, 0 < R ∧ ∀ i t, ‖K i t‖ < R := by
  choose C hC using fun i => (K.isCompact_range_component i).isBounded.exists_norm_le
  refine ⟨1 + ∑ i, |C i|, by positivity, fun i t => ?_⟩
  have h1 : ‖K i t‖ ≤ C i := hC i _ ⟨t, rfl⟩
  have h2 : |C i| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
  linarith [le_abs_self (C i)]

/-- The ball of the 3-sphere around the pole `(0, 0, 0, 1)`, away from a link `K` of `ℝ³` that
lies inside the open ball of radius `R`: the pole together with the points of `ℝ³` of norm at
least `R`. -/
def farBall (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ) (hR : 0 < R)
    (hK : ∀ i t, ‖K i t‖ < R) : HopfBall K.toSphere where
  toFun := farMap R 0
  contMDiff' := contMDiff_farMap R 0
  mfderiv_injective' p _ := mfderiv_farMap_injective hR.ne' 0 p
  injOn' := (farMap_injective hR.ne' 0).injOn
  apply_ne' p hp j s := farMap_ne_stereoInv hR (by rwa [sub_zero]) (hK j s)

/-- The centre of the ball `farBall K R` is the pole `(0, 0, 0, 1)`. -/
theorem farBall_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ) (hR : 0 < R)
    (hK : ∀ i t, ‖K i t‖ < R) :
    (farBall K R hR hK 0 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 :=
  farMap_self R 0

/-- Away from its centre the ball `farBall K R` is the inverse stereographic projection after the
inversion in the sphere of radius `√R` of `ℝ³`. -/
theorem farBall_apply (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ) (hR : 0 < R)
    (hK : ∀ i t, ‖K i t‖ < R) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    farBall K R hR hK p = Knot.stereoInv ((R / ‖p‖ ^ 2) • p) := by
  have h := farMap_eq_stereoInv hR.ne' (c := 0) hp
  rwa [sub_zero] at h

/-- The circle `U` of the ball `farBall K R` is the round circle of radius `4R` around the origin
in the plane `z = 0` of `ℝ³`. -/
theorem farBall_ballCircle (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) (θ : ℝ) :
    farBall K R hR hK (ballCircle θ) =
      Knot.stereoInv !₂[4 * R * Real.cos θ, 4 * R * Real.sin θ, 0] := by
  have hn : ‖ballCircle θ‖ ^ 2 = 1 / 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ballCircle, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h0 : ballCircle θ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  rw [farBall_apply K R hR hK h0, hn]
  congr 1
  ext i
  fin_cases i <;> simp [ballCircle] <;> ring

/-- On the radius of the meridian disk, the ball `farBall K R` is the ray of the first axis of
`ℝ³`: the point with parameter `s` goes to `(4R / (1 + s), 0, 0)`. -/
theorem farBall_ballDisk (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) {s : ℝ} (hs : 0 ≤ s) :
    farBall K R hR hK (ballDisk (s : ℂ)) = Knot.stereoInv !₂[4 * R / (1 + s), 0, 0] := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have hn : ‖ballDisk (s : ℂ)‖ ^ 2 = (1 + s) ^ 2 / 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ballDisk, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    ring
  have h0 : ballDisk (s : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    have : (1 + s) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    field_simp at hn
    exact this (by linarith)
  rw [farBall_apply K R hR hK h0, hn]
  congr 1
  ext i
  fin_cases i <;> simp [ballDisk]
  field_simp
  norm_num

/-- A ball of the 3-sphere away from the empty link: the half of the 3-sphere around the pole
`(0, 0, 0, 1)`, parametrized so that the point `c` of the unit ball goes to the pole. -/
def emptyFarBall (R : ℝ) (hR : R ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) :
    HopfBall (Knot.trivialLink 0).toSphere where
  toFun := farMap R c
  contMDiff' := contMDiff_farMap R c
  mfderiv_injective' p _ := mfderiv_farMap_injective hR c p
  injOn' := (farMap_injective hR c).injOn
  apply_ne' _ _ j := j.elim0

/-- The ball `emptyFarBall R c` sends `c` to the pole `(0, 0, 0, 1)`. -/
theorem emptyFarBall_self (R : ℝ) (hR : R ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) :
    (emptyFarBall R hR c c : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 :=
  farMap_self R c

/-- The ball `emptyFarBall R c` sends the points other than `c` to points of `ℝ³`. -/
theorem emptyFarBall_apply (R : ℝ) (hR : R ≠ 0) {c p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ c) :
    emptyFarBall R hR c p = Knot.stereoInv ((R / ‖p - c‖ ^ 2) • (p - c)) :=
  farMap_eq_stereoInv hR hp

/-- A ball of the 3-sphere away from the empty link inside `ℝ³`: the unit ball of `ℝ³`, under
the inverse stereographic projection.  Its centre is the point `(0, 0, 0, -1)`. -/
def stereoBall : HopfBall (Knot.trivialLink 0).toSphere where
  toFun := Knot.stereoInv
  contMDiff' := Knot.contMDiff_stereoInv
  mfderiv_injective' p _ := Knot.mfderiv_stereoInv_injective p
  injOn' := Knot.stereoInv_injective.injOn
  apply_ne' _ _ j := j.elim0

/-- The points of the ball `stereoBall`. -/
theorem stereoBall_apply (p : EuclideanSpace ℝ (Fin 3)) : stereoBall p = Knot.stereoInv p := rfl

/-- A ball of `ℝ³` away from a link `K`, seen in the 3-sphere: a ball away from `K` there. -/
def HopfBall.toSphere {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (B : HopfBall K) :
    HopfBall K.toSphere :=
  B.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective

/-- The points of a ball of `ℝ³` seen in the 3-sphere. -/
theorem HopfBall.toSphere_apply {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (B : HopfBall K) (p : EuclideanSpace ℝ (Fin 3)) : B.toSphere p = Knot.stereoInv (B p) := rfl

/-- The square of the distance in `ℝ⁴` from a point `x` of `ℝ³`, seen in the 3-sphere, to the pole
`(0, 0, 0, 1)` is `4 / (‖x‖² + 1)`. -/
theorem norm_stereoInv_sub_pole_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) - EuclideanSpace.single 3 1‖ ^ 2 =
      4 / (‖x‖ ^ 2 + 1) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [Knot.stereoInv_apply, Knot.norm_sq_eq_sum_four]
  simp
  rw [Knot.norm_sq_eq_sum_three] at hpos ⊢
  field_simp
  ring

end SingularInstanton
