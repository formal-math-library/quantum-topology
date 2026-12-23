/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Kontsevich.QTangle

/-!
# Rescaling a tangle in the vertical direction

The linear map `(x, y, t) ↦ (x, y, b t)` of `ℝ³` with `b > 0` carries a tangle in the box of
height `h` to a tangle in the box of height `b h`, on the same skeleton. The order of the points
over a point of the plane is kept, and so is general position with respect to the projection to
the `(x, t)`-plane.

## Main definitions and results

* `Tangle.tScale`: the linear map `(x, y, t) ↦ (x, y, b t)`.
* `Tangle.scaleT`: the image of a tangle under `tScale b`.
* `Tangle.scaleT_passesOver_iff`, `Tangle.scaleT_isInGeneralPosition`: the crossings and general
  position are kept.
-/

open Function Set
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The linear map `(x, y, t) ↦ (x, y, b t)` of `ℝ³`. -/
noncomputable def tScale (b : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
    (b - 1) • (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))

/-- The coordinates of the image of a point under the vertical rescaling. -/
theorem tScale_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tScale b p = !₂[p 0, p 1, b * p 2] := by
  ext i
  fin_cases i <;> simp [tScale]
  ring

/-- The vertical rescaling keeps the first coordinate. -/
theorem tScale_apply_zero (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : tScale b p 0 = p 0 := by
  rw [tScale_apply]; rfl

/-- The vertical rescaling keeps the coordinate towards the viewer. -/
theorem tScale_apply_one (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : tScale b p 1 = p 1 := by
  rw [tScale_apply]; rfl

/-- The vertical rescaling multiplies the height by `b`. -/
theorem tScale_apply_two (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : tScale b p 2 = b * p 2 := by
  rw [tScale_apply]; rfl

/-- The vertical rescaling by a nonzero factor is injective. -/
theorem tScale_injective {b : ℝ} (hb : b ≠ 0) : Injective (tScale b) := by
  intro p q h
  ext i
  fin_cases i
  · have := congrArg (· 0) h
    simp only [tScale_apply_zero] at this
    exact this
  · have := congrArg (· 1) h
    simp only [tScale_apply_one] at this
    exact this
  · have := congrArg (· 2) h
    simp only [tScale_apply_two] at this
    exact mul_left_cancel₀ hb this

/-- The vertical rescaling carries the box of height `h` into the box of height `b h`. -/
theorem tScale_mem_tangleBoxInterior {b : ℝ} (hb : 0 < b) {w h : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tangleBoxInterior w h) :
    tScale b p ∈ tangleBoxInterior w (b * h) := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨by rwa [tScale_apply_zero], by rwa [tScale_apply_one], ?_⟩
  rw [tScale_apply_two]
  exact ⟨mul_pos hb h2.1, mul_lt_mul_of_pos_left h2.2 hb⟩

/-- The derivative of a curve composed with the vertical rescaling. -/
theorem deriv_tScale_comp (b : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun t => tScale b (f t)) s = tScale b (deriv f s) :=
  ((tScale b).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv

/-- The image of a tangle under `(x, y, t) ↦ (x, y, b t)`, for `b > 0`: a tangle in the box of
height `b` times the height of the given one. -/
noncomputable def scaleT (T : Tangle X) (b : ℝ) (hb : 0 < b) : Tangle X where
  width := T.width
  height := b * T.height
  width_pos := T.width_pos
  height_pos := mul_pos hb T.height_pos
  circ := fun i z => tScale b (T.circ i z)
  arc := fun j s => tScale b (T.arc j s)
  circ_contDiff := fun i => (tScale b).contDiff.comp (T.circ_contDiff i)
  arc_contDiff := fun j => (tScale b).contDiff.comp (T.arc_contDiff j)
  circ_deriv_ne_zero := fun i t h => by
    have hd : DifferentiableAt ℝ (fun t => T.circ i (Circle.exp t)) t :=
      ((T.circ_contDiff i).differentiable (by simp)).differentiableAt
    rw [deriv_tScale_comp b hd] at h
    exact T.circ_deriv_ne_zero i t (tScale_injective hb.ne' (by rw [h, map_zero]))
  arc_deriv_ne_zero := fun j s hs h => by
    have hd : DifferentiableAt ℝ (T.arc j) s :=
      ((T.arc_contDiff j).differentiable (by simp)).differentiableAt
    rw [deriv_tScale_comp b hd] at h
    exact T.arc_deriv_ne_zero j s hs (tScale_injective hb.ne' (by rw [h, map_zero]))
  injective := by
    intro p q h
    apply T.injective
    rcases p with p | p <;> rcases q with q | q <;> exact tScale_injective hb.ne' h
  topX := T.topX
  bottomX := T.bottomX
  topX_strictMono := T.topX_strictMono
  bottomX_strictMono := T.bottomX_strictMono
  topX_mem := T.topX_mem
  bottomX_mem := T.bottomX_mem
  arc_end := fun j e => by
    rw [T.arc_end j e]
    rcases X.ends (j, e) with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, tScale_apply] <;>
      ext i <;> fin_cases i <;> simp
  circ_mem := fun i z => tScale_mem_tangleBoxInterior hb (T.circ_mem i z)
  arc_mem := fun j s hs => tScale_mem_tangleBoxInterior hb (T.arc_mem j s hs)

variable (T : Tangle X) (b : ℝ) (hb : 0 < b)

/-- The points of the rescaled tangle. -/
theorem scaleT_toFun (p : X.Point) : (T.scaleT b hb).toFun p = tScale b (T.toFun p) := by
  rcases p with p | p <;> rfl

/-- The projection of the rescaled tangle is the projection of the tangle, rescaled in the
vertical direction of the plane. -/
theorem scaleT_projection (p : X.Point) :
    (T.scaleT b hb).projection p = ((T.projection p).1, b * (T.projection p).2) := by
  simp only [projection, scaleT_toFun, tScale_apply_zero, tScale_apply_two]

/-- The vertical rescaling does not move a point towards or away from the viewer. -/
theorem scaleT_toFun_one (p : X.Point) : (T.scaleT b hb).toFun p 1 = T.toFun p 1 := by
  rw [scaleT_toFun, tScale_apply_one]

/-- The height of the rescaled tangle. -/
theorem scaleT_height : (T.scaleT b hb).height = b * T.height :=
  rfl

/-- The crossings of the rescaled tangle are those of the tangle. -/
theorem scaleT_passesOver_iff (p q : X.Point) :
    (T.scaleT b hb).PassesOver p q ↔ T.PassesOver p q := by
  unfold PassesOver
  rw [scaleT_projection, scaleT_projection, scaleT_toFun_one, scaleT_toFun_one, Prod.ext_iff,
    Prod.ext_iff]
  simp only [mul_right_inj' hb.ne']

/-- The velocity of an arc of the rescaled tangle. -/
theorem deriv_scaleT_arc (j : Fin X.arcs) (s : ℝ) :
    deriv ((T.scaleT b hb).arc j) s = tScale b (deriv (T.arc j) s) :=
  deriv_tScale_comp b ((T.arc_contDiff j).differentiable (by simp)).differentiableAt

/-- The velocity of a circle of the rescaled tangle. -/
theorem deriv_scaleT_circ (i : Fin X.circles) (t : ℝ) :
    deriv (fun t => (T.scaleT b hb).circ i (Circle.exp t)) t =
      tScale b (deriv (fun t => T.circ i (Circle.exp t)) t) :=
  deriv_tScale_comp b ((T.circ_contDiff i).differentiable (by simp)).differentiableAt

/-- The velocity of the rescaled tangle at a point of the skeleton. -/
theorem scaleT_velocity (p : X.Point) :
    (T.scaleT b hb).velocity p = tScale b (T.velocity p) := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · have hd : DifferentiableAt ℝ (fun t => T.circ i (z * Circle.exp t)) 0 := by
      have h : (fun t => T.circ i (z * Circle.exp t)) =
          (fun t => T.circ i (Circle.exp t)) ∘ fun t => Complex.arg z + t := by
        funext t
        rw [Function.comp_apply, Circle.exp_add, Circle.exp_arg]
      rw [h]
      exact (((T.circ_contDiff i).differentiable (by simp)).differentiableAt).comp 0
        ((differentiableAt_const _).add differentiableAt_id)
    exact deriv_tScale_comp b hd
  · exact deriv_scaleT_arc T b hb j s

/-- A tangle in general position stays in general position under the vertical rescaling. -/
theorem scaleT_isInGeneralPosition (h : T.IsInGeneralPosition) :
    (T.scaleT b hb).IsInGeneralPosition where
  circ_regular i t c hc := by
    rw [deriv_scaleT_circ] at hc
    have h0 := congrArg (· 0) hc
    have h1 := congrArg (· 1) hc
    have h2 := congrArg (· 2) hc
    simp only [PiLp.smul_apply, smul_eq_mul, tScale_apply_zero, tScale_apply_one,
      tScale_apply_two] at h0 h1 h2
    refine h.circ_regular i t c ?_
    ext k
    fin_cases k
    · simpa using h0
    · simpa using h1
    · have hc0 : c ≠ 0 := by
        rintro rfl
        simp at h1
      have : deriv (fun t => T.circ i (Circle.exp t)) t 2 = 0 := by
        have h2' : c * (b * deriv (fun t => T.circ i (Circle.exp t)) t 2) = 0 := by
          simpa using h2.symm
        rcases mul_eq_zero.1 h2' with h | h
        · exact absurd h hc0
        · exact (mul_eq_zero.1 h).resolve_left hb.ne'
      simp [this]
  arc_regular j s hs c hc := by
    rw [deriv_scaleT_arc] at hc
    have h0 := congrArg (· 0) hc
    have h1 := congrArg (· 1) hc
    have h2 := congrArg (· 2) hc
    simp only [PiLp.smul_apply, smul_eq_mul, tScale_apply_zero, tScale_apply_one,
      tScale_apply_two] at h0 h1 h2
    refine h.arc_regular j s hs c ?_
    ext k
    fin_cases k
    · simpa using h0
    · simpa using h1
    · have hc0 : c ≠ 0 := by
        rintro rfl
        simp at h1
      have : deriv (T.arc j) s 2 = 0 := by
        have h2' : c * (b * deriv (T.arc j) s 2) = 0 := by simpa using h2.symm
        rcases mul_eq_zero.1 h2' with h | h
        · exact absurd h hc0
        · exact (mul_eq_zero.1 h).resolve_left hb.ne'
      simp [this]
  transverse p q hpq := by
    rw [scaleT_velocity, scaleT_velocity, tScale_apply_zero, tScale_apply_zero, tScale_apply_two,
      tScale_apply_two]
    intro heq
    refine h.transverse p q ((scaleT_passesOver_iff T b hb p q).1 hpq) ?_
    have : b * (T.velocity p 0 * T.velocity q 2) = b * (T.velocity p 2 * T.velocity q 0) := by
      linear_combination heq
    exact mul_left_cancel₀ hb.ne' this
  no_triple p q r hpq hqr :=
    h.no_triple p q r ((scaleT_passesOver_iff T b hb p q).1 hpq)
      ((scaleT_passesOver_iff T b hb q r).1 hqr)

end Tangle
