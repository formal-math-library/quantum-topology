/-
The holonomy under changes of the parameter, common motions and homotheties of the feet.
-/
import Canon.Lemmas.Jacobi.Strands.Symmetry.Weight
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Affine invariance of the holonomy

The holonomy of a segment of feet does not change when the parameter is changed affinely and
increasingly, when all the lines move along with one more motion, and when the feet are scaled.

## Main definitions

* `Jacobi.Strands.IsAffineMove`: the three changes at once.

## Main results

* `Jacobi.Strands.IsAffineMove.holonomy_eq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands

open SlopeSystem (SlopeMap)

variable {n t s : ℕ}

/-- The segment `μ ↦ p' + μ v'` is the segment `λ ↦ p + λ v` at `λ = c₀ + d μ`, moved along by
`c + λ w` and scaled by `r`. -/
structure IsAffineMove (p v p' v' : Feet n) (r d c₀ : ℝ) (c w : Fin 2 → ℝ) : Prop where
  scale_pos : 0 < r
  rate_pos : 0 < d
  feet : ∀ i j, p' i j = r * (p i j + c₀ * v i j + (c j + c₀ * w j))
  velocity : ∀ i j, v' i j = r * d * (v i j + w j)

/-- A vector of the horizontal plane as one of space. -/
def horizontal (c : Fin 2 → ℝ) : Fin 3 → ℝ := ![c 0, c 1, 0]

namespace IsAffineMove

variable {p v p' v' : Feet n} {r d c₀ : ℝ} {c w : Fin 2 → ℝ}
  (h : IsAffineMove p v p' v' r d c₀ c w) {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)}

/-- The factors of the coordinates. -/
def factor (r d : ℝ) (root : Fin s) : HalfEdge (Fin t) (Fin s) → ℝ :=
  fun a => if a = Sum.inr root then d⁻¹ else r

/-- The motion of the trivalent vertices. -/
def moveVector (v : Fin 3 → ℝ) : HalfEdge (Fin t) (Fin s) → ℝ :=
  Sum.elim (fun a => v a.2) 0

theorem proj_moveVector (root : Fin s) (v : Fin 3 → ℝ) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr root))
      (moveVector v) = 0 := rfl

/-- The change of the configurations. -/
def coordMap (hr : r ≠ 0) (hd : d ≠ 0) (c₀ : ℝ) (c w : Fin 2 → ℝ) (root : Fin s) :
    Coord t s ≃ᵃ[ℝ] Coord t s :=
  ((LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfNeZero ℝ ℝ (factor (t := t) r d root a)
      (by unfold factor; split <;> simp [hr, hd])).trans
    (LinearEquiv.transvection
      (f := LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr root))
      (v := moveVector fun i => r * d * horizontal w i) (proj_moveVector root _))).toAffineEquiv.trans
  (AffineEquiv.constVAdd ℝ (Coord t s)
    (moveVector (fun i => r * horizontal c i) -
      (c₀ / d) • (Pi.single (Sum.inr root) 1 : Coord t s)))

include h in
theorem coordMap_inl (x : Coord t s) (a : Fin t) (i : Fin 3) :
    coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x (Sum.inl (a, i)) =
      r * (x (Sum.inl (a, i)) + horizontal c i + x (Sum.inr root) * horizontal w i) := by
  have hd := h.rate_pos.ne'
  simp [coordMap, moveVector, factor, LinearMap.transvection.apply]
  field_simp
  ring

include h in
theorem coordMap_root (x : Coord t s) :
    coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x (Sum.inr root) =
      (x (Sum.inr root) - c₀) / d := by
  simp [coordMap, moveVector, factor, LinearMap.transvection.apply]
  ring

include h in
theorem coordMap_leg (x : Coord t s) {l : Fin s} (hl : l ≠ root) :
    coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x (Sum.inr l) = r * x (Sum.inr l) := by
  simp [coordMap, moveVector, factor, LinearMap.transvection.apply, hl]

include h in
theorem height_coordMap (x : Coord t s) (l : Fin s) :
    height root l (coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x) =
      r * height root l x := by
  rcases eq_or_ne l root with rfl | hl
  · simp [height]
  · simp [height, hl, coordinate, h.coordMap_leg x hl]

include h in
theorem pointMap_coordMap (x : Coord t s) (a : Fin t ⊕ Fin s) (i : Fin 3) :
    pointMap p' v' col root a i (coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x) =
      r * (pointMap p v col root a i x + (horizontal c i + x (Sum.inr root) * horizontal w i)) := by
  have hd := h.rate_pos.ne'
  rcases a with a | l
  · simp [pointMap, coordinate, h.coordMap_inl, add_assoc]
  · fin_cases i <;>
      simp [pointMap, coordinate, horizontal, h.feet, h.velocity, h.coordMap_root,
        h.height_coordMap] <;>
      field_simp <;> ring

include h in
theorem edgeMap_coordMap (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p' v' col root D b i (coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x) =
      r * edgeMap p v col root D b i x := by
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, h.pointMap_coordMap]
  ring

include h in
theorem den_coordMap (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system p' v' col root D).den b (coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x) =
      r * (system p v col root D).den b x :=
  h.edgeMap_coordMap x _ _

/-- The change of configurations keeps the slopes. -/
def slopeMap : SlopeMap (system p v col root D) (system p' v' col root D) where
  map := coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root
  slopeMap := LinearEquiv.refl ℝ _
  regular_map x := forall_congr' fun b => by
    rw [h.den_coordMap, mul_ne_zero_iff]
    exact and_iff_right h.scale_pos.ne'
  slope_map x _ := funext fun b => by
    simp only [SlopeSystem.slope, LinearEquiv.refl_apply, h.den_coordMap]
    rw [show (system p' v' col root D).num b (coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x)
      = r * (system p v col root D).num b x from h.edgeMap_coordMap x _ _,
      mul_div_mul_left _ _ h.scale_pos.ne']

theorem detMap_pos : 0 < (h.slopeMap (col := col) (root := root) (D := D)).detMap := by
  have hf : ∀ a, 0 < factor (t := t) r d root a := fun a => by
    unfold factor
    split
    exacts [inv_pos.2 h.rate_pos, h.scale_pos]
  have e : (LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfNeZero ℝ ℝ
      (factor (t := t) r d root a) (hf a).ne' : Coord t s →ₗ[ℝ] Coord t s) =
      Matrix.toLin' (Matrix.diagonal (factor (t := t) r d root)) :=
    LinearMap.ext fun x => funext fun a => by
      simp [Matrix.mulVec_diagonal]
  change 0 < LinearMap.det
    (((LinearEquiv.transvection
      (f := LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr root))
      (v := moveVector fun i => r * d * horizontal w i) (proj_moveVector root _) : Coord t s ≃ₗ[ℝ] Coord t s) :
        Coord t s →ₗ[ℝ] Coord t s) ∘ₗ
      (LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfNeZero ℝ ℝ
        (factor (t := t) r d root a) (hf a).ne' : Coord t s →ₗ[ℝ] Coord t s))
  rw [LinearMap.det_comp, e, LinearMap.det_toLin', Matrix.det_diagonal,
    LinearEquiv.transvection.coe_toLinearMap, LinearMap.transvection.det]
  simp only [moveVector, LinearMap.proj_apply, Sum.elim_inr, Pi.zero_apply, add_zero, one_mul]
  exact Finset.prod_pos fun a _ => hf a

include h in
theorem indicator_weightDensity_eq (u : Coord t s) :
    (admissibleSlopes p' v' col root D univ).indicator (weightDensity p' v' col root D) u =
      (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u := by
  have e := indicator_weightDensity_map (h.slopeMap (col := col) (root := root) (D := D))
    (κ := 1) (fun x _ => ?_) (fun _ => rfl) (fun x _ => ?_) u
  · rw [Real.sign_of_pos h.detMap_pos] at e
    simpa [SlopeMap.detSlope, slopeMap] using e
  · rw [one_mul, denSignProduct, denSignProduct]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [show (h.slopeMap (col := col) (root := root) (D := D)).map x =
      coordMap h.scale_pos.ne' h.rate_pos.ne' c₀ c w root x from rfl, h.den_coordMap,
      SlopeSystem.sign_mul_eq, Real.sign_of_pos h.scale_pos, one_mul]
  · simp only [Ordered, slopeMap, h.height_coordMap, mul_lt_mul_iff_right₀ h.scale_pos]

include h in
theorem parameter_eq {u : Coord t s} (hu : (system p v col root D).Generic u) :
    d * (system p' v' col root D).solve u (Sum.inr root) + c₀ =
      (system p v col root D).solve u (Sum.inr root) := by
  have e := (h.slopeMap (col := col) (root := root) (D := D)).solve_eq hu
  simp only [slopeMap, LinearEquiv.refl_apply] at e
  rw [e, h.coordMap_root]
  field_simp [h.rate_pos.ne']
  ring

include h in
/-- **Affine invariance.** -/
theorem holonomy_eq (a b : ℝ) :
    holonomy p v (c₀ + d * a) (c₀ + d * b) = holonomy p' v' a b := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_holonomy, component_holonomy]
  refine map_holonomyTerm id Function.injective_id (fun _ => rfl) (fun _ => 1)
    (AlgHom.id ℝ _) (fun P hP => absurd ⟨P, rfl⟩ hP) (fun P => (one_smul ℝ _).symm)
    (fun L => ?_) k
  have e := iterated_map (isDensityFamily_piece p' v') (isDensityFamily_piece p v) id
    (fun P => MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _) (fun _ => 1)
    (fun P u => (h.indicator_weightDensity_eq u).symm.trans (one_mul _).symm)
    h.rate_pos (c₀ := c₀) (fun P u hu => ?_) L a b
  · simpa [add_comm] using e
  · have hu' : pieceDensity p v P u ≠ 0 := by
      rwa [pieceDensity, ← h.indicator_weightDensity_eq]
    exact (h.parameter_eq (mem_admissibleSlopes_univ.1 (mem_of_indicator_ne_zero hu')).1).symm

end IsAffineMove

end Jacobi.Strands

end
