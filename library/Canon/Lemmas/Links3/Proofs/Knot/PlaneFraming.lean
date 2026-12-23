import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Knot.BlackboardFraming
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DrawnGraphUnion
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# Graphs framed parallel to the plane of the diagram, and the blackboard framing of a knot

The graphs in space drawn by sliced diagrams lie along the plane `y = 0`, and they are framed by the
quarter turn of the projected velocity, `Canon.planeFraming`. The official
`Knot.FramedLink.IsBlackboardIn` is a condition on a framed knot and a plane: the field is normal
to the knot and parallel to the plane, of any length and to either side.

## Main results

* `isPlaneFramed_iff_isBlackboardIn`: a graph of closed strands is plane framed exactly when all its
  strands have the blackboard framing with respect to the plane `y = 0`, and the fields have the
  length of the projected velocity and point to its left.
* `isBlackboardIn_iff_exists_isPlaneFramed`: a framed knot has the blackboard framing exactly when
  its curve is the closed strand of a plane framed graph whose field is proportional to its own.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Real

namespace Published3.Links.PlaneFraming

open Canon

universe u v

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The depth of a point, which sliced diagrams forget. -/
private abbrev depth : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ)

/-- The plane `y = 0`, along which sliced diagrams are drawn. -/
def drawingPlane : AffineSubspace ℝ E3 := depth.ker.toAffineSubspace

theorem direction_drawingPlane : drawingPlane.direction = depth.ker :=
  Submodule.toAffineSubspace_direction _

theorem mem_direction_drawingPlane {v : E3} : v ∈ drawingPlane.direction ↔ v 1 = 0 := by
  simp [direction_drawingPlane]

theorem finrank_direction_drawingPlane : finrank ℝ drawingPlane.direction = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker depth
  have hr : depth.range = ⊤ :=
    LinearMap.range_eq_top.2 fun x => ⟨EuclideanSpace.single 1 x, by simp⟩
  rw [hr, finrank_top, finrank_euclideanSpace, Fintype.card_fin, finrank_self] at h
  rw [direction_drawingPlane]
  omega

theorem mem_orthogonal_direction_drawingPlane {v : E3} :
    v ∈ drawingPlane.directionᗮ ↔ v 0 = 0 ∧ v 2 = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h0 := h (EuclideanSpace.single 0 1) (mem_direction_drawingPlane.2 (by simp))
    have h2 := h (EuclideanSpace.single 2 1) (mem_direction_drawingPlane.2 (by simp))
    rw [EuclideanSpace.inner_single_left] at h0 h2
    simpa using And.intro h0 h2
  · rintro ⟨h0, h2⟩ u hu
    rw [mem_direction_drawingPlane] at hu
    simp [PiLp.inner_apply, Fin.sum_univ_three, h0, h2, hu]

/-- A nonzero vector at right angles to `v` and parallel to the plane, where `v` is not at right
angles to the plane, is a multiple of the quarter turn of the projection of `v`. -/
theorem normal_parallel_iff {v f : E3} (hf : f ≠ 0) :
    (v ∉ drawingPlane.directionᗮ ∧ inner ℝ f v = 0 ∧ f ∈ drawingPlane.direction) ↔
      ∃ c : ℝ, c ≠ 0 ∧ f = c • planeFraming v := by
  rw [mem_orthogonal_direction_drawingPlane, mem_direction_drawingPlane, PiLp.inner_apply,
    Fin.sum_univ_three]
  constructor
  · rintro ⟨hv, h, h1⟩
    have hn : 0 < v 0 ^ 2 + v 2 ^ 2 := by
      by_contra hn
      exact hv ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)],
        by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]⟩
    have h' : f 0 * v 0 + f 2 * v 2 = 0 := by simpa [h1, mul_comm] using h
    have e : f = ((f 2 * v 0 - f 0 * v 2) / (v 0 ^ 2 + v 2 ^ 2)) • planeFraming v := by
      ext i
      fin_cases i
      · simp [planeFraming]
        field_simp
        linear_combination v 0 * h'
      · simp [planeFraming, h1]
      · simp [planeFraming]
        field_simp
        linear_combination v 2 * h'
    exact ⟨_, fun h0 => hf (by rw [e, h0, zero_smul]), e⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun ⟨h0, h2⟩ => hf ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [planeFraming, h0, h2]
    · simp [planeFraming]
      ring
    · simp [planeFraming]

/-- The quarter turn is homogeneous. -/
private theorem planeFraming_smul (a : ℝ) (v : E3) :
    planeFraming (a • v) = a • planeFraming v := by
  ext i
  fin_cases i <;> simp [planeFraming]

/-- The quarter turn is at right angles to the vector. -/
private theorem inner_planeFraming (v : E3) : inner ℝ (planeFraming v) v = 0 := by
  simp [planeFraming, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem contDiff_planeFraming : ContDiff ℝ ∞ planeFraming := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.neg
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section Graph

variable (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- The framing vector of a closed strand of a graph in space. -/
def loopField (i : Fin T.numLoops) (t : ℝ) : E3 := (T.loop i t).2

/-- A closed strand of a graph in space as a framed knot of period one. -/
private def loopLink (i : Fin T.numLoops) : SpatialFramedLink :=
  Skein.WritheForm.toSpatial ⟨1, fun _ => T.loop i,
    { smooth := fun _ => T.isFramedLinkBand.smooth i
      periodic := fun _ => T.isFramedLinkBand.periodic i
      injective := fun _ _ s t h =>
        ⟨Subsingleton.elim _ _, (T.isFramedLinkBand.injective i i s t h).2⟩
      independent := fun _ t => T.isFramedLinkBand.independent i t }⟩

/-- A closed strand of a graph in space as a framed knot of period `2π`. -/
def loopKnot (i : Fin T.numLoops) : Knot.FramedLink E3 1 :=
  .ofPeriodOneFramed (loopLink T i) (Equiv.refl (Fin 1))

variable {T} {i : Fin T.numLoops}

theorem loopKnot_apply (t : ℝ) :
    (loopKnot T i).toFun 0 t = T.curve (.inl i) ((2 * π)⁻¹ * t) := rfl

theorem framing_loopKnot (t : ℝ) :
    (loopKnot T i).framing 0 t = loopField T i ((2 * π)⁻¹ * t) := rfl

theorem deriv_loopKnot (t : ℝ) :
    deriv ((loopKnot T i).toFun 0) t = (2 * π)⁻¹ • T.velocity (.inl i) ((2 * π)⁻¹ * t) := by
  have h : T.velocity (.inl i) ((2 * π)⁻¹ * t) = deriv (T.curve (.inl i)) ((2 * π)⁻¹ * t) := by
    show mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve (.inl i)) univ _ (1 : ℝ) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    rfl
  rw [h]
  exact Knot.Link.deriv_curve_comp_const_mul (T.curve (.inl i)) (2 * π)⁻¹ t

/-- A closed strand has the blackboard framing exactly when its field is everywhere a nonzero
multiple of the quarter turn of the projected velocity. -/
theorem isBlackboardIn_loopKnot_iff :
    (loopKnot T i).IsBlackboardIn drawingPlane ↔
      ∀ t, ∃ c : ℝ, c ≠ 0 ∧ loopField T i t = c • planeFraming (T.velocity (.inl i) t) := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hf : ∀ t, (loopKnot T i).framing 0 t ≠ 0 := fun t h =>
    (loopKnot T i).not_tangent' 0 t 0 (by rw [h, zero_smul])
  constructor
  · intro h t
    obtain ⟨h1, h2, h3⟩ := h.2 (2 * π * t)
    obtain ⟨c, hc, e⟩ := (normal_parallel_iff (hf _)).1 ⟨h1, h2, h3⟩
    rw [framing_loopKnot, deriv_loopKnot, inv_mul_cancel_left₀ hp, planeFraming_smul,
      smul_smul] at e
    exact ⟨_, mul_ne_zero hc (inv_ne_zero hp), e⟩
  · refine fun h => ⟨finrank_direction_drawingPlane, fun t => ?_⟩
    obtain ⟨c, hc, e⟩ := h ((2 * π)⁻¹ * t)
    refine (normal_parallel_iff (hf t)).2 ⟨c * (2 * π), mul_ne_zero hc hp, ?_⟩
    rw [framing_loopKnot, deriv_loopKnot, planeFraming_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ hp, mul_one]
    exact e

/-- A graph of closed strands is plane framed exactly when every strand has the blackboard framing
with respect to the plane `y = 0`, by a field that has the length of the projected velocity and
points to its left. -/
theorem isPlaneFramed_iff_isBlackboardIn (hT : T.numEdges = 0) :
    T.IsPlaneFramed ↔ ∀ i, (loopKnot T i).IsBlackboardIn drawingPlane ∧ ∀ t,
      ‖loopField T i t‖ = ‖planeFraming (T.velocity (.inl i) t)‖ ∧
        0 < inner ℝ (planeFraming (T.velocity (.inl i) t)) (loopField T i t) := by
  have hf : ∀ i t, loopField T i t ≠ 0 := fun i t =>
    (T.isFramedLinkBand.independent i t).ne_zero 1
  constructor
  · intro h i
    have e : ∀ t, loopField T i t = planeFraming (T.velocity (.inl i) t) := fun t =>
      h (.inl i) t (mem_univ t)
    refine ⟨isBlackboardIn_loopKnot_iff.2 fun t => ⟨1, one_ne_zero, by rw [one_smul]; exact e t⟩,
      fun t => ⟨congrArg norm (e t), ?_⟩⟩
    rw [← e t]
    exact real_inner_self_pos.2 (hf i t)
  · rintro h (i | i) t -
    · obtain ⟨c, hc, e⟩ := isBlackboardIn_loopKnot_iff.1 (h i).1 t
      obtain ⟨hn, hi⟩ := (h i).2 t
      have hv : 0 < ‖planeFraming (T.velocity (.inl i) t)‖ := by
        rw [← hn]
        exact norm_pos_iff.2 (hf i t)
      rw [e, norm_smul, mul_eq_right₀ hv.ne', Real.norm_eq_abs] at hn
      rw [e, inner_smul_right] at hi
      have hc0 : 0 < c := by
        by_contra hc0
        exact absurd hi (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc0)
          real_inner_self_nonneg))
      rw [abs_of_pos hc0] at hn
      show loopField T i t = _
      rw [e, hn, one_smul]
    · exact (Fin.cast hT i).elim0

end Graph

/-- A framed knot has the blackboard framing with respect to the plane `y = 0` exactly when its
curve is the closed strand of a plane framed graph whose field is everywhere proportional to its
own. -/
theorem isBlackboardIn_iff_exists_isPlaneFramed (K : Knot.FramedLink E3 1) (c : κ) :
    K.IsBlackboardIn drawingPlane ↔
      ∃ (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3) (i : Fin T.numLoops), T.IsPlaneFramed ∧
        (∀ t, (loopKnot T i).toFun 0 t = K.toFun 0 t) ∧
        ∀ t, ∃ a : ℝ, a ≠ 0 ∧ K.framing 0 t = a • (loopKnot T i).framing 0 t := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hf : ∀ t, K.framing 0 t ≠ 0 := fun t h => K.not_tangent' 0 t 0 (by rw [h, zero_smul])
  constructor
  · intro h
    have hl : ∀ t, ∃ a : ℝ, a ≠ 0 ∧ K.framing 0 t = a • planeFraming (deriv (K.toFun 0) t) :=
      fun t => (normal_parallel_iff (hf t)).1 (h.2 t)
    have hd : ∀ t, deriv (K.toPeriodOneFramed.curve (0 : Fin 1)) t =
        (2 * π) • deriv (K.toFun 0) (2 * π * t) :=
      fun t => Knot.Link.deriv_curve_comp_const_mul (K.toFun 0) (2 * π) t
    let F : SpatialFramedLink :=
      { toLink := K.toPeriodOneFramed.toLink
        framing := fun i t => planeFraming (deriv (K.toPeriodOneFramed.curve i) t)
        isFraming := fun i =>
          { smooth := contDiff_planeFraming.comp
              (contDiff_infty_iff_deriv.1 (K.toPeriodOneFramed.smooth i)).2
            periodic := fun t => by
              beta_reduce
              rw [← deriv_comp_add_const]
              exact congrArg (fun γ => planeFraming (deriv γ t))
                (funext (K.toPeriodOneFramed.periodic i))
            ne_smul_deriv := fun t c e => by
              obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
              obtain ⟨a, -, ha⟩ := hl (2 * π * t)
              refine hf (2 * π * t) ?_
              have h0 : planeFraming (deriv (K.toPeriodOneFramed.curve (0 : Fin 1)) t) = 0 := by
                rw [← inner_self_eq_zero (𝕜 := ℝ)]
                nth_rw 2 [e]
                rw [inner_smul_right, inner_planeFraming, mul_zero]
              rw [hd, planeFraming_smul, smul_eq_zero_iff_right hp] at h0
              rw [ha, h0, smul_zero] } }
    refine ⟨(F.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => c).1, (0 : Fin 1),
      F.isPlaneFramed_toRibbonGraph _ fun _ _ => rfl, fun t => ?_, fun t => ?_⟩
    · show K.toFun 0 (2 * π * ((2 * π)⁻¹ * t)) = _
      rw [mul_inv_cancel_left₀ hp]
    · obtain ⟨a, ha, e⟩ := hl t
      refine ⟨a * (2 * π)⁻¹, mul_ne_zero ha (inv_ne_zero hp), ?_⟩
      have h1 : (loopKnot (F.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => c).1
          (0 : Fin 1)).framing 0 t =
          planeFraming (deriv (K.toPeriodOneFramed.curve (0 : Fin 1)) ((2 * π)⁻¹ * t)) := rfl
      rw [h1, hd, mul_inv_cancel_left₀ hp, planeFraming_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ hp, mul_one, e]
  · rintro ⟨T, i, hT, hc, ha⟩
    have hc' : (loopKnot T i).toFun 0 = K.toFun 0 := funext hc
    refine ⟨finrank_direction_drawingPlane, fun t => (normal_parallel_iff (hf t)).2 ?_⟩
    obtain ⟨a, ha, e⟩ := ha t
    refine ⟨a * (2 * π), mul_ne_zero ha hp, ?_⟩
    rw [e, ← hc', deriv_loopKnot, planeFraming_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hp,
      mul_one, framing_loopKnot]
    exact congrArg (a • ·) (hT (.inl i) _ (mem_univ _))

end Published3.Links.PlaneFraming

end
