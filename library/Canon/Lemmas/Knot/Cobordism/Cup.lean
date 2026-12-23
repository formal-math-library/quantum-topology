/-
The cup: a link cobordism from the round unknot to the empty link.
-/
import Canon.Lemmas.Knot.Cobordism.Cap

/-!
# The cup

The cup is the cap turned upside down: the surface `x₂ = 0`, `x₀² + x₁² = ρ (1 - t)` of
`ℝ³ × ℝ`, where `ρ` is the profile `Knot.capProfile` of the cap.  It is the image of the cap
under the reflection `(x₀, x₁, x₂, t) ↦ (x₀, -x₁, x₂, 1 - t)`, which reverses the time and the
direction of the unit circle, and it is a link cobordism from the round unknot to the empty
link: a disc.

## Main definitions

* `Knot.capFlip`: the reflection `(x₀, x₁, x₂, t) ↦ (x₀, -x₁, x₂, 1 - t)` of `ℝ³ × ℝ`.
* `Knot.cupCobordism`: the cup as a link cobordism from `Knot.unknot` to `Knot.unlink 0`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The reflection `(x₀, x₁, x₂) ↦ (x₀, -x₁, x₂)` of `ℝ³`. -/
def sideReflection : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (2 : ℝ) •
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The reflection `sideReflection` keeps the coordinate of index `0`. -/
theorem sideReflection_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : sideReflection x 0 = x 0 := by
  simp [sideReflection]

/-- The reflection `sideReflection` changes the sign of the coordinate of index `1`. -/
theorem sideReflection_apply_one (x : EuclideanSpace ℝ (Fin 3)) : sideReflection x 1 = -x 1 := by
  simp [sideReflection]
  ring

/-- The reflection `sideReflection` keeps the coordinate of index `2`. -/
theorem sideReflection_apply_two (x : EuclideanSpace ℝ (Fin 3)) : sideReflection x 2 = x 2 := by
  simp [sideReflection]

/-- The reflection `sideReflection` is an involution. -/
theorem sideReflection_sideReflection (x : EuclideanSpace ℝ (Fin 3)) :
    sideReflection (sideReflection x) = x := by
  ext i
  fin_cases i <;>
    simp [sideReflection_apply_zero, sideReflection_apply_one, sideReflection_apply_two]

/-- The linear part of the reflection of `ℝ³ × ℝ`: `(x₀, x₁, x₂, t) ↦ (x₀, -x₁, x₂, -t)`. -/
def capFlipLinear : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  sideReflection.prodMap (-ContinuousLinearMap.id ℝ ℝ)

/-- The map `capFlipLinear` sends `(x, t)` to `(sideReflection x, -t)`. -/
theorem capFlipLinear_apply (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    capFlipLinear w = (sideReflection w.1, -w.2) := rfl

/-- The map `capFlipLinear` is an involution. -/
theorem capFlipLinear_capFlipLinear (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    capFlipLinear (capFlipLinear w) = w := by
  rw [capFlipLinear_apply, capFlipLinear_apply]
  exact Prod.ext (sideReflection_sideReflection _) (neg_neg _)

/-- The reflection `(x₀, x₁, x₂, t) ↦ (x₀, -x₁, x₂, 1 - t)` of `ℝ³ × ℝ`, which turns the cap
upside down. -/
def capFlip : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun p := (sideReflection p.1, 1 - p.2)
  invFun p := (sideReflection p.1, 1 - p.2)
  left_inv p := Prod.ext (sideReflection_sideReflection _) (by simp)
  right_inv p := Prod.ext (sideReflection_sideReflection _) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The map `capFlip` sends `(x, t)` to `(sideReflection x, 1 - t)`. -/
theorem capFlip_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    capFlip p = (sideReflection p.1, 1 - p.2) := rfl

/-- The map `capFlip` is an involution. -/
theorem capFlip_capFlip (p : EuclideanSpace ℝ (Fin 3) × ℝ) : capFlip (capFlip p) = p :=
  capFlip.left_inv p

/-- The map `capFlip` is smooth. -/
theorem contDiff_capFlip : ContDiff ℝ ∞ capFlip := by
  show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (sideReflection p.1, 1 - p.2)
  fun_prop

/-- The derivative of `capFlip` at every point is `capFlipLinear`. -/
theorem fderiv_capFlip (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    fderiv ℝ capFlip p = capFlipLinear := by
  have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => capFlipLinear p + (0, 1))
      capFlipLinear p := capFlipLinear.hasFDerivAt.add_const _
  have he : (capFlip : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) =
      fun p => capFlipLinear p + (0, 1) := by
    funext p
    rw [capFlip_apply, capFlipLinear_apply]
    refine Prod.ext (by simp) ?_
    show 1 - p.2 = -p.2 + 1
    ring
  rw [he]
  exact h.fderiv

/-- The pair of fields of forms that orients the cup: the opposite of the pair of the cap,
carried over by the reflection. -/
def cupCoframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  (-(capCoframe (capFlip p)).1.comp capFlipLinear,
    -(capCoframe (capFlip p)).2.comp capFlipLinear)

/-- The wedge of the pair `cupCoframe` at `capFlip p` on the images of two vectors under
`capFlipLinear` is the wedge of the pair `capCoframe` at `p` on the two vectors. -/
theorem wedge_cupCoframe (p a b : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (cupCoframe (capFlip p)) (capFlipLinear a) (capFlipLinear b) =
      wedge (capCoframe p) a b := by
  simp only [wedge, cupCoframe, capFlip_capFlip, neg_apply,
    ContinuousLinearMap.comp_apply, capFlipLinear_capFlipLinear]
  ring

/-- The points of the cup. -/
theorem mem_image_capFlip_iff (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ capFlip '' capCarrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t) := by
  constructor
  · rintro ⟨p, ⟨h2, hρ⟩, hp⟩
    rw [capFlip_apply] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [sideReflection_apply_zero, sideReflection_apply_one, sideReflection_apply_two]
    refine ⟨h2, ?_⟩
    rw [sub_sub_cancel, ← hρ]
    ring
  · rintro ⟨h2, hρ⟩
    refine ⟨capFlip (x, t), ⟨?_, ?_⟩, capFlip_capFlip _⟩
    · show sideReflection x 2 = 0
      rw [sideReflection_apply_two, h2]
    · show sideReflection x 0 ^ 2 + sideReflection x 1 ^ 2 = capProfile (1 - t)
      rw [sideReflection_apply_zero, sideReflection_apply_one, ← hρ]
      ring

/-- The cup, a link cobordism from the round unknot to the empty link: the cap turned upside
down, the surface `x₂ = 0`, `x₀² + x₁² = ρ (1 - t)`. -/
def cupCobordism : LinkCobordism unknot (unlink 0) where
  carrier := capFlip '' capCarrier
  coframe := cupCoframe
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := exists_isPositiveChart_capCarrier hp
    refine ⟨V, capFlip ∘ φ, hφ.comp_homeomorph capFlip contDiff_capFlip fun q hq => ?_, q, hq,
      rfl⟩
    rw [fderiv_capFlip, wedge_cupCoframe]
    exact hφ.wedge_pos hq
  isCompact' := by
    have h : capFlip '' capCarrier ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        capFlip '' (capCarrier ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      ext p
      constructor
      · rintro ⟨⟨p', hp', rfl⟩, h0, h1⟩
        have h0' : 0 ≤ 1 - p'.2 := h0
        have h1' : 1 - p'.2 ≤ 1 := h1
        exact ⟨p', ⟨hp', by linarith, by linarith⟩, rfl⟩
      · rintro ⟨p', ⟨hp', h0, h1⟩, rfl⟩
        refine ⟨⟨p', hp', rfl⟩, ?_, ?_⟩
        · show 0 ≤ 1 - p'.2
          linarith
        · show 1 - p'.2 ≤ 1
          linarith
    rw [h]
    exact isCompact_capCarrier_inter.image capFlip.continuous
  bottom' := ⟨2 / 5, by norm_num, fun t ht =>
    ⟨fun x => by
      rw [mem_image_capFlip_iff, mem_carrier_unknot_iff, capProfile_of_ge (by linarith), and_comm],
      fun i s => by
      show cupCoframe (unknotCurve s, t) = collarCoframe (deriv unknotCurve s)
      have hne : ¬ (capFlip (unknotCurve s, t)).2 ≤ 27 / 50 := by
        rw [capFlip_apply]
        show ¬ 1 - t ≤ 27 / 50
        linarith
      rw [cupCoframe, capCoframe, if_neg hne, deriv_unknotCurve, collarCoframe_eq,
        collarCoframe_eq]
      refine Prod.ext (ContinuousLinearMap.ext fun w => ?_) (ContinuousLinearMap.ext fun w => ?_)
      · simp only [neg_apply, ContinuousLinearMap.comp_apply,
          capFlipLinear_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply, capFlip_apply]
        simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_three, sideReflection_apply_zero,
          sideReflection_apply_one, unknotCurve]
        ring
      · simp [capFlipLinear_apply]⟩⟩
  top' := ⟨1 / 2, by norm_num, fun t ht =>
    ⟨fun x => ⟨fun hx => by
      have h := ((mem_image_capFlip_iff x t).1 hx).2
      have hneg := capProfile_neg (show 1 - t < 1 / 2 by linarith)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩

end Knot
