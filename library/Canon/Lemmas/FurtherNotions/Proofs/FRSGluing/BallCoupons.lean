/-
Coupons in the middle plane of the unit ball.
-/
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BallColumn
import Canon.Lemmas.FurtherNotions.SurfaceGluing.HookDrawing
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Coupons in the middle plane of the ball

The coupons of the two drawings of two bands, read in space: the wide one is a sector, and the small
one is the flat coupon around the centre of the ball, moved with the bending of the axis.

## Main results

* `FurtherNotions.SurfaceGluing.prong_coupon`, `FurtherNotions.SurfaceGluing.hook_coupon`: the two coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Real

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U U' : C}

/-- **The wide coupon is a sector.** -/
theorem prong_coupon (f : 𝟙_ C ⟶ U ⊗ U') :
    columnTurn ∘ unitSquare.domRestrict ((prongDrawing f).plaque (0 : Fin 1)) = sector := by
  funext q
  have h : π * (5 * ((2 + 36 * (q : ℝ × ℝ).1) / 40) - 1) / 3 =
      3 * π / 2 * ((q : ℝ × ℝ).1 - 1 / 2) + π / 2 := by ring
  refine (congrArg columnTurn ((prongDrawing_isGridDrawing f).plaque_eq (0 : Fin 1) q)).trans ?_
  rw [columnTurn_mid, sector_eq]
  simp only [prongBox, h, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, columnRadius]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> ring

/-- The change of height on a square. -/
theorem exists_squareChange : ∃ ρ : unitSquare ≃ₜ unitSquare, ∀ q,
    (ρ q : ℝ × ℝ) = ((q : ℝ × ℝ).1, ((q : ℝ × ℝ).2 + (q : ℝ × ℝ).2 ^ 2) / 2) := by
  have hm : ∀ q ∈ unitSquare, (q.1, (q.2 + q.2 ^ 2) / 2) ∈ unitSquare := fun q hq =>
    ⟨hq.1, by have := hq.2.1; positivity, by have := hq.2.1; have := hq.2.2; dsimp only; nlinarith⟩
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let f : unitSquare → unitSquare := fun q => ⟨_, hm q q.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, y⟩, hq⟩ ⟨⟨x', y'⟩, hq'⟩ h
      have h1 := congrArg (fun q : unitSquare => (q : ℝ × ℝ)) h
      simp only [f, Prod.mk.injEq] at h1
      obtain ⟨rfl, h1⟩ := h1
      have h2 : (y - y') * (1 + y + y') = 0 := by linarith
      have h3 : 0 ≤ y := hq.2.1
      have h4 : 0 ≤ y' := hq'.2.1
      obtain rfl : y = y' := by
        linarith [(mul_eq_zero.1 h2).resolve_right (by linarith)]
      rfl
    · rintro ⟨⟨x, y⟩, hq⟩
      have hc : ContinuousOn (fun t : ℝ => (t + t ^ 2) / 2) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
        (show y ∈ Icc ((0 + 0 ^ 2) / 2 : ℝ) ((1 + 1 ^ 2) / 2) from
          ⟨by norm_num; exact hq.2.1, by norm_num; exact hq.2.2⟩)
      exact ⟨⟨(x, t), hq.1, ht⟩, Subtype.ext (Prod.ext rfl h)⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), fun _ => rfl⟩

/-- **The small coupon is the moved flat coupon.** -/
theorem hook_coupon (h : (U'ᘁ : C) ⟶ U) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ∀ x z, |x| ≤ 1 / 32 → |z| ≤ 1 / 4 → Φ (x, 0, z) =
      (armRadius z * Real.sin (π * x), 0, -(armRadius z * Real.cos (π * x)))) :
    IsSameCoupon (columnTurn ∘ unitSquare.domRestrict ((hookDrawing h).plaque (0 : Fin 1)))
      (Φ ∘ fun q : unitSquare => ((1 / 16 : ℝ) * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
        (1 / 4 : ℝ) * (1 - 2 * (q : ℝ × ℝ).2))) := by
  obtain ⟨ρ, hρ⟩ := exists_squareChange
  refine ⟨ρ, fun q => ?_, fun q => ?_, fun q q' _ _ h => by rwa [hρ, hρ]⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
    have e : (unitSquare.domRestrict ((hookDrawing h).plaque (0 : Fin 1))) (ρ q) = _ :=
      (hookDrawing_isGridDrawing h).plaque_eq (0 : Fin 1) (ρ q)
    rw [Function.comp_apply, Function.comp_apply, e, columnTurn_mid, hΦ _ _
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩), hρ]
    simp only [hookBox]
    have e1 : π * (5 * ((29 / 4 + 3 / 2 * (q : ℝ × ℝ).1) / 40) - 1) / 3 =
        π * (1 / 16 * ((q : ℝ × ℝ).1 - 1 / 2)) := by ring
    have e2 : columnRadius ((10 + 10 * (((q : ℝ × ℝ).2 + (q : ℝ × ℝ).2 ^ 2) / 2)) / 40) =
        armRadius (1 / 4 * (1 - 2 * (q : ℝ × ℝ).2)) := by
      rw [armRadius_eq, columnRadius]
      ring
    rw [e1, e2]
  · obtain ⟨-, h3, h4⟩ := q.2
    rw [hρ]
    dsimp only
    constructor
    · exact ⟨fun h => by nlinarith, fun h => by rw [h]; norm_num⟩
    · exact ⟨fun h => by nlinarith, fun h => by rw [h]; norm_num⟩

end FurtherNotions.SurfaceGluing

end
