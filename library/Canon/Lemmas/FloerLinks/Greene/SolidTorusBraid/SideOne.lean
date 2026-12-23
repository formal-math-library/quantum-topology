/-
Loops of the surface of genus two on the side of the tube with the tunnel.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOneModel
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators

/-!
# Loops of the surface on the side of the tube with the tunnel

A seam path runs on the surface from the middle of the tunnel back to it, from the meridian angle
`-seamAngle` to `seamAngle + 2π n`; the straight homotopy in the first two coordinates forgets its
turns along the core, so its class is `b (a b) ^ n`.

## Main results

* `sideOneHom_bijective`: the loops at the middle of the tunnel are read in the free group.
* `sideOneHom_seamLoop`: the class of a seam path.
* `isPrimitiveCurve_sideOne`: a knot running along a seam path is primitive in `sideOne`.
-/

open Set Complex Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-! ### Seam paths -/

/-- A path on the surface from the middle of the tunnel back to it, with `n` turns of the
meridian angle and `w` along the core. -/
structure IsSeamPath (a x : ℝ → ℝ) (n w : ℤ) : Prop where
  continuous_angle : Continuous a
  continuous_turn : Continuous x
  angle_zero : a 0 = -seamAngle
  angle_end : a (2 * Real.pi) = seamAngle + 2 * Real.pi * n
  turn_zero : x 0 = 0
  turn_end : x (2 * Real.pi) = w
  pos : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi), 0 < holeFn (a t) (x t)

variable {a x : ℝ → ℝ} {n w : ℤ}

/-- A seam path begins and ends at the seam. -/
theorem IsSeamPath.endpoints (h : IsSeamPath a x n w) :
    surfacePoint (a 0) (x 0) = seamPoint ∧
      surfacePoint (a (2 * Real.pi)) (x (2 * Real.pi)) = seamPoint := by
  rw [h.angle_zero, h.turn_zero, h.angle_end, h.turn_end]
  exact ⟨rfl, (surfacePoint_seam n w).2⟩

/-- A seam path is at the seam or strictly inside the hole. -/
theorem IsSeamPath.eq_or_pos (h : IsSeamPath a x n w) (t : I) :
    (surfacePoint (a (2 * Real.pi * t)) (x (2 * Real.pi * t)) = seamPoint ∧
      Real.cos (a (2 * Real.pi * t)) = seamCos) ∨
      0 < holeFn (a (2 * Real.pi * t)) (x (2 * Real.pi * t)) := by
  have hπ := Real.pi_pos
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [← h0, mul_zero]
    exact Or.inl ⟨h.endpoints.1, by rw [h.angle_zero, Real.cos_neg, cos_seamAngle]⟩
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · rw [h1, mul_one]
    exact Or.inl ⟨h.endpoints.2, by rw [h.angle_end]; exact (cos_foot n).2⟩
  · exact Or.inr (h.pos _ ⟨by positivity, by nlinarith⟩)

/-- A seam path stays in the first side. -/
theorem IsSeamPath.mem (h : IsSeamPath a x n w) (t : I) :
    surfacePoint (a (2 * Real.pi * t)) (x (2 * Real.pi * t)) ∈ sideOne := by
  rcases h.eq_or_pos t with ⟨e, -⟩ | e
  · rw [e]; exact seamPoint_mem
  · exact surfacePoint_mem_sideOne e.le

/-- The loop of a seam path. -/
def seamLoop (h : IsSeamPath a x n w) :
    Path (⟨seamPoint, seamPoint_mem⟩ : sideOne) ⟨seamPoint, seamPoint_mem⟩ where
  toFun t := ⟨surfacePoint (a (2 * Real.pi * t)) (x (2 * Real.pi * t)), h.mem t⟩
  continuous_toFun := (continuous_surfacePoint.comp ((h.continuous_angle.comp
    (by fun_prop)).prodMk (h.continuous_turn.comp (by fun_prop)))).subtype_mk _
  source' := Subtype.ext (by simpa using h.endpoints.1)
  target' := Subtype.ext (by simpa using h.endpoints.2)

/-- The loops at the middle of the tunnel in the free group. -/
def sideOneHom :
    FundamentalGroup sideOne (⟨seamPoint, seamPoint_mem⟩ : sideOne) →* FreeGroup (Fin 2) :=
  pantsEquiv.toMonoidHom.comp (FundamentalGroup.mapOfEq sideOneMap sideOneMap_seamPoint)

/-- Where the cosine is a sign, the sine vanishes and the axial coordinate is that sign. -/
theorem axial_of_cos {a : ℝ} (h : Real.cos a = 1 ∨ Real.cos a = -1) :
    Real.sin a = 0 ∧ axial a = Real.cos a := by
  refine ⟨Real.sin_eq_zero_iff_cos_eq.2 h, ?_⟩
  have hd := (denom_meridRadius_pos a).ne'
  rw [axial, div_eq_iff hd]
  rcases h with h | h
  · have e : meridRadius a = 1 := by unfold meridRadius meridHalf; rw [h]; ring
    rw [e, h, denom, offset]
    ring
  · have e : meridRadius a = innerRadius := by unfold meridRadius; rw [h]; ring
    have := slope_rel
    rw [e, h, denom, offset]
    linarith

/-- The straight blend of a point of the surface with the model stays off the two points. -/
theorem blend_mem {α ξ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (surfacePoint α ξ = seamPoint ∧ Real.cos α = seamCos) ∨ 0 < holeFn α ξ) :
    planeValue ((1 - s) * (surfacePoint α ξ).1 0 + s * (Real.sin α * |Real.cos α - seamCos|))
      ((1 - s) * (surfacePoint α ξ).1 1 + s * (seamLevel + 2 * (Real.cos α - seamCos))) ∈
      twicePuncturedPlane := by
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  refine planeValue_mem fun hu => ?_
  rcases h with ⟨e, hc⟩ | hpos
  · obtain ⟨-, e1, -, -⟩ := surfacePoint_coords (-seamAngle) 0
    rw [e, hc, seamPoint, e1, ← seamLevel, sub_self, mul_zero, add_zero,
      show (1 - s) * seamLevel + s * seamLevel = seamLevel by ring]
    intro h'; nlinarith
  obtain ⟨e0, e1, -, -⟩ := surfacePoint_coords α ξ
  have hq : 0 < (surfaceNorm α ξ)⁻¹ * (√(heightFactor α ξ) * √(holeFn α ξ)) :=
    mul_pos (inv_pos.2 (surfaceNorm_pos α ξ))
      (mul_pos (Real.sqrt_pos.2 (heightFactor_pos α ξ)) (Real.sqrt_pos.2 hpos))
  rw [e0, surfaceHeight, show (1 - s) * ((surfaceNorm α ξ)⁻¹ * (Real.sin α * √(heightFactor α ξ) *
      √(holeFn α ξ))) + s * (Real.sin α * |Real.cos α - seamCos|) = Real.sin α * ((1 - s) *
      ((surfaceNorm α ξ)⁻¹ * (√(heightFactor α ξ) * √(holeFn α ξ))) +
      s * |Real.cos α - seamCos|) by ring] at hu
  rcases mul_eq_zero.1 hu with h0 | h0
  · have hcos := Real.sin_eq_zero_iff_cos_eq.1 h0
    obtain ⟨-, hax⟩ := axial_of_cos hcos
    have hN : surfaceNorm α ξ = √2 := by
      rw [surfaceNorm, hax, surfaceHeight, h0]
      rcases hcos with e | e <;> rw [e] <;> norm_num
    obtain ⟨-, hl, hu'⟩ := side_spec
    rw [e1, hN, hax, show (√2)⁻¹ * Real.cos α = side * Real.cos α by
      rw [side, ← Real.sqrt_div_self]]
    rcases hcos with e | e <;> rw [e] <;> intro h'
    · have : 7 / 10 ≤ (1 - s) * (side * 1) + s * (seamLevel + 2 * (1 - seamCos)) := by
        nlinarith [hs.1, hs.2]
      nlinarith
    · have : (1 - s) * (side * -1) + s * (seamLevel + 2 * (-1 - seamCos)) ≤ -7 / 10 := by
        nlinarith [hs.1, hs.2]
      nlinarith
  · have h1 : 1 - s = 0 := by
      by_contra hne
      have : 0 < 1 - s := lt_of_le_of_ne (by linarith [hs.2]) (Ne.symm hne)
      have := mul_pos this hq
      have := mul_nonneg hs.1 (abs_nonneg (Real.cos α - seamCos))
      linarith
    have hs1 : s = 1 := by linarith
    rw [h1, zero_mul, zero_add, hs1, one_mul, abs_eq_zero] at h0
    rw [h1, hs1, h0]
    intro h'; nlinarith

/-- **The class of a seam path.** -/
theorem sideOneHom_seamLoop (h : IsSeamPath a x n w) :
    sideOneHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (seamLoop h))) =
      seamWord n := by
  rw [← pantsEquiv_modelClass n, sideOneHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    FundamentalGroup.mapOfEq_apply]
  congr 1
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
  let A : Path (-seamAngle) (seamAngle + 2 * Real.pi * n) :=
    { toFun := fun t : I => a (2 * Real.pi * t)
      continuous_toFun := h.continuous_angle.comp (by fun_prop)
      source' := by simpa using h.angle_zero
      target' := by simpa using h.angle_end }
  refine Path.Homotopic.trans ?_ (Path.Homotopic.pathCast
    ((SimplyConnectedSpace.paths_homotopic A (linePath (-seamAngle)
      (seamAngle + 2 * Real.pi * n))).map modelMap) _ _)
  let P : ℝ → S3 := fun t => surfacePoint (a (2 * Real.pi * t)) (x (2 * Real.pi * t))
  let F : ℝ → ℝ → ℂ := fun s t => planeValue
    ((1 - s) * (P t).1 0 + s * (Real.sin (a (2 * Real.pi * t)) *
      |Real.cos (a (2 * Real.pi * t)) - seamCos|))
    ((1 - s) * (P t).1 1 + s * (seamLevel + 2 * (Real.cos (a (2 * Real.pi * t)) - seamCos)))
  have hF : ∀ t : I, P t = seamPoint → Real.cos (a (2 * Real.pi * t)) = seamCos →
      ∀ s, F s t = 1 / 2 := fun t hP hc s => by
    obtain ⟨e0, e1, -, -⟩ := surfacePoint_coords (-seamAngle) 0
    simp only [F, hP, seamPoint, e0, e1, hc, surfaceHeight, holeFn_seam_zero,
      Real.sqrt_zero, sub_self, abs_zero, mul_zero, add_zero]
    rw [← seamLevel, show (1 - s) * seamLevel + s * seamLevel = seamLevel by ring,
      planeValue_seam]
  refine TunnelOne.homotopic_of_family F ?_ (fun s t => ?_) ?_ ?_ ?_ ?_
  · have hPc : Continuous P := continuous_surfacePoint.comp
      (f := fun t : ℝ => (a (2 * Real.pi * t), x (2 * Real.pi * t)))
      ((h.continuous_angle.comp (by fun_prop)).prodMk (h.continuous_turn.comp (by fun_prop)))
    have := h.continuous_angle
    exact continuous_planeValue.comp (f := fun p : I × I => (_, _)) (by fun_prop)
  · exact blend_mem (α := a (2 * Real.pi * t)) (ξ := x (2 * Real.pi * t)) s.2 (h.eq_or_pos t)
  · intro t
    simp only [F, P, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · intro t
    simp only [F, sub_self, one_mul, zero_mul, zero_add]
    rfl
  · intro s
    exact hF 0 (by simpa [P] using h.endpoints.1) (by simp [h.angle_zero, cos_seamAngle]) s
  · intro s
    exact hF 1 (by simpa [P] using h.endpoints.2) (by simpa [h.angle_end] using (cos_foot n).2) s

/-! ### The group of the first side -/

/-- There is a seam path of any number of turns. -/
theorem exists_isSeamPath (n : ℤ) : ∃ a x, IsSeamPath a x n 1 := by
  have hπ := Real.pi_pos
  let u : ℝ → ℝ := fun t => 3 * t / (2 * Real.pi)
  refine ⟨fun t => -seamAngle + max 0 (min (u t - 1) 1) * (2 * seamAngle + 2 * Real.pi * n),
    fun t => (min (u t) 1 + max (u t - 2) 0) / 2, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u]
  · have : u (2 * Real.pi) = 3 := by simp only [u]; field_simp
    simp only [this]; norm_num; ring
  · simp [u]
  · have : u (2 * Real.pi) = 3 := by simp only [u]; field_simp
    simp only [this]; norm_num
  · intro t ht
    have h0 : 0 < u t := div_pos (by linarith [ht.1]) (by linarith)
    have h3 : u t < 3 := (div_lt_iff₀ (by linarith)).2 (by linarith [ht.2])
    obtain ⟨l1, l2⟩ := lowEnd_bounds
    obtain ⟨e1, e2⟩ := highEnd_bounds
    have foot : ∀ α ξ : ℝ, Real.cos α = seamCos → (0 < ξ ∧ ξ < 1) → 0 < holeFn α ξ := by
      intro α ξ hα hξ
      rw [holeFn_seam ((meridRadius_eq_lowEnd_iff α).2 hα)]
      have : 0 < Real.sin (Real.pi * ξ) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
      have : 0 < lowEnd + highEnd := by linarith
      have : 0 < lowEnd := by linarith
      positivity
    rcases le_or_gt (u t) 1 with h1 | h1
    · rw [show max 0 (min (u t - 1) 1) = 0 from max_eq_left ((min_le_left _ _).trans (by linarith)),
        min_eq_left h1, max_eq_right (show u t - 2 ≤ 0 by linarith), zero_mul, add_zero]
      exact foot _ _ (by rw [Real.cos_neg, cos_seamAngle]) ⟨by linarith, by linarith⟩
    rcases le_or_gt 2 (u t) with h2 | h2
    · rw [min_eq_right (show (1 : ℝ) ≤ u t - 1 by linarith), max_eq_right zero_le_one,
        min_eq_right h1.le, max_eq_left (show (0 : ℝ) ≤ u t - 2 by linarith)]
      refine foot _ _ ?_ ⟨by linarith, by linarith⟩
      rw [show -seamAngle + 1 * (2 * seamAngle + 2 * Real.pi * n) = seamAngle + 2 * Real.pi * n by
        ring]
      exact (cos_foot n).2
    · rw [min_eq_right h1.le, max_eq_right (show u t - 2 ≤ 0 by linarith), add_zero]
      set α := -seamAngle + max 0 (min (u t - 1) 1) * (2 * seamAngle + 2 * Real.pi * n)
      have hm := meridRadius_pos α
      rw [holeFn, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      have := mul_pos (show 0 < lowEnd by linarith) (show 0 < highEnd by linarith)
      nlinarith

/-- The loops of the first side are read in the free group. -/
theorem sideOneHom_bijective : Function.Bijective sideOneHom := by
  have hs : Function.Surjective sideOneHom := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    have hw : ∀ n, seamWord n ∈ sideOneHom.range := fun n => by
      obtain ⟨a, x, h⟩ := exists_isSeamPath n
      exact ⟨_, sideOneHom_seamLoop h⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [seamWord] using hw (-1)
    · simpa [seamWord] using hw 0
  refine ⟨?_, hs⟩
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two isSmoothHandlebody_sideOne
    ⟨seamPoint, seamPoint_mem⟩
  exact Function.Injective.of_comp_right (f := sideOneHom)
    (FreeGroup.injective_of_surjective_endomorphism (f := sideOneHom.comp e) (hs.comp he)) he

/-- The class of a seam path is primitive. -/
theorem isPrimitiveElement_seamLoop (h : IsSeamPath a x n w) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (seamLoop h))) := by
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two isSmoothHandlebody_sideOne
    ⟨seamPoint, seamPoint_mem⟩
  obtain ⟨b, hb⟩ := sideOneHom_bijective.2 (FreeGroup.of 0 * FreeGroup.of 1)
  refine IsFreeGroup.isPrimitiveElement_of_surjective he
    (f := (FreeGroup.lift ![FreeGroup.of 1 ^ (n + 1) * (FreeGroup.of 0)⁻¹,
      FreeGroup.of 0 * FreeGroup.of 1 ^ (-n)]).comp sideOneHom) (b := b) ?_ ?_
  · rw [MonoidHom.comp_apply, sideOneHom_seamLoop, seamWord, map_mul, map_zpow, map_mul]
    simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc (FreeGroup.of 1 ^ (n + 1)), inv_mul_cancel_left, ← zpow_add,
      add_neg_cancel_comm, zpow_one, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  · rw [MonoidHom.comp_apply, hb, map_mul]
    simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc (FreeGroup.of 1 ^ (n + 1)), inv_mul_cancel_left, ← zpow_add,
      add_neg_cancel_comm, zpow_one]

/-- **A knot running along a seam path is primitive in the first side.** -/
theorem isPrimitiveCurve_sideOne {k : Knot.Link (𝓡 3) S3 1} (h : IsSeamPath a x n w)
    (hk : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), k 0 t = surfacePoint (a t) (x t)) :
    IsPrimitiveCurve sideOne k := by
  have hI : ∀ s : I,
      k 0 (2 * Real.pi * s) = surfacePoint (a (2 * Real.pi * s)) (x (2 * Real.pi * s)) := fun s =>
    hk _ ⟨by have := s.2.1; positivity, by nlinarith [s.2.2, Real.pi_pos]⟩
  have hmem : ∀ t, k 0 t ∈ sideOne := fun t => by
    obtain ⟨u, hu, e⟩ := (k.periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    rw [e, hk u ⟨hu.1, hu.2.le⟩]
    have := h.mem ⟨u / (2 * Real.pi), div_nonneg hu.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hu.2.le⟩
    simpa [mul_div_cancel₀ u Real.two_pi_pos.ne'] using this
  refine ⟨hmem, ?_⟩
  have key : ∀ (y : sideOne), y = ⟨seamPoint, seamPoint_mem⟩ → ∀ l : Path y y,
      (∀ s : I, l s = seamLoop h s) → IsFreeGroup.IsPrimitiveElement
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
    rintro y rfl l hl
    obtain rfl : l = seamLoop h := Path.ext (funext hl)
    exact isPrimitiveElement_seamLoop h
  refine key _ (Subtype.ext ?_) _ fun s => Subtype.ext (hI s)
  show k 0 0 = seamPoint
  rw [hk 0 ⟨le_rfl, Real.two_pi_pos.le⟩]
  exact h.endpoints.1

end FloerLinks.Greene.SolidTorusBraid

end
