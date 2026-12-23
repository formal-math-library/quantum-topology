import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Lemmas.Kontsevich.RoundArcs

/-!
# The round unknot and its two halves

The vertical round circle of radius `1` about the point `(2, 0, 2)`, as a tangle in the box
`4 × 5`, its upper half as a maximum in a box `4 × h` and its lower half as a minimum in the box
`4 × 2`, with the tangle without components in the box `4 × 1`.

* `maxSkel`, `minSkel`: the skeletons of a maximum and of a minimum.
* `emptyT`, `maxT`, `minT`, `circT`: the four tangles; they are in general position (`gpEmpty`,
  `gpMax`, `gpMin`, `gpCirc`), and their oriented images are computed (`oi_empty`, `oi_max`,
  `oi_min`, `oi_circ`).
* `stack_zero_isStack`, `stack_one_isStack`: the empty box over a maximum is a maximum in a
  higher box, and the maximum over the minimum is the circle.
* `isVPiece_maxT`, `isUPiece_minT`: the diagrams of the maximum and of the minimum are
  elementary pieces of their kinds.
* `unknotDiagram`: the diagram of the circle.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Kontsevich.RoundUnknot

/-- A tangle in the plane `y = 0` (velocities included) is in general position: it has no
double point at all. -/
theorem isInGeneralPosition_of_flat {X : TangleSkeleton} (T : Tangle X)
    (h1 : ∀ p, T.toFun p 1 = 0)
    (hc : ∀ i t, deriv (fun t => T.circ i (Circle.exp t)) t 1 = 0)
    (ha : ∀ j s, deriv (T.arc j) s 1 = 0) : T.IsInGeneralPosition where
  circ_regular i t c h := by
    have := congrArg (· 1) h
    simp only [PiLp.smul_apply, hc, smul_eq_mul, mul_zero] at this
    exact one_ne_zero this
  arc_regular j s _ c h := by
    have := congrArg (· 1) h
    simp only [PiLp.smul_apply, ha, smul_eq_mul, mul_zero] at this
    exact one_ne_zero this
  transverse p q h := absurd h.2 (by rw [h1, h1]; exact lt_irrefl 0)
  no_triple p q r h := absurd h.2 (by rw [h1, h1]; exact lt_irrefl 0)

/-- In a tangle all of whose points have the coordinate `1` equal to zero, no point passes over
another. -/
theorem not_passesOver_of_flat {X : TangleSkeleton} (T : Tangle X)
    (h1 : ∀ p, T.toFun p 1 = 0) (p q : X.Point) : ¬ T.PassesOver p q :=
  fun h => absurd h.2 (by rw [h1, h1]; exact lt_irrefl 0)

/-- Every point of the tangle `emptyT` has the coordinate `1` equal to zero. -/
theorem emptyT_flat (p : (TangleSkeleton.ofLink 0).Point) : emptyT.toFun p 1 = 0 := by
  rcases p with ⟨i, _⟩ | ⟨j, _⟩; exacts [i.elim0, j.elim0]

/-- Every point of the tangle `maxT h hh` has the coordinate `1` equal to zero. -/
theorem maxT_flat (h : ℝ) (hh : 1 < h) (p : maxSkel.Point) : (maxT h hh).toFun p 1 = 0 := by
  rcases p with ⟨i, _⟩ | ⟨j, _⟩; exacts [i.elim0, rfl]

/-- Every point of the tangle `minT` has the coordinate `1` equal to zero. -/
theorem minT_flat (p : minSkel.Point) : minT.toFun p 1 = 0 := by
  rcases p with ⟨i, _⟩ | ⟨j, _⟩; exacts [i.elim0, rfl]

/-- Every point of the tangle `circT` has the coordinate `1` equal to zero. -/
theorem circT_flat (p : (TangleSkeleton.ofLink 1).Point) : circT.toFun p 1 = 0 := by
  rcases p with ⟨i, _⟩ | ⟨j, _⟩; exacts [rfl, j.elim0]

/-- The tangle `emptyT` is in general position. -/
theorem gpEmpty : emptyT.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ emptyT_flat (fun i => i.elim0) fun j => j.elim0

/-- The tangle `maxT h hh` is in general position. -/
theorem gpMax (h : ℝ) (hh : 1 < h) : (maxT h hh).IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ (maxT_flat h hh) (fun i => i.elim0) fun _ s => by
    show deriv maxArc s 1 = 0
    rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_one _

/-- The tangle `minT` is in general position. -/
theorem gpMin : minT.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ minT_flat (fun i => i.elim0) fun _ s => by
    show deriv minArc s 1 = 0
    rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_one _

/-- The tangle `circT` is in general position. -/
theorem gpCirc : circT.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ circT_flat (fun _ t => by
    show deriv (fun t => vcirc (Circle.exp t)) t 1 = 0
    rw [vcirc_comp_exp, (hasDerivAt_circPt t).deriv]; rfl) fun j => j.elim0

/-- The circle's points with their unit tangents. -/
def circU (θ : ℝ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (circPt θ, tan θ)

/-- The map `circU` does not change when an integer multiple of `2 * π` is added to the angle. -/
theorem circU_periodic (θ : ℝ) (n : ℤ) : circU (θ + n * (2 * π)) = circU θ := by
  simp only [circU, circPt, tan, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The oriented image of the tangle `emptyT` is empty. -/
theorem oi_empty : emptyT.orientedImage = ∅ := by
  simp only [Tangle.orientedImage]
  ext q; simp only [mem_union, mem_iUnion, mem_empty_iff_false, iff_false, not_or]
  exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨j, _⟩ => j.elim0⟩

/-- The oriented image of the tangle `maxT h hh` is the set of the pairs `(maxArc s, tan (π * s))`
with `s` in `[0, 1]`. -/
theorem oi_max (h : ℝ) (hh : 1 < h) :
    (maxT h hh).orientedImage = (fun s => (maxArc s, tan (π * s))) '' Icc 0 1 := by
  simp only [Tangle.orientedImage]
  ext q; simp only [mem_union, mem_iUnion, mem_image]
  constructor
  · rintro (⟨i, _⟩ | ⟨_, s, hs, rfl⟩)
    · exact i.elim0
    · exact ⟨s, hs, (unitTangent_of_hasDerivAt pi_pos (hasDerivAt_maxArc s)).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact .inr ⟨(0 : Fin 1), s, hs, unitTangent_of_hasDerivAt pi_pos (hasDerivAt_maxArc s)⟩

/-- The oriented image of the tangle `minT` is the set of the pairs `circU (π * s + π)` with `s` in
`[0, 1]`. -/
theorem oi_min : minT.orientedImage = (fun s => circU (π * s + π)) '' Icc 0 1 := by
  simp only [Tangle.orientedImage]
  ext q; simp only [mem_union, mem_iUnion, mem_image]
  have e : ∀ s, Tangle.unitTangent minArc s = circU (π * s + π) := fun s => by
    rw [unitTangent_of_hasDerivAt pi_pos (hasDerivAt_minArc s), minArc_eq]; rfl
  constructor
  · rintro (⟨i, _⟩ | ⟨_, s, hs, rfl⟩)
    · exact i.elim0
    · exact ⟨s, hs, (e s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact .inr ⟨(0 : Fin 1), s, hs, e s⟩

/-- The oriented image of the tangle `circT` is the range of `circU`. -/
theorem oi_circ : circT.orientedImage = range circU := by
  simp only [Tangle.orientedImage]
  have e : Tangle.unitTangent circPt = circU := funext fun θ => by
    rw [unitTangent_of_hasDerivAt one_pos (by rw [one_smul]; exact hasDerivAt_circPt θ)]; rfl
  ext q; simp only [mem_union, mem_iUnion, mem_image, mem_range]
  constructor
  · rintro (⟨_, θ, rfl⟩ | ⟨j, _⟩)
    · refine ⟨θ, ?_⟩
      rw [← e]; show _ = Tangle.unitTangent (fun t => vcirc (Circle.exp t)) θ
      rw [vcirc_comp_exp]
    · exact j.elim0
  · rintro ⟨θ, rfl⟩
    refine .inl ⟨(0 : Fin 1), θ, ?_⟩
    rw [← e]; show Tangle.unitTangent (fun t => vcirc (Circle.exp t)) θ = _
    rw [vcirc_comp_exp]

/-- The circle is the union of its upper half (angles `π s`) and its lower half (`π s + π`). -/
theorem range_circU : range circU =
    (fun s => circU (π * s)) '' Icc 0 1 ∪ (fun s => circU (π * s + π)) '' Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    have hθ := toIcoMod_mem_Ico two_pi_pos 0 θ
    rw [zero_add] at hθ
    set θ' := toIcoMod two_pi_pos 0 θ
    have e : circU θ = circU θ' := by
      rw [← toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 θ, zsmul_eq_mul, circU_periodic]
    rw [e]
    by_cases hπ : θ' ≤ π
    · refine .inl ⟨θ' / π, ⟨div_nonneg hθ.1 pi_pos.le, (div_le_one pi_pos).2 hπ⟩, ?_⟩
      show circU (π * (θ' / π)) = _
      rw [mul_div_cancel₀ _ pi_ne_zero]
    · push Not at hπ
      refine .inr ⟨θ' / π - 1, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_nonneg, le_div_iff₀ pi_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]; linarith [hθ.2]
      · show circU (π * (θ' / π - 1) + π) = _
        rw [mul_sub, mul_div_cancel₀ _ pi_ne_zero, mul_one, sub_add_cancel]
  · rintro _ (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩) <;> exact mem_range_self _

/-- The tangle `emptyT` stacked over the maximum `maxT 2` is the maximum `maxT 3`, in the sense of
`Tangle.IsStack`. -/
theorem stack_zero_isStack : emptyT.IsStack (maxT 2 one_lt_two) (maxT 3 (by norm_num)) := by
  refine ⟨rfl, rfl, show (3 : ℝ) = 1 + 2 by norm_num, ?_⟩
  rw [oi_empty, image_empty, empty_union, oi_max, oi_max]

/-- The maximum `maxT 3` stacked over the minimum `minT` is the circle `circT`, in the sense of
`Tangle.IsStack`. -/
theorem stack_one_isStack : (maxT 3 (by norm_num)).IsStack minT circT := by
  refine ⟨rfl, rfl, show (5 : ℝ) = 3 + 2 by norm_num, ?_⟩
  rw [oi_circ, oi_max, oi_min, range_circU, image_image]
  congr 1
  refine image_congr fun s _ => ?_
  show circU (π * s) = (maxArc s + !₂[0, 0, 2], tan (π * s))
  rw [maxArc_shift]; rfl

/-- The identity reparametrisation. -/
def idReparam (X : TangleSkeleton) : X.Reparam where
  circ _ := id
  arc _ := id
  circ_continuous _ := continuous_id
  circ_strictMono _ := strictMono_id
  circ_add _ _ := rfl
  arc_continuous _ := continuous_id
  arc_strictMono _ := strictMono_id
  arc_zero _ := rfl
  arc_one _ := rfl

/-- The reparametrisation `idReparam X` fixes every point of the skeleton `X`. -/
theorem idReparam_toFun {X : TangleSkeleton} (p : X.Point) : (idReparam X).toFun p = p := by
  rcases p with ⟨i, z⟩ | ⟨k, s⟩
  · show Sum.inl (i, Circle.exp (id (Complex.arg z))) = _
    rw [id_eq, Circle.exp_arg]
  · show Sum.inr (k, projIcc 0 1 zero_le_one (id (s : ℝ))) = Sum.inr (k, s)
    rw [id_eq, projIcc_val]

/-- The diagram of a tangle in general position is equivalent to itself. -/
theorem equivalent_refl {X : TangleSkeleton} (T : {T : Tangle X // T.IsInGeneralPosition}) :
    (TangleDiagram.mk T).Equivalent (TangleDiagram.mk T) :=
  ⟨T, T, idReparam X, Prod.fst, 1, rfl, rfl, one_pos, (one_mul _).symm, contDiff_fst,
    fun _ _ => by simp, fun _ y => ⟨y, rfl⟩, fun p q => ⟨by rw [idReparam_toFun, one_mul],
      by rw [idReparam_toFun, idReparam_toFun]⟩⟩

/-- The parameter `1/2` of the critical point of `maxArc` and `minArc`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- For `s` in the unit interval, `cos (π * s)` vanishes exactly when `s` is `half`. -/
theorem cos_pi_mul_eq_zero {s : unitInterval} : cos (π * s) = 0 ↔ s = half := by
  constructor
  · intro hc
    have := injOn_cos (pi_mul_mem_Icc s.2) ⟨pi_div_two_pos.le, by linarith [pi_pos]⟩
      (hc.trans cos_pi_div_two.symm)
    apply Subtype.ext
    show (s : ℝ) = 1 / 2
    apply mul_left_cancel₀ pi_ne_zero
    rw [this]; ring
  · rintro rfl
    show cos (π * (1 / 2)) = 0
    rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]

/-- The diagram of the maximum `maxT h hh` is a piece `V` with the parameters `1` and `2`, in the
sense of `TangleDiagram.IsVPiece`. -/
theorem isVPiece_maxT (h : ℝ) (hh : 1 < h) :
    (TangleDiagram.mk ⟨maxT h hh, gpMax h hh⟩).IsVPiece 1 2 := by
  refine ⟨rfl, rfl, ⟨maxT h hh, gpMax h hh⟩, rfl, not_passesOver_of_flat _ (maxT_flat h hh),
    .inr ((0 : Fin 1), half), ?_, ?_⟩
  · ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    show (deriv maxArc s) 2 = 0 ↔ Sum.inr (j, s) = Sum.inr ((0 : Fin 1), half)
    rw [(hasDerivAt_maxArc s).deriv, tan, smul_vec, vec_two, mul_eq_zero,
      or_iff_right pi_ne_zero, cos_pi_mul_eq_zero, Subsingleton.elim (α := Fin 1) j 0]
    exact ⟨fun e => by subst e; rfl, fun e => (Prod.mk.inj (Sum.inr_injective e)).2⟩
  · suffices e : {r | ((maxT h hh).projection r).2 = ((maxT h hh).projection
        (.inr ((0 : Fin 1), half))).2 ∧ ((maxT h hh).projection r).1 <
        ((maxT h hh).projection (.inr ((0 : Fin 1), half))).1} = ∅ by
      rw [Tangle.leftCount, e, ncard_empty]
    refine eq_empty_iff_forall_notMem.2 fun r hr => ?_
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    obtain ⟨h2, h0⟩ := hr
    change sin (π * s) = sin (π * (1 / 2)) at h2
    change 2 + cos (π * s) < 2 + cos (π * (1 / 2)) at h0
    rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at h2
    rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two] at h0
    nlinarith [sin_sq_add_cos_sq (π * s)]

/-- The diagram of the minimum `minT` is a piece `U` with the parameters `1` and `2`, in the sense
of `TangleDiagram.IsUPiece`. -/
theorem isUPiece_minT : (TangleDiagram.mk ⟨minT, gpMin⟩).IsUPiece 1 2 := by
  refine ⟨rfl, rfl, ⟨minT, gpMin⟩, rfl, not_passesOver_of_flat _ minT_flat,
    .inr ((0 : Fin 1), half), ?_, ?_⟩
  · ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    show (deriv minArc s) 2 = 0 ↔ Sum.inr (j, s) = Sum.inr ((0 : Fin 1), half)
    rw [(hasDerivAt_minArc s).deriv, tan, smul_vec, vec_two, mul_eq_zero,
      or_iff_right pi_ne_zero, cos_add_pi, neg_eq_zero, cos_pi_mul_eq_zero,
      Subsingleton.elim (α := Fin 1) j 0]
    exact ⟨fun e => by subst e; rfl, fun e => (Prod.mk.inj (Sum.inr_injective e)).2⟩
  · suffices e : {r | (minT.projection r).2 = (minT.projection
        (.inr ((0 : Fin 1), half))).2 ∧ (minT.projection r).1 <
        (minT.projection (.inr ((0 : Fin 1), half))).1} = ∅ by
      rw [Tangle.leftCount, e, ncard_empty]
    refine eq_empty_iff_forall_notMem.2 fun r hr => ?_
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    obtain ⟨h2, h0⟩ := hr
    change 2 - sin (π * s) = 2 - sin (π * (1 / 2)) at h2
    change 2 - cos (π * s) < 2 - cos (π * (1 / 2)) at h0
    rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at h2
    rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two] at h0
    nlinarith [sin_sq_add_cos_sq (π * s)]

/-- The unknot diagram: the vertical round circle `vcirc` in the box `4 × 5`. -/
def unknotDiagram : TangleDiagram (TangleSkeleton.ofLink 1) := TangleDiagram.mk ⟨circT, gpCirc⟩

end Kontsevich.RoundUnknot
