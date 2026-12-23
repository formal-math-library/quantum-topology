import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelTurning

/-!
# Tangles cut out by one equation are framed level sets

The proofs cut out families of tangles in a coordinate plane by one equation and frame them by
vectors that turn the gradient of the equation to a fixed axis,
`TangleGeneral.Values.Hypersurface.toTang`. This file compares them with the official framed level
sets, `Published2.FramedLevelSet.IsLevelFraming`.

Every member of such a family is a framed level set, through frames that are written down here, and
these frames determine the family. Conversely let the members of a family of framed tangles be
framed level sets, of one equation and of the coordinates that vanish on the plane. The family is
one of those of the proofs exactly if the planes of its framing contain the axes of these
coordinates, and near the last time extend to the points on the faces of the boxes. Both conditions
are needed: see `Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelExamples`.

## Main statements

* `Published2.Links.LevelTangle.isLevelFraming_toTang`: the members of the families of the proofs
  are framed level sets.
* `Published2.Links.LevelTangle.eq_toTang_iff`: a family of framed tangles is the one of the proofs
  for given data if and only if its members are these framed level sets.
* `Published2.Links.LevelTangle.exists_toTang_eq_iff`: the families of framed level sets that come
  from the proofs.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values unitInterval
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Published2.Links.LevelTangle

open FramedLevelSet

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

section Frame

/-- The vectors that turn the normal framing of a member of the family to the axes. -/
def frame (H : Hypersurface j n l K) (s : ExtSimplex l) (p : Space j n × I)
    (i : Fin (0 + (j + 1))) : Space j n :=
  if h : (i : ℕ) < j then planeVector (Pi.single (fixedAxis ⟨i, h⟩) 1) -
      ((1 - p.2) * gradient H.eqn (point p.1 s) (fixedAxis ⟨i, h⟩) / ‖turnVector H s p‖ ^ 2) •
        turnVector H s p
    else (‖turnVector H s p‖ ^ 2)⁻¹ • turnVector H s p

variable {H : Hypersurface j n l K} {s : ExtSimplex l} {v : Space j n}
  (hv : v ∈ fibre H.carrier s)
include hv

/-- The turning vectors of a point of the family do not vanish. -/
theorem turnVector_ne_zero (t : I) : turnVector H s (v, t) ≠ 0 := fun h =>
  H.line_ne_zero (point v s) hv t (funext fun i => congrArg (fun v => v (Sum.inr i)) h)

/-- At time zero the turning vector is the gradient along the plane. -/
theorem turnVector_zero : turnVector H s (v, 0) = planeVector (planeGradient H.eqn (point v s)) :=
  congrArg planeVector (H.line_zero_eq hv)

/-- The derivative sees of the gradient only the equation of the family. -/
theorem fderiv_turnVector : fderiv ℝ (levelMap H.eqn s) v (turnVector H s (v, 0)) =
    Pi.single (lastIndex j) (‖turnVector H s (v, 0)‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, turnVector_zero hv, inner_planeVector]
  ext i
  rw [fderiv_levelMap_apply H.contDiff_eqn]
  split_ifs with h
  · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne h.ne)]
    exact if_neg (not_le.2 h)
  · obtain rfl := eq_lastIndex h
    rw [Pi.single_eq_same]
    refine Finset.sum_congr rfl fun b _ => ?_
    show planeGradient _ _ b * _ = planeGradient _ _ b * planeGradient _ _ b
    unfold planeGradient
    split_ifs <;> simp

/-- The derivative carries the vectors at time zero to the standard basis. -/
theorem fderiv_frame (i : Fin (0 + (j + 1))) :
    fderiv ℝ (levelMap H.eqn s) v (frame H s (v, 0) i) = Pi.single i 1 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.2 (turnVector_ne_zero hv 0))
  unfold frame
  split_ifs with h
  · rw [map_sub, map_smul, fderiv_turnVector hv]
    ext k
    rw [Pi.sub_apply, Pi.smul_apply, fderiv_levelMap_apply H.contDiff_eqn]
    have hc : ∀ w : Fin (j + 1 + n) → ℝ, coords (planeVector w) = w := fun w => rfl
    rw [hc]
    split_ifs with hk
    · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) (Fin.ne_of_val_ne hk.ne : k ≠ lastIndex j)]
      simp [Pi.single_apply, fixedAxis, Fin.ext_iff]
    · obtain rfl := eq_lastIndex hk
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.ne_of_val_ne h.ne')]
      simp [Pi.single_apply, hn]
  · obtain rfl := eq_lastIndex h
    rw [map_smul, fderiv_turnVector hv, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hn]

/-- The vectors at time zero are normal. -/
theorem frame_mem_orthogonal (i : Fin (0 + (j + 1))) :
    frame H s (v, 0) i ∈ (fderiv ℝ (levelMap H.eqn s) v).kerᗮ := by
  have h1 : turnVector H s (v, 0) ∈ (fderiv ℝ (levelMap H.eqn s) v).kerᗮ :=
    turnVector_zero hv ▸ planeGradient_mem_orthogonal H.contDiff_eqn s v
  unfold frame
  split_ifs with h
  · exact Submodule.sub_mem _ (fixedAxis_mem_orthogonal H.contDiff_eqn s v ⟨i, h⟩)
      (Submodule.smul_mem _ _ h1)
  · exact Submodule.smul_mem _ _ h1

/-- The vectors span the planes of the framing of the proofs. -/
theorem span_frame (t : I) : Submodule.span ℝ (range (frame H s (v, t))) =
    fixedPlane j n ⊔ ℝ ∙ turnVector H s (v, t) := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.2 (turnVector_ne_zero hv t))
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    have h1 : turnVector H s (v, t) ∈ fixedPlane j n ⊔ ℝ ∙ turnVector H s (v, t) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    unfold frame
    split_ifs with h
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left (fixedAxis_mem_fixedPlane _))
        (Submodule.smul_mem _ _ h1)
    · exact Submodule.smul_mem _ _ h1
  · rw [← Submodule.orthogonal_le_orthogonal_iff, ← Submodule.inf_orthogonal]
    intro u hu
    have h1 : ∀ i, ⟪frame H s (v, t) i, u⟫ = 0 := fun i =>
      hu _ (Submodule.subset_span (mem_range_self i))
    have h2 : ⟪turnVector H s (v, t), u⟫ = 0 := by
      have h3 := h1 (lastIndex j)
      rw [frame, dif_neg (show ¬ (lastIndex j : ℕ) < j from lt_irrefl j), inner_smul_left] at h3
      exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero hn)
    refine ⟨mem_orthogonal_fixedPlane.2 fun a => ?_,
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 h2⟩
    have h3 := h1 ⟨a, by omega⟩
    rw [frame, dif_pos a.2, inner_sub_left, inner_smul_left, h2, mul_zero, sub_zero,
      inner_planeVector] at h3
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h3
    exact h3

/-- The zero set of the equations of a member is regular. -/
theorem surjective_fderiv_levelMap : Surjective (fderiv ℝ (levelMap H.eqn s) v) :=
  fun y => ⟨∑ i, y i • frame H s (v, 0) i, by
    ext k
    simp [fderiv_frame hv, Finset.sum_apply, Pi.single_apply]⟩

end Frame

variable (H : Hypersurface j n l K) (s : ExtSimplex l)

/-- The frames are continuous. -/
theorem continuous_frame : Continuous fun p : fibre H.carrier s × I => frame H s (p.1, p.2) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun p : fibre H.carrier s × I => turnVector H s (p.1, p.2) :=
    (continuous_turnVector H).comp (f := fun p : fibre H.carrier s × I => ((p.1.1, s), p.2))
      (by fun_prop)
  have h2 : ∀ p : fibre H.carrier s × I, ‖turnVector H s (p.1, p.2)‖ ^ 2 ≠ 0 := fun p =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (turnVector_ne_zero p.1.2 p.2))
  unfold frame
  split_ifs with h
  · have h3 : Continuous fun p : fibre H.carrier s × I =>
        gradient H.eqn (point p.1 s) (fixedAxis ⟨i, h⟩) :=
      ((H.contDiff_eqn.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        ((coords.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_const (y := s.1)))
    exact continuous_const.sub (((((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).mul h3).div (h1.norm.pow 2) h2)).smul h1)
  · exact ((h1.norm.pow 2).inv₀ h2).smul h1

/-- **The tangles cut out by one equation** are framed as regular level sets: the framing of a
member of the family is that of the level set of the equation and the coordinates before the last
direction of space. -/
theorem isLevelFraming_toTang : IsLevelFraming (levelMap H.eqn s)
    {v | point v s ∈ boxFamily H.I} (H.toTang.framing s) := by
  refine ⟨isOpen_setOf_mem_boxFamily 0 H.I s, (contDiff_levelMap H.contDiff_eqn s).contDiffOn,
    isZero_iff H.I s, fun v hv => surjective_fderiv_levelMap hv,
    ⟨_, continuous_frame H s⟩, fun x i => ?_, fun x y => ?_,
      fun x t => (toSubmodule_toTang H s x t).trans (span_frame x.2 t).symm⟩
  · show frame H s (x, 0) i = _
    rw [← fderiv_frame x.2 i, normalFrame_fderiv _ (frame_mem_orthogonal x.2 i)]
  · have h1 : ∀ v ∈ fibre H.carrier s, turnVector H s (v, 1) = lastAxis j n := fun v hv =>
      congrArg planeVector (H.line_one _ hv)
    funext i
    show frame H s (x, 1) i = frame H s (y, 1) i
    unfold frame
    simp [h1 _ x.2, h1 _ y.2]

/-- **The tangle cut out by one equation, in terms of framed level sets.** A family of framed
tangles is the one that the proofs make of the equation and the turning vectors of `H` if and only
if it has the intervals of `H` and each of its members is the regular level set of the equation and
of the coordinates before the last direction of space, framed through the frames of `H`. -/
theorem eq_toTang_iff (τ : TangSimplex 0 (j + 1) n K l) :
    τ = H.toTang ↔ τ.I = H.I ∧ ∀ s,
      IsLevelFraming (levelMap H.eqn s) {v | point v s ∈ boxFamily H.I} (τ.framing s) ∧
        ∀ x t, ((τ.framing s).toFun x t).toSubmodule =
          Submodule.span ℝ (range (frame H s (x, t))) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun s => ⟨isLevelFraming_toTang H s, fun x t =>
      (toSubmodule_toTang H s x t).trans (span_frame x.2 t).symm⟩⟩
  · rintro ⟨hI, h⟩
    have hM : τ.M = H.carrier := by
      ext x
      rw [mem_iff_mem_fibre, mem_iff_mem_fibre (M := H.carrier), (h x.2.2).1.mem_iff]
      exact (isZero_iff H.I x.2.2 (planeVector x.2.1)).symm
    refine TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s v hv hv' t => ?_
    refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      ((τ.framing s).toFun ⟨v, hv⟩ t).2.1 ((H.toTang.framing s).toFun ⟨v, hv'⟩ t).2.1).2
        (((h s).2 ⟨v, hv⟩ t).trans ?_))
    exact (span_frame hv' t).trans (toSubmodule_toTang H s ⟨v, hv'⟩ t).symm

/-- Near the last time the planes of the framing of the proofs extend to the closure. -/
theorem extendsNearEnd_toTang : ExtendsNearEnd H.toTang := by
  let v := fun p : (Space j n × ExtSimplex l) × I => turnVector H p.1.2 (p.1.1, p.2)
  have hv : Continuous v := continuous_turnVector H
  refine ⟨⟨fun p => (fixedPlane j n).starProjection +
    (max (‖v p‖ ^ 2) 2⁻¹)⁻¹ • (innerSL ℝ (v p)).smulRight (v p), ?_⟩, fun q hq => ?_⟩
  · exact continuous_const.add ((((hv.norm.pow 2).max continuous_const).inv₀ fun p =>
      (lt_max_of_lt_right (by norm_num)).ne').smul
        (((ContinuousLinearMap.smulRightL ℝ (Space j n) (Space j n)).continuous₂).comp
          (((innerSL ℝ).continuous.comp hv).prodMk hv)))
  · have h1 : v (q, 1) = lastAxis j n := by
      have h2 : IsClosed {q | v (q, 1) = lastAxis j n} :=
        isClosed_eq (hv.comp (Continuous.prodMk_left 1)) continuous_const
      exact closure_minimal (fun q hq => congrArg planeVector (H.line_one _ hq)) h2 hq
    have h2 : ∀ᶠ p in 𝓝 (q, (1 : I)), 2⁻¹ < ‖v p‖ ^ 2 := by
      refine (hv.norm.pow 2).continuousAt.eventually (lt_mem_nhds ?_)
      show (2⁻¹ : ℝ) < ‖v (q, 1)‖ ^ 2
      rw [h1, norm_lastAxis]
      norm_num
    filter_upwards [h2] with p hp h
    have h3 : plane H.toTang ⟨p.1, h⟩ p.2 = (fixedPlane j n ⊔ ℝ ∙ v p).starProjection := rfl
    have h4 : v p ∈ (fixedPlane j n)ᗮ := mem_orthogonal_fixedPlane.2 fun a => H.line_fixed _ a
    refine h3.symm ▸ ContinuousLinearMap.ext fun x => ?_
    rw [starProjection_sup_span h4]
    show (fixedPlane j n).starProjection x + (max (‖v p‖ ^ 2) 2⁻¹)⁻¹ • ⟪v p, x⟫ • v p = _
    rw [max_eq_left hp.le, smul_smul, div_eq_inv_mul]

/-- **The tangles of the proofs among the families of framed level sets.** A family of framed
tangles is one of those that the proofs cut out by an equation and frame by turning vectors if and
only if its members are official framed level sets, of one equation and of the coordinates before
the last direction of space, the planes of its framing contain the axes of these coordinates, and
near the last time they extend continuously to the closure of the family. -/
theorem exists_toTang_eq_iff (τ : TangSimplex 0 (j + 1) n K l) :
    (∃ H : Hypersurface j n l K, H.toTang = τ) ↔ (∃ f, IsLevelFamily f τ) ∧
      (∀ s x t, fixedPlane j n ≤ ((τ.framing s).toFun x t).toSubmodule) ∧ ExtendsNearEnd τ := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨⟨H.eqn, H.contDiff_eqn, isLevelFraming_toTang H⟩,
      fun s x t => le_sup_left.trans_eq (toSubmodule_toTang H s x t).symm, extendsNearEnd_toTang H⟩
  · rintro ⟨⟨f, h⟩, hB, hE⟩
    exact h.exists_toTang_eq (fun q t => hB q.1.2 ⟨q.1.1, q.2⟩ t) hE

end Published2.Links.LevelTangle
