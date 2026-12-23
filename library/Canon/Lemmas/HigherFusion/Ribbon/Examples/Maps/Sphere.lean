import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Turn

/-!
# A twist that is not its inverse

In the ribbon category of double loops of the two-sphere the value that collapses the outside of a
disc in the square has as twist the loop of its turn, and this loop run twice is not null.  So
there the inverse of the induced twist is not induced: the comparisons tell the two senses of
rotation apart.

## Main results

* `HigherFusion.MapsExample.exists_ribbon_twist_ne_symm`.
* `HigherFusion.MapsExample.loopReading_map_twist`: the twist is the loop of the turn, not its
  inverse.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherCat
open HigherFusion.MapsExample.TwiceTurned
open scoped Real unitInterval

noncomputable section

namespace HigherFusion.MapsExample

/-- The collapse of the outside of a disc in the square. -/
def collapseSquare : CellMaps S2 pole (squareBox 0).cell :=
  ⟨⟨fun x => ⟨collapse (plane (x.1.1 0 / 2, x.1.1 1 / 2)), hopfVal_mem (collapse_ne_zero _)⟩,
      Continuous.subtype_mk (continuous_collapse.comp' (continuous_plane.comp' (by fun_prop))) _⟩,
    fun x hx => by
      obtain ⟨-, -, hb⟩ := mem_box_squareCell.1 x.2
      refine Subtype.ext (collapse_of_one_le (one_le_norm_plane ?_))
      by_contra h
      simp only [not_or, not_le, abs_lt] at h
      exact hx (mem_tubeSpace_squareCell.2 ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1], by linarith [h.2.2]⟩, hb⟩)⟩

/-- Over the square the collapse may be read in the plane, also after a turn. -/
theorem collapse_turn_plane {β : ℂ} (hβ : ‖β‖ = 1) {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    collapse (β * plane (x / 2, y / 2)) = collapse (β * ⟨squareToPlane x, squareToPlane y⟩) := by
  have far : ∀ {z : ℝ}, z ∈ Ioo (-1 : ℝ) 1 → 3 / 4 < |z| → 1 ≤ |squareToPlane z| := by
    intro z hz h
    have h1 : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) 1 → 1 / 2 < a → 1 ≤ Real.tan (π / 2 * a) := by
      intro a ha h
      rw [← Real.tan_pi_div_four]
      exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
        (by nlinarith [Real.pi_pos, ha.2]) (by nlinarith [Real.pi_pos])).le
    rcases lt_abs.1 h with h | h
    · exact (h1 hz (by linarith)).trans (le_abs_self _)
    · rw [← abs_neg, squareToPlane, ← Real.tan_neg, ← mul_neg]
      exact (h1 ⟨by linarith [hz.2], by linarith [hz.1]⟩ (by linarith)).trans (le_abs_self _)
  by_cases h : |x| ≤ 3 / 4 ∧ |y| ≤ 3 / 4
  · refine congrArg (fun ζ => collapse (β * ζ)) ?_
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 h.1) (abs_le.1 h.2)
    apply Complex.ext <;>
      simp only [plane, planeCoord, squareToPlane, coe_projIcc,
        mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] <;>
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [not_and_or, not_le, not_le] at h
    rw [collapse_of_one_le, collapse_of_one_le] <;> rw [norm_mul, hβ, one_mul]
    · exact h.elim (fun h => (far hx h).trans
          (Complex.abs_re_le_norm ⟨squareToPlane x, squareToPlane y⟩))
        fun h => (far hy h).trans (Complex.abs_im_le_norm ⟨squareToPlane x, squareToPlane y⟩)
    · refine one_le_norm_plane (h.imp ?_ ?_) <;> intro h <;> rw [abs_div, abs_two] <;> linarith

/-- The point of the grid of a point of the cube. -/
def gridPoint (u : ℝ × ℝ) : GridPoint (squareBox 0) :=
  (line u.1, line u.2)
where
  /-- The point of the interval of a clamped coordinate. -/
  line (a : ℝ) : Simplex 1 :=
    ⟨![(1 - clamp a) / 2, (1 + clamp a) / 2], fun i => by
      have h := (projIcc (-1 : ℝ) 1 (by norm_num) a).2
      fin_cases i <;> simp [clamp] <;> linarith [h.1, h.2], by
      simp [Fin.sum_univ_two]
      ring⟩

/-- The coordinates of a point of the grid. -/
theorem line_apply (a : ℝ) (i : Fin 2) :
    gridPoint.line a i = ![(1 - clamp a) / 2, (1 + clamp a) / 2] i :=
  rfl

/-- The plane point of the clamped coordinates. -/
theorem plane_clamp (u : ℝ × ℝ) : plane (clamp u.1, clamp u.2) = plane u := by
  have h : ∀ a : ℝ, planeCoord (clamp a) = planeCoord a := fun a => by
    rcases le_or_gt a (-1) with ha | ha
    · rw [clamp, projIcc_of_le_left _ ha, planeCoord, planeCoord,
        projIcc_of_le_left _ (by norm_num : (2 * -1 : ℝ) ≤ -(3 / 4)),
        projIcc_of_le_left _ (by linarith : 2 * a ≤ -(3 / 4))]
    rcases le_or_gt 1 a with hb | hb
    · rw [clamp, projIcc_of_right_le _ hb, planeCoord, planeCoord,
        projIcc_of_right_le _ (by norm_num : (3 / 4 : ℝ) ≤ 2 * 1),
        projIcc_of_right_le _ (by linarith : (3 / 4 : ℝ) ≤ 2 * a)]
    · rw [clamp, projIcc_of_mem (hx := ⟨ha.le, hb.le⟩)]
  simp [plane, h]

/-- The value of the turn at a point of the grid of a point of the cube. -/
theorem eval_turnHomotopy (t : I) (u : ℝ × ℝ) :
    ((turnHomotopy pole 1 (t, collapseSquare)).eval (gridPoint u)).1 =
      collapse (Complex.exp ((-(2 * π * t) : ℝ) * Complex.I) * plane u) := by
  let x : Box (squareBox 1).cell :=
    place (squareVertexOperator 1) (middleAt _ (parameterLine 1 t), gridPoint u)
  have h0 : x.1.1 0 = 2 * clamp u.1 := by
    change ∑ j : Fin 2, gridPoint.line u.1 j *
      atRatio (4 * ((j : ℕ) : ℝ) - 3) (4 * ((j : ℕ) : ℝ) - 1) (1 / 2) = _
    simp [line_apply, atRatio, Fin.sum_univ_two]
    ring
  have h1 : x.1.1 1 = 2 * clamp u.2 := by
    change ∑ j : Fin 2, gridPoint.line u.2 j *
      atRatio (4 * ((j : ℕ) : ℝ) - 3) (4 * ((j : ℕ) : ℝ) - 1) (1 / 2) = _
    simp [line_apply, atRatio, Fin.sum_univ_two]
    ring
  have h2 : x.1.1 2 ∈ Ioo (-3 : ℝ) (-1) := (mem_box_squareCell.1 x.2).2.2
  have hα : turnAngle x.1.2 = -(2 * π * t) := by
    change -(2 * π * ((1 - (t : ℝ)) • (ExtSimplex.vertex (0 : Fin 2)).1 +
      (t : ℝ) • (ExtSimplex.vertex (1 : Fin 2)).1) 1) = _
    simp [ExtSimplex.vertex]
  have hn : ‖Complex.exp ((-(2 * π * t) : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  change (pulledValue (Picture.tube fullTurnPicture) collapseSquare x).1 = _
  rw [← plane_clamp u]
  by_cases hx : x.1 ∈ (squareCell 1).tubeSpace
  · rw [pulledValue_of_mem (Picture.tube fullTurnPicture) collapseSquare hx]
    change collapse (plane (fullTurnMap x.1 0 / 2, fullTurnMap x.1 1 / 2)) = _
    obtain ⟨hx0, hx1, -⟩ := mem_tubeSpace_squareCell.1 hx
    rw [fullTurnMap_of_mem hx]
    change collapse (plane (planeToSquare (turnedPlane x.1.1 (turnAngle x.1.2) 0) / 2,
      planeToSquare (turnedPlane x.1.1 (turnAngle x.1.2) 1) / 2)) = _
    have e := collapse_turn_plane (β := 1) norm_one
      (planeToSquare_mem (turnedPlane x.1.1 (turnAngle x.1.2) 0))
      (planeToSquare_mem (turnedPlane x.1.1 (turnAngle x.1.2) 1))
    rw [one_mul, one_mul, squareToPlane_planeToSquare, squareToPlane_planeToSquare] at e
    have e' := collapse_turn_plane hn hx0 hx1
    rw [h0, h1, mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, ← h0,
      ← h1] at e'
    rw [e, e', hα]
    congr 1
    apply Complex.ext <;>
      simp [turnedPlane, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        -Complex.ofReal_neg]
    ring
  · rw [pulledValue_of_notMem (Picture.tube fullTurnPicture) collapseSquare hx]
    refine (collapse_of_one_le ?_).symm
    rw [norm_mul, hn, one_mul]
    refine one_le_norm_plane ?_
    by_contra h
    simp only [not_or, not_le, abs_lt] at h
    exact hx (mem_tubeSpace_squareCell.2 ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩, h2⟩)

/-- **The loop of the turn of the collapse, run twice, is not null.** -/
theorem turnLoop_comp_turnLoop_ne :
    turnLoop pole 1 collapseSquare ≫ turnLoop pole 1 collapseSquare ≠ 𝟙 _ := by
  intro h
  let γ := (turnHomotopy pole 1).evalAt collapseSquare
  obtain ⟨K⟩ : (γ.trans γ).Homotopic (Path.refl (readSquare pole collapseSquare)) :=
    Quotient.exact h
  have hc : Continuous gridPoint := by
    have hl : Continuous gridPoint.line := Continuous.subtype_mk (continuous_pi fun i => by
      have hk : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
      fin_cases i
      · exact (continuous_const.sub hk).div_const 2
      · exact (continuous_const.add hk).div_const 2) _
    exact (hl.comp' continuous_fst).prodMk (hl.comp' continuous_snd)
  let G : C(I × I × (ℝ × ℝ), S2) := ⟨fun q => (K (q.1, q.2.1)).eval (gridPoint q.2.2),
    PointedMaps.continuous_eval.comp' ((K.continuous.comp'
      (continuous_fst.prodMk (continuous_fst.comp' continuous_snd))).prodMk
      (hc.comp' (continuous_snd.comp' continuous_snd)))⟩
  have hγ : ∀ t u, ((γ t).eval (gridPoint u)).1 =
      collapse (Complex.exp ((-(2 * π * t) : ℝ) * Complex.I) * plane u) := eval_turnHomotopy
  have base : ∀ u, ((readSquare pole collapseSquare).eval (gridPoint u)).1 =
      collapse (plane u) := fun u => by
    rw [← γ.source, hγ]
    simp
  refine false_of_filling G (fun t u => ?_) (fun t u => ?_) (fun s u => ?_) (fun s u => ?_) ?_
  · change ((K (0, t)).eval (gridPoint u)).1 = _
    rw [K.apply_zero]
    change ((γ.trans γ t).eval (gridPoint u)).1 = _
    rw [Path.trans_apply]
    split_ifs with ht
    · rw [hγ]
      push_cast
      ring_nf
    · rw [hγ]
      push_cast
      rw [show -(2 * (π : ℂ) * (2 * (t : ℂ) - 1)) * Complex.I =
        -(4 * π * (t : ℂ)) * Complex.I + 2 * π * Complex.I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
  · change ((K (1, t)).eval (gridPoint u)).1 = _
    rw [K.apply_one]
    exact base u
  · change ((K (s, 0)).eval (gridPoint u)).1 = _
    rw [K.source]
    exact base u
  · change ((K (s, 1)).eval (gridPoint u)).1 = _
    rw [K.target]
    exact base u
  · intro s t u hu
    refine PointedMaps.eval_of_mem _ ?_
    have hv : ∀ a : ℝ, 1 ≤ |a| → gridPoint.line a ∈ vertices 1 := fun a ha => by
      rcases le_abs.1 ha with ha | ha
      · refine ⟨1, stdSimplex.ext (funext fun i => ?_)⟩
        fin_cases i <;> simp [line_apply, clamp, projIcc_of_right_le _ ha]
      · refine ⟨0, stdSimplex.ext (funext fun i => ?_)⟩
        fin_cases i <;> simp [line_apply, clamp, projIcc_of_le_left _ (le_neg.1 ha)]
    exact hu.imp (hv _) (hv _)

/-- The value of the ribbon category that is the collapse. -/
abbrev collapseValue : ((ribbon S2 pole).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨collapseSquare⟩ : FundamentalGroupoid (CellMaps S2 pole (squareCell 0)))

/-- **The sense of the twist**: at the collapse every induced twist is read as the loop of the
turn, whose values are given by `HigherFusion.MapsExample.eval_turnHomotopy`, and not as the loop
run the other way. -/
theorem loopReading_map_twist [MonoidalCategory (BraidedTruncation (ribbon S2 pole).Y)]
    [BraidedCategory (BraidedTruncation (ribbon S2 pole).Y)]
    {θ : 𝟭 (BraidedTruncation (ribbon S2 pole).Y) ≅ 𝟭 (BraidedTruncation (ribbon S2 pole).Y)}
    (C : (ribbon S2 pole).FullTurnTwistComparisons θ) :
    ∃ r : (loopReading S2 pole).obj ((ribbon S2 pole).objectClass collapseValue) =
        ⟨readSquare pole collapseSquare⟩,
      (loopReading S2 pole).map (θ.hom.app ((ribbon S2 pole).objectClass collapseValue)) =
          eqToHom r ≫ turnLoop pole 1 collapseSquare ≫ eqToHom r.symm ∧
        (loopReading S2 pole).map (θ.hom.app ((ribbon S2 pole).objectClass collapseValue)) ≠
          eqToHom r ≫ CategoryTheory.inv (turnLoop pole 1 collapseSquare) ≫ eqToHom r.symm := by
  obtain ⟨r, h⟩ := exists_loopReading_map_of_endHom_comp pole collapseValue
    (C.twist_eq collapseValue)
  refine ⟨r, h, fun e => turnLoop_comp_turnLoop_ne ?_⟩
  have e' := h.symm.trans e
  have e'' : turnLoop pole 1 collapseSquare = CategoryTheory.inv (turnLoop pole 1 collapseSquare) :=
    (cancel_mono (eqToHom r.symm)).1 ((cancel_epi (eqToHom r)).1 e')
  exact (congrArg (turnLoop pole 1 collapseSquare ≫ ·) e'').trans (IsIso.hom_inv_id _)

/-- **A flagged ribbon category in whose truncation the induced twist is not its inverse.**  The
truncation is braided monoidal by the two products, the full turn gives it a twist, and the
inverse automorphism is not the twist. -/
theorem exists_ribbon_twist_ne_symm :
    ∃ (C : RotatedPictureExtension) (_ : MonoidalCategory (BraidedTruncation C.Y))
      (_ : BraidedCategory (BraidedTruncation C.Y))
      (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
      Nonempty (C.FullTurnTwistComparisons θ) ∧ IsEmpty (C.FullTurnTwistComparisons θ.symm) := by
  obtain ⟨m, b, θ, ⟨B⟩⟩ := exists_truncationComparisons (X := S2) pole
  exact ⟨ribbon S2 pole, m, b, θ, ⟨B⟩,
    @isEmpty_truncationComparisons_symm S2 _ pole m b θ B collapseValue turnLoop_comp_turnLoop_ne⟩

end HigherFusion.MapsExample

end
