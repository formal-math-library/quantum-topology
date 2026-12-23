/-
A full twist of the top edges of outlines.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularRing
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.ComplementChart
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.LevelChart
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineVertical

/-!
# A full twist of the top edges of outlines

A full twist about `(0, -1)` turns an annulus which the top edge of an outline crosses once. The
twisted edge is a combination of the straight one with a ring over it and with a ring under it. The
rings are circles about `(0, -1)`, the same for the top edges over `x = -1` and over `x = 1`.

## Main results

* `Canon.PlatModel.smul_spaceClass_strand`: a full twist of a strand, by two rings.
* `Canon.PlatModel.exists_outline_eq`: outlines and their full twists as strands.
* `Canon.PlatModel.exists_cuffedClass_twist`: a full twist of the top edges.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-- **A full twist of a strand** is a combination of two rings, over and under the strand. -/
theorem smul_spaceClass_strand {R : Type*} [CommRing R] {K : Canon.Knot} (A : Rˣ)
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : IsAnnularChart (standardOrientation 3) P) (hK : ∀ q, P q ∉ K.1.image)
    {C : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hS : ∀ j : ℤ, IsLinkIn K.1.imageᶜ (C ∪ annularStrand (𝓡 3) P a fun s => j * η s))
    (hR : ∀ h ≠ 0, IsLinkIn K.1.imageᶜ
      (C ∪ annularStrand (𝓡 3) P a 0 ∪ annularRing (𝓡 3) P b 0 h)) {j : ℤ} (hj : j = 1 ∨ j = -1) :
    ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
        spaceClass K R A (C ∪ annularStrand (𝓡 3) P a fun s => j * η s) =
      (A : R) • spaceClass K R A (C ∪ annularStrand (𝓡 3) P a 0 ∪ annularRing (𝓡 3) P b 0 (j / 2)) -
        (↑A⁻¹ : R) • spaceClass K R A
          (C ∪ annularStrand (𝓡 3) P a 0 ∪ annularRing (𝓡 3) P b 0 (-j / 2)) := by
  obtain ⟨P', C', hP', hC', h⟩ := exists_complementChart A hP hK hC
  have e1 : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      (Q : EuclideanSpace ℝ (Fin 3) → N) (η : ℝ → ℝ), annularStrand (𝓡 3) Q a η =
        tangentMap (𝓡 3) (𝓡 3) Q '' ((fun s => spaceFramedPoint !₂[η s, s, 0] (a • vertical)) ''
          Ioo (-1) 1) := fun Q η => (image_image _ _ _).symm
  have e2 : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      (Q : EuclideanSpace ℝ (Fin 3) → N) (h : ℝ), annularRing (𝓡 3) Q b 0 h =
        tangentMap (𝓡 3) (𝓡 3) Q '' range fun t => spaceFramedPoint !₂[t, 0, h] (b • vertical) :=
    fun Q h => range_comp (tangentMap (𝓡 3) (𝓡 3) Q) _
  simp only [e1, e2, union_assoc, ← image_union] at hS hR ⊢
  obtain ⟨L₁, hL₁, c1⟩ := h _ (hS 1)
  obtain ⟨L₂, hL₂, c2⟩ := h _ (hS (-1))
  obtain ⟨L, hL, c3⟩ := h _ (hR (1 / 2) (by norm_num))
  obtain ⟨L', hL', c4⟩ := h _ (hR (-1 / 2) (by norm_num))
  rw [image_union, ← union_assoc, ← e1, ← e2] at hL hL'
  have h2 := hP'.mk_ring_above A hC' hη h₀ h₁ ha hb ⟨by norm_num, by norm_num⟩ hL
    (L₁ := L₁) (L₂ := L₂) (by simpa [e1] using hL₁) (by simpa [e1] using hL₂)
  have h3 := hP'.mk_ring_below A hC' hη h₀ h₁ ha hb ⟨by norm_num, by norm_num⟩ hL'
    (L₁ := L₁) (L₂ := L₂) (by simpa [e1] using hL₁) (by simpa [e1] using hL₂)
  rcases hj with rfl | rfl
  · rw [c1, Int.cast_one, c3, c4, h2, h3]
    module
  · rw [c2, Int.cast_neg, Int.cast_one, neg_neg, c3, c4, h2, h3]
    module

/-! ### The top edge -/

variable {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-- The line `x = -1` or `x = 1` over which the top edge of an outline lies. -/
def edgeSide : Bool → ℝ
  | true => -1
  | false => 1

theorem edgeSide_sq (c : Bool) : edgeSide c ^ 2 = 1 := by
  cases c <;> norm_num [edgeSide]

theorem edgeSide_mul_cos_pos (c : Bool) : 0 < edgeSide c * cos (topAngle c) := by
  have h : 0 < cos (1 / 32) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  cases c
  exacts [by rwa [edgeSide, one_mul], by rwa [edgeSide, topAngle, cos_pi_sub, neg_mul_neg, one_mul]]

/-- The points of an outline over the annulus lie on its top or on its bottom edge. -/
theorem le_abs_cos_of_rectangleSide {t s : ℝ} (h : rectangleSide t + 1 = edgeDist s) :
    4 / 5 ≤ |cos (2 * π * t)| := by
  have he := edgeDist_mem s
  rw [← h, rectangleSide] at he
  have h1 : |sin (2 * π * t)| ≤ 3 / 5 := by
    by_contra! h1
    rcases lt_abs.1 (lt_abs_roundedSign h1) with h2 | h2 <;> linarith [he.1, he.2]
  refine (abs_le_of_sq_le_sq' ?_ (abs_nonneg _)).2
  rw [sq_abs, cos_sq', ← sq_abs (sin _)]
  nlinarith [abs_nonneg (sin (2 * π * t))]

/-- Above the plane they lie on the top edge. -/
theorem cos_le_of_rectangleSide {a t s : ℝ} (h : rectangleSide t + 1 = edgeDist s)
    (h0 : 0 ≤ sin (rectangleAngle a t)) : cos (2 * π * t) ≤ -(4 / 5) := by
  refine (le_abs.1 (le_abs_cos_of_rectangleSide h)).elim (fun h1 => ?_) fun h1 => by linarith
  rw [rectangleAngle, roundedSign_of_le h1, show
    (a + (π + 1 / 5)) / 2 + (π + 1 / 5 - a) / 2 * 1 = 1 / 5 + π by ring, sin_add_pi] at h0
  linarith [sin_pos_of_pos_of_lt_pi (show (0 : ℝ) < 1 / 5 by norm_num) (by linarith [pi_gt_three])]

/-- The top edge of an outline crosses the annulus. -/
theorem exists_rectangleSide_eq (s : ℝ) :
    ∃ t, cos (2 * π * t) ≤ -(4 / 5) ∧ rectangleSide t + 1 = edgeDist s := by
  have he := edgeDist_mem s
  have h1 := roundedSign_of_le (x := 1) (by norm_num)
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    ((continuous_const.mul contDiff_roundedSign.continuous).add continuous_const).continuousOn
    (show edgeDist s ∈ Icc (199 / 200 * roundedSign (-1) + 1) (199 / 200 * roundedSign 1 + 1) from
      ⟨by rw [roundedSign_neg]; linarith [he.1], by linarith [he.2]⟩)
  have hx' : 2 * π * (1 / 2 - arcsin x / (2 * π)) = π - arcsin x := by
    field_simp
  have h2 : rectangleSide (1 / 2 - arcsin x / (2 * π)) + 1 = edgeDist s := by
    rw [rectangleSide, hx', sin_pi_sub, sin_arcsin hx.1 hx.2]
    exact h
  refine ⟨1 / 2 - arcsin x / (2 * π), ?_, h2⟩
  have h3 := le_abs_cos_of_rectangleSide h2
  rw [hx', cos_pi_sub, abs_neg, abs_of_nonneg (cos_arcsin_nonneg x)] at h3
  rw [hx', cos_pi_sub]
  linarith

/-- Near the plane the straightened sheet is vertical. -/
theorem straighten_axialPoint_one {φ ξ y : ℝ} (h : |sin φ| ≤ 1 / 4) (hξ : ξ ^ 2 = 1)
    (hc : 0 < ξ * cos φ) : straighten (axialPoint φ 1 y) = !₂[ξ, y, sin φ] := by
  have h1 : straighten (axialPoint φ 1 y) 0 = verticalStretch (sin φ) * cos φ := by
    simp [straighten_apply, axialPoint]
  have h2 : straighten (axialPoint φ 1 y) 0 = ξ := by
    have h2 := (straighten_axialPoint_zero_sq h y).trans hξ.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
    · exact e
    · rw [h1] at e
      linarith [mul_pos (verticalStretch_pos (sin φ)) hc,
        show verticalStretch (sin φ) * (ξ * cos φ) = -1 by linear_combination ξ * e - hξ]
  ext i
  fin_cases i
  exacts [h2, rfl, one_mul _]

/-- The top edge of an outline, with its framing. -/
theorem tangentMap_rectanglePoint (c : Bool) {t : ℝ} (ht : cos (2 * π * t) ≤ -(4 / 5)) :
    tangentMap (𝓡 3) (𝓡 3) (fun q => liftBelow f g (straighten q)) (rectanglePoint (topAngle c) t) =
      spaceFramedPoint (levelMap g id !₂[edgeSide c, rectangleSide t, sin (1 / 32)])
        (-cos (topAngle c) • vertical) := by
  have hs := sin_topAngle c
  have hc := edgeSide_mul_cos_pos c
  set a := topAngle c
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' (show sin (2 * π * t) ^ 2 ≤ (3 / 5) ^ 2 by
    rw [sin_sq]; nlinarith) (by norm_num)
  have e : rectanglePoint a t =
      spaceFramedPoint (axialPoint a 1 (rectangleSide t)) (-!₂[-sin a, 0, cos a]) := by
    have h3 : roundedSign (cos (2 * π * t)) = -1 := by
      rw [← neg_neg (cos _), roundedSign_neg, roundedSign_of_le (by linarith)]
    have h4 : rectangleAngle a t = a := by
      rw [rectangleAngle, h3]
      ring
    have h5 : outerSign (cos (2 * π * t)) = -1 := by
      rw [outerSign, smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.one_of_one_le (by linarith), zero_sub]
    have h6 : outerSign (sin (2 * π * t)) = 0 := by
      rw [outerSign, smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    rw [rectanglePoint_eq, rectangleNormal, h4, h5, h6, zero_smul, add_zero, neg_one_smul]
  have hz : sin (1 / 32) < 1 / 32 := sin_lt (by norm_num)
  have hz' := sin_inv_pos
  have hd : HasFDerivAt straighten _ (axialPoint a 1 (rectangleSide t)) :=
    (straighten.contDiff.differentiable (by simp) _).hasFDerivAt
  have h3 : HasDerivAt (fun φ => axialPoint φ 1 (rectangleSide t)) !₂[-sin a, 0, cos a] a :=
    LineKink.hasDerivAt_of_coords fun i => by
      fin_cases i
      exacts [by simpa [axialPoint] using hasDerivAt_cos a,
        by simpa [axialPoint] using hasDerivAt_const a _,
        by simpa [axialPoint] using hasDerivAt_sin a]
  have h4 : HasDerivAt (fun φ => straighten (axialPoint φ 1 (rectangleSide t)))
      (cos a • vertical) a := by
    have h : HasDerivAt
        (fun φ => (!₂[edgeSide c, rectangleSide t, sin φ] : EuclideanSpace ℝ (Fin 3)))
        (cos a • vertical) a := LineKink.hasDerivAt_of_coords fun i => by
      fin_cases i
      exacts [by simpa [vertical] using hasDerivAt_const a _,
        by simpa [vertical] using hasDerivAt_const a _, by simpa [vertical] using hasDerivAt_sin a]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [continuous_sin.abs.continuousAt.eventually_lt continuousAt_const
      (show |sin a| < 1 / 4 by rw [hs, abs_of_pos hz']; linarith),
      continuousAt_const.eventually_lt (continuous_const.mul continuous_cos).continuousAt hc]
      with φ h1 h2
    exact straighten_axialPoint_one h1.le (edgeSide_sq c) h2
  have h5 : (fun q => liftBelow f g (straighten q)) =ᶠ[𝓝 (axialPoint a 1 (rectangleSide t))]
      levelMap g id ∘ straighten := by
    have hz2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    have h2 : axialPoint a 1 (rectangleSide t) 2 = sin (1 / 32) := (one_mul _).trans hs
    filter_upwards [continuousAt_const.eventually_lt hz2.continuousAt (h2 ▸ hz'),
      hz2.continuousAt.eventually_lt (continuousAt_const (y := (1 / 16 : ℝ)))
        (by rw [h2]; linarith)] with q h1 h2
    exact (if_neg h1.not_gt).trans (if_pos h2)
  rw [e, Canon.tangentMap_eq_of_eventuallyEq h5, tangentMap_comp_spaceFramedPoint
    (contDiff_levelMap g.contDiff contDiff_id).contMDiff hd, map_neg,
    (hd.comp_hasDerivAt a h3).unique h4, ← neg_smul, tangentMap_levelMap g.contDiff contDiff_id,
    deriv_id, mul_one, straighten_axialPoint_one (by rw [hs, abs_of_pos hz']; linarith)
      (edgeSide_sq c) hc, hs]

/-! ### The thickened annulus of the top edge -/

/-- The thickened annulus about `(0, -1)` that the top edge of an outline crosses. -/
def edgeChart (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (ε : ℝ) (c : Bool) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  levelMap (g ∘ annulusPoint (edgeSide c)) fun z => sin (1 / 32) + ε * arctan z

theorem tangentMap_edgeChart (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (ε : ℝ) (c : Bool)
    (q : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (edgeChart g ε c) (spaceFramedPoint q (a • vertical)) =
      spaceFramedPoint (edgeChart g ε c q) ((a * (ε * (1 / (1 + q 2 ^ 2)))) • vertical) := by
  rw [edgeChart, tangentMap_levelMap (g.contDiff.comp (contDiff_annulusPoint _))
    (contDiff_const.add (contDiff_const.mul contDiff_arctan)),
    (((hasDerivAt_arctan (q 2)).const_mul ε).const_add _).deriv]

theorem abs_edgeChart_sub_lt (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) (c : Bool)
    (q : EuclideanSpace ℝ (Fin 3)) : |edgeChart g ε c q 2 - sin (1 / 32)| < 2 * ε := by
  have h : edgeChart g ε c q 2 - sin (1 / 32) = ε * arctan (q 2) := add_sub_cancel_left _ _
  rw [h, abs_mul, abs_of_pos hε, mul_comm]
  have : |arctan (q 2)| < 2 := abs_lt.2 ⟨by linarith [neg_pi_div_two_lt_arctan (q 2), pi_le_four],
    by linarith [arctan_lt_pi_div_two (q 2), pi_le_four]⟩
  gcongr

/-- In the coordinates of the annulus the twisted top edge is the strand over the cut-off of the
twist. -/
theorem tangentMap_rectanglePoint_twist (c : Bool) {ε : ℝ} (hε : 0 < ε) (j : ℤ) {t s : ℝ}
    (ht : cos (2 * π * t) ≤ -(4 / 5)) (hs : rectangleSide t + 1 = edgeDist s) :
    tangentMap (𝓡 3) (𝓡 3)
        (fun q => liftBelow f ((planeTwist (0, -1) (2 * j)).trans g) (straighten q))
        (rectanglePoint (topAngle c) t) =
      tangentMap (𝓡 3) (𝓡 3) (edgeChart g ε c) (spaceFramedPoint
        !₂[j * twistCutoff (1 + edgeDist s ^ 2), s, 0] ((-cos (topAngle c) / ε) • vertical)) := by
  have h1 : (edgeSide c, rectangleSide t) = annulusPoint (edgeSide c) (0, s) := by
    simp [annulusPoint, ← hs]
  have h2 := planeTwist_annulusPoint (edgeSide c) 0 s j
  rw [edgeSide_sq, zero_add, ← h1] at h2
  have h3 : levelMap ((planeTwist (0, -1) (2 * j)).trans g) id
      !₂[edgeSide c, rectangleSide t, sin (1 / 32)] =
        edgeChart g ε c !₂[j * twistCutoff (1 + edgeDist s ^ 2), s, 0] := by
    ext i
    fin_cases i <;> simp [edgeChart, levelMap, h2]
  rw [tangentMap_rectanglePoint c ht, tangentMap_edgeChart, h3]
  congr 2
  simp [hε.ne']

/-- The distances between `1 / 2` and `1` belong to positions in the annulus. -/
theorem exists_edgeDist_eq {y : ℝ} (h : y ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, y = edgeDist s := by
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (show -(1 / 2) ≤ (1 / 2 : ℝ) by norm_num)
    contDiff_edgeDist.continuous.continuousOn (by rwa [edgeDist_half, edgeDist_neg_half])
  exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, e.symm⟩

/-- **Outlines and their full twists as strands**: the part off the annulus is the same. -/
theorem exists_outline_eq (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (c : Bool) {ε : ℝ} (hε : 0 < ε)
    (hε' : 2 * ε ≤ sin (1 / 32)) :
    ∃ C, Disjoint (Bundle.TotalSpace.proj '' C) (edgeChart g ε c '' {q | |q 1| < 1 ∧ |q 2| < 1}) ∧
      ∀ j : ℤ, outline f ((planeTwist (0, -1) (2 * j)).trans g) (topAngle c) =
        C ∪ annularStrand (𝓡 3) (edgeChart g ε c) (-cos (topAngle c) / ε)
          fun s => j * twistCutoff (1 + edgeDist s ^ 2) := by
  set J : Set ℝ := {t | cos (2 * π * t) ≤ -(4 / 5) ∧
    ∃ s ∈ Ioo (-1 : ℝ) 1, rectangleSide t + 1 = edgeDist s}
  have hsin := sin_lt (show (0 : ℝ) < 1 / 32 by norm_num)
  have hy : ∀ t, 0 < rectangleSide t + 1 := fun t => by
    rw [rectangleSide]
    linarith [(abs_le.1 (abs_roundedSign_le (sin (2 * π * t)))).1]
  have hv : ∀ t, (rectanglePoint (topAngle c) t).proj 2 = sin (rectangleAngle (topAngle c) t) :=
    fun t => one_mul _
  have hx : ∀ t, sin (rectangleAngle (topAngle c) t) ∈ Icc (0 : ℝ) (1 / 4) →
      straighten (rectanglePoint (topAngle c) t).proj 0 ^ 2 = 1 := fun t h =>
    straighten_axialPoint_zero_sq (abs_le.2 ⟨by linarith [h.1], h.2⟩) _
  refine ⟨(fun t => tangentMap (𝓡 3) (𝓡 3) (fun q => liftBelow f g (straighten q))
    (rectanglePoint (topAngle c) t)) '' Jᶜ, ?_, fun j => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨q, ⟨h1, -⟩, e⟩
    replace e : edgeChart g ε c q =
      liftBelow f g (straighten (rectanglePoint (topAngle c) t).proj) := e
    have h2 := abs_lt.1 (abs_edgeChart_sub_lt g hε c q)
    rw [e, liftBelow_apply_two, straighten_apply_two, hv] at h2
    have h3 : 0 < (rectanglePoint (topAngle c) t).proj 2 := by
      rw [hv]
      linarith
    have h4 : (rectanglePoint (topAngle c) t).proj 2 < 1 / 16 := by
      rw [hv]
      linarith
    simp only [liftBelow, straighten_apply_two, h3.not_gt, h4, if_true, if_false] at e
    have h5 : annulusPoint (edgeSide c) (q 0, q 1) =
        (straighten (rectanglePoint (topAngle c) t).proj 0, rectangleSide t) := g.injective
      (Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e))
    have h6 := annulusPoint_sq (edgeSide c) (q 0, q 1)
    rw [hv] at h3 h4
    rw [h5, edgeSide_sq, hx t ⟨h3.le, by linarith⟩, add_right_inj] at h6
    have h7 := (sq_eq_sq₀ (hy t).le (by linarith [(edgeDist_mem (q 1)).1])).1 h6
    exact ht ⟨cos_le_of_rectangleSide h7 h3.le, q 1, abs_lt.1 h1, h7⟩
  · rw [outline, ← image_univ, ← compl_union_self J, image_union]
    refine congrArg₂ _ (image_congr fun t ht => tangentMap_liftBelow_eq fun h =>
      planeTwist_trans_eventuallyEq j ?_) (Subset.antisymm ?_ ?_)
    · rw [hv] at h
      have h1 : rectangleSide t + 1 ∉ Icc (1 / 2 : ℝ) 1 := fun h2 => by
        obtain ⟨s, hs, e⟩ := exists_edgeDist_eq h2
        exact ht ⟨cos_le_of_rectangleSide e h.1, s, hs, e⟩
      have h2 := hy t
      change (straighten _ 0 - 0) ^ 2 + (rectangleSide t - -1) ^ 2 < 5 / 4 ∨
        2 < (straighten _ 0 - 0) ^ 2 + (rectangleSide t - -1) ^ 2
      rw [sub_zero, hx t h, sub_neg_eq_add]
      rcases lt_or_ge (rectangleSide t + 1) (1 / 2) with h3 | h3
      · exact .inl (by nlinarith)
      · exact .inr (by nlinarith [not_le.1 fun h4 => h1 ⟨h3, h4⟩])
    · rintro _ ⟨t, ⟨ht, s, hs, e⟩, rfl⟩
      exact ⟨s, hs, (tangentMap_rectanglePoint_twist c hε j ht e).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, e⟩ := exists_rectangleSide_eq s
      exact ⟨t, ⟨ht, s, hs, e⟩, tangentMap_rectanglePoint_twist c hε j ht e⟩

/-- The rings in the middle of the annulus are the same for both top edges. -/
theorem annularRing_edgeChart (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (ε b h : ℝ) (c : Bool) :
    annularRing (𝓡 3) (edgeChart g ε c) b 0 h = annularRing (𝓡 3) (edgeChart g ε false) b 0 h := by
  cases c
  · rfl
  have h0 : edgeDist 0 = 3 / 4 := by simp [edgeDist]
  have hs : √(1 - (-(7 / 25)) ^ 2) = 24 / 25 := by
    rw [show (1 - (-(7 / 25)) ^ 2 : ℝ) = (24 / 25) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h1 : ∀ t, annulusPoint (edgeSide true) (t, 0) =
      annulusPoint (edgeSide false) (t + arccos (-(7 / 25)) / (2 * π), 0) := fun t => by
    simp only [annulusPoint, edgeSide, mul_add, mul_div_cancel₀ _ two_pi_pos.ne', h0, cos_add,
      sin_add, sin_arccos, hs, cos_arccos (show (-1 : ℝ) ≤ -(7 / 25) by norm_num) (by norm_num)]
    ext <;> ring
  refine Eq.trans (congrArg range (funext fun t => ?_))
    ((Equiv.addRight (arccos (-(7 / 25)) / (2 * π))).surjective.range_comp _)
  have h2 : edgeChart g ε true !₂[t, 0, h] = edgeChart g ε false
      !₂[t + arccos (-(7 / 25)) / (2 * π), 0, h] := by
    ext i
    fin_cases i <;> simp [edgeChart, levelMap, h1]
  rw [comp_apply, tangentMap_edgeChart, tangentMap_edgeChart, h2]
  rfl

/-- Near the plane the tubes round the caps lie over small neighbourhoods of the feet. -/
theorem sq_le_of_capDistSq_le {q : EuclideanSpace ℝ (Fin 3)} (hz : |q 2| ≤ 1 / 4)
    (h : capDistSq q ≤ 1 / 6400) : (q 0 ^ 2 - 1) ^ 2 ≤ 1 / 1296 ∧ (q 1 ^ 2 - 1) ^ 2 ≤ 1 / 1296 := by
  obtain ⟨w, rfl⟩ : ∃ w, straighten w = q := ⟨_, straighten.apply_symm_apply q⟩
  rw [capDistSq, Diffeomorph.symm_apply_apply] at h
  rw [straighten_apply_two] at hz
  have h1 := verticalStretch_sq hz
  have h2 : straighten w 0 = verticalStretch (w 2) * w 0 := rfl
  have hz2 : w 2 ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_abs (w 2), abs_nonneg (w 2)]
  have hr := sq_sqrt (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 2)))
  set r := √(w 0 ^ 2 + w 2 ^ 2)
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' (show (r - 1) ^ 2 ≤ (1 / 80) ^ 2 by nlinarith)
    (by norm_num)
  obtain ⟨h5, h6⟩ := abs_le_of_sq_le_sq' (show (|w 1| - 1) ^ 2 ≤ (1 / 80) ^ 2 by nlinarith)
    (by norm_num)
  have h7 : (straighten w 0 ^ 2 - 1) * (1 - w 2 ^ 2) = r ^ 2 - 1 := by
    rw [h2, hr]
    linear_combination w 0 ^ 2 * h1
  have h8 : r ^ 2 - 1 ≤ 161 / 6400 := by nlinarith
  have h9 : -(161 / 6400) ≤ r ^ 2 - 1 := by nlinarith
  rw [straighten_apply_one, ← sq_abs (w 1), show (1 / 1296 : ℝ) = (1 / 36) ^ 2 by norm_num]
  constructor <;> refine sq_le_sq' ?_ ?_ <;> nlinarith

/-- The thickened annulus is off the tubes round the caps. -/
theorem lt_capDistSq_edgeChart (hg : IsFootFixing g) {ε : ℝ} (hε : 0 < ε)
    (hε' : 2 * ε ≤ sin (1 / 32)) (c : Bool) (q : EuclideanSpace ℝ (Fin 3)) :
    1 / 6400 < capDistSq (edgeChart g ε c q) := by
  by_contra! h
  have h0 := abs_lt.1 (abs_edgeChart_sub_lt g hε c q)
  have hs := sin_lt (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨h1, h2⟩ := sq_le_of_capDistSq_le (abs_le.2 ⟨by linarith, by linarith⟩) h
  have key : ∀ {x : ℝ}, (x ^ 2 - 1) ^ 2 ≤ 1 / 1296 →
      ∃ e : ℝ, e ^ 2 = 1 ∧ (x - e) ^ 2 ≤ 1 / 200 := fun {x} hx => by
    rcases le_total 0 x with h | h
    · exact ⟨1, one_pow 2, by nlinarith [mul_nonneg (sq_nonneg (x - 1)) h]⟩
    · exact ⟨-1, by norm_num, by nlinarith [mul_nonneg (sq_nonneg (x + 1)) (neg_nonneg.2 h)]⟩
  obtain ⟨e₁, he₁, h3⟩ := key h1
  obtain ⟨e₂, he₂, h4⟩ := key h2
  have h5 : (edgeChart g ε c q 0, edgeChart g ε c q 1) = annulusPoint (edgeSide c) (q 0, q 1) :=
    g.injective (hg.eq_self _ (e₁, e₂) ⟨he₁, he₂⟩ (by dsimp only; linarith))
  have h6 := annulusPoint_sq (edgeSide c) (q 0, q 1)
  rw [← h5, edgeSide_sq] at h6
  have h7 := edgeDist_mem (q 1)
  have h8 : 1 / 16 < edgeDist (q 1) ^ 2 := by nlinarith [h7.1]
  have h9 : edgeDist (q 1) ^ 2 < 25 / 16 := by nlinarith [h7.1, h7.2]
  obtain ⟨h10, h11⟩ := abs_le_of_sq_le_sq' (h1.trans_eq (show _ = (1 / 36 : ℝ) ^ 2 by norm_num))
    (by norm_num)
  dsimp only at h6
  rcases le_total 0 (edgeChart g ε c q 1) with h | h
  · nlinarith
  · nlinarith [mul_nonneg (sq_nonneg (edgeChart g ε c q 1 + 1))
      (show 0 ≤ edgeChart g ε c q 1 ^ 2 - 2 * edgeChart g ε c q 1 by nlinarith)]

variable {R : Type*} [CommRing R] {K : Canon.Knot}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- A ring in the middle of the annulus, off the height of the top edge, may be added to a link
that is off the annulus. -/
theorem isLinkIn_union_annularRing (hg : IsFootFixing g)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {ε : ℝ} (hε : 0 < ε)
    (hε' : 2 * ε ≤ sin (1 / 32)) (hSε : ∀ v ∈ S, ∀ c q, v.proj ≠ edgeChart g ε c q) {h : ℝ}
    (hh : h ≠ 0) : IsLinkIn (lowerRegion ∪ upperRegion)
      (S ∪ annularRing (𝓡 3) (edgeChart g ε false) 1 0 h) := by
  obtain ⟨X, hX, hXY⟩ := hS
  obtain ⟨X', hX'⟩ := (isAnnularChart_levelMap hg.det_pos (edgeSide false) (sin (1 / 32))
    hε).exists_support_union_ring (b := 1) (t := 0) (h := h) one_ne_zero (L := X) (by
      rintro x ⟨v, hv, e⟩
      exact hSε v (hX ▸ hv) false _ e)
  refine ⟨X', by rw [hX', hX]; rfl, ?_⟩
  rw [FramedLink.image, hX', image_union]
  refine union_subset hXY ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  show edgeChart g ε false !₂[x, 0, h] ∈ lowerRegion ∪ upperRegion
  have h1 := lt_capDistSq_edgeChart hg hε hε' false !₂[x, 0, h]
  have h2 : edgeChart g ε false !₂[x, 0, h] 2 = sin (1 / 32) + ε * arctan h := rfl
  have h3 := (abs_lt.1 (abs_edgeChart_sub_lt g hε false !₂[x, 0, h])).1
  rcases hh.lt_or_gt with hh | hh
  · refine .inl ⟨by linarith, ?_, h1⟩
    linarith [mul_neg_of_pos_of_neg hε (arctan_zero ▸ arctan_strictMono hh)]
  · refine .inr ⟨?_, h1⟩
    linarith [mul_pos hε (arctan_zero ▸ arctan_strictMono hh)]

/-- A full twist of the top edge beside a link off the annulus and a link `E` below the plane. -/
theorem smul_spaceClass_outline (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {ε : ℝ} (hε : 0 < ε)
    (hε' : 2 * ε ≤ sin (1 / 32)) (hSε : ∀ v ∈ S, ∀ c q, v.proj ≠ edgeChart g ε c q) (c : Bool)
    {E : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} (hE : ∀ v ∈ E, v.proj 2 < 0)
    (hE' : ∀ g' : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), IsFootFixing g' →
      IsLinkIn (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ (outline f g' (topAngle c) ∪ E))
    {j : ℤ} (hj : j = 1 ∨ j = -1) :
    ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • spaceClass K R A
        (outline f ((planeTwist (0, -1) (2 * j)).trans g) (topAngle c) ∪ E ∪ S) =
      (A : R) • spaceClass K R A (outline f g (topAngle c) ∪ E ∪
          (S ∪ annularRing (𝓡 3) (edgeChart g ε false) 1 0 (j / 2))) -
        (↑A⁻¹ : R) • spaceClass K R A (outline f g (topAngle c) ∪ E ∪
          (S ∪ annularRing (𝓡 3) (edgeChart g ε false) 1 0 (-j / 2))) := by
  obtain ⟨C, hC, hout⟩ := exists_outline_eq f g c hε hε'
  obtain ⟨hη, h₀, h₁⟩ := twistCutoff_edgeDist
  have h0 := hout 0
  rw [show (planeTwist (0, -1) (2 * 0)).trans g = g from
    Diffeomorph.ext fun p => congrArg g (twistFun_zero _ p)] at h0
  simp only [Int.cast_zero, zero_mul] at h0
  change _ = C ∪ annularStrand (𝓡 3) _ _ 0 at h0
  have u1 : ∀ T, C ∪ T ∪ E ∪ S = C ∪ E ∪ S ∪ T := fun T => by ac_rfl
  have u2 : ∀ T U, C ∪ T ∪ E ∪ (S ∪ U) = C ∪ E ∪ S ∪ T ∪ U := fun T U => by ac_rfl
  have hlink : ∀ g', IsFootFixing g' → ∀ T, IsLinkIn (lowerRegion ∪ upperRegion) T →
      IsLinkIn K.1.imageᶜ (outline f g' (topAngle c) ∪ E ∪ T) := fun g' hg' T hT =>
    ((hE' g' hg').union hT (disjoint_left.2 fun q h h' => h (.inr h'))).mono (union_subset
      (compl_subset_compl.2 subset_union_left) fun q hq h =>
        disjoint_left.1 (disjoint_platSet hf.image_quarterTurn_trans) (hK ▸ h) hq)
  have hz : ∀ q, 0 < edgeChart g ε c q 2 := fun q => by
    linarith [(abs_lt.1 (abs_edgeChart_sub_lt g hε c q)).1]
  rw [← annularRing_edgeChart g ε 1 _ c, ← annularRing_edgeChart g ε 1 _ c, h0, hout, u1, u2, u2]
  refine smul_spaceClass_strand A (isAnnularChart_levelMap hg.det_pos _ _ hε) (fun q hq => ?_) ?_ hη
    h₀ h₁ (div_ne_zero (neg_ne_zero.2 (right_ne_zero_of_mul (edgeSide_mul_cos_pos c).ne')) hε.ne')
    one_ne_zero (fun i => ?_) (fun h hh => ?_) hj
  · have h5 := lt_capDistSq_edgeChart hg hε hε' c q
    obtain ⟨w, ⟨hw, hw'⟩, e⟩ :=
      (mem_platSet_iff_of_nonneg hf.image_quarterTurn_trans (hz q).le).1 (hK ▸ hq)
    rw [← e, capDistSq, Diffeomorph.symm_apply_apply, hw, sqrt_one,
      (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hw')] at h5
    norm_num at h5
  · rw [image_union, image_union, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hC, disjoint_left.2 ?_⟩, disjoint_left.2 ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ ⟨q, -, e⟩
      exact (hz q).not_gt ((show edgeChart g ε c q = v.proj from e) ▸ hE v hv)
    · rintro _ ⟨v, hv, rfl⟩ ⟨q, -, e⟩
      exact hSε v hv c q e.symm
  · have h := hlink _ ((isFootFixing_planeTwist true (even_two_mul i)).trans hg) _ hS
    rwa [bandCentre, if_pos rfl, hout, u1] at h
  · have h := hlink g hg _ (isLinkIn_union_annularRing hg hS hε hε' hSε hh)
    rwa [← annularRing_edgeChart _ _ _ _ c, h0, u2] at h

/-- **A full twist of the top edges.** -/
theorem exists_cuffedClass_twist (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {k : ℤ} (hk : k = 2 ∨ k = -2) :
    ∃ S₁ S₂, IsLinkIn (lowerRegion ∪ upperRegion) S₁ ∧ IsLinkIn (lowerRegion ∪ upperRegion) S₂ ∧
      ∀ c, ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
          cuffedClass K A f ((planeTwist (0, -1) k).trans g) c S =
        (A : R) • cuffedClass K A f g c S₁ - (↑A⁻¹ : R) • cuffedClass K A f g c S₂ := by
  obtain ⟨ε, hε, hε', hSε⟩ : ∃ ε > 0, 2 * ε ≤ sin (1 / 32) ∧
      ∀ v ∈ S, ∀ c q, v.proj ≠ edgeChart g ε c q := by
    have h1 : sin (1 / 32) ∉
        (fun q : EuclideanSpace ℝ (Fin 3) => q 2) '' (Bundle.TotalSpace.proj '' S) := by
      rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
      exact (hS.proj_mem hv).elim (fun h => h.2.1.ne e) fun h => h.1.ne' e
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1
      (hS.isCompact.image (by fun_prop)).isClosed.isOpen_compl _ h1
    refine ⟨min (δ / 2) (sin (1 / 32) / 2), lt_min (half_pos hδ) (half_pos sin_inv_pos), ?_,
      fun v hv c q e => ?_⟩
    · linarith [min_le_right (δ / 2) (sin (1 / 32) / 2)]
    · refine h2 ?_ ⟨_, ⟨v, hv, rfl⟩, congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e⟩
      rw [Metric.mem_ball, Real.dist_eq]
      refine (abs_edgeChart_sub_lt g (lt_min (half_pos hδ) (half_pos sin_inv_pos)) c q).trans_le ?_
      linarith [min_le_left (δ / 2) (sin (1 / 32) / 2)]
  have h₀ := fun c j => smul_spaceClass_outline (R := R) (E := ∅) (j := j) A hf hg hK hS hε hε'
    hSε c (fun v hv => hv.elim) fun g' hg' => by
      rw [union_empty]
      exact (isLinkIn_outline hf hg' hK c).1
  have h₁ := fun c j => smul_spaceClass_outline (R := R) (E := baseCuff) (j := j) A hf hg hK hS hε
    hε' hSε c (by rintro _ ⟨t, rfl⟩; exact (baseCuffPoint_apply_two t).2) fun g' hg' =>
      (isLinkIn_outline hf hg' hK c).2
  simp only [union_empty] at h₀
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ k = 2 * j :=
    hk.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
  have hring := fun h : ℝ => isLinkIn_union_annularRing hg hS hε hε' hSε (h := h)
  refine ⟨_, _, hring (j / 2) (by simp; lia), hring (-j / 2) (by simp; lia), fun c => ?_⟩
  simp only [cuffedClass]
  linear_combination (norm := module) ((A : R) ^ 3 + (↑A⁻¹ : R) ^ 3) • h₀ c j hj - h₁ c j hj

end Canon.PlatModel

end
