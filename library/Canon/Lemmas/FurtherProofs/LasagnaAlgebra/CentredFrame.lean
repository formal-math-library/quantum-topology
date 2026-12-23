/-
Frames of diagrams whose balls are centred on the two sides of `x₀ = 0`.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.PartedSurface
import Canon.Lemmas.Lasagna.GlTwo.Coned.Setup
import Canon.Lemmas.Lasagna.GlTwo.Coned.AxialView
import Canon.Lemmas.Lasagna.GlTwo.Split.View

/-!
# Centred frames

When the balls of a diagram are the balls of radius `1/4` about centres of split diagrams, the
ball seen as it is, in affine coordinates, keeps the two sides of the plane `x₀ = 0`: the map of a
setup sends each side of space to its side.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.centredFrame`: the frame;
* `inSplitHemisphere_coneMap_iff`: the sides are kept;
* `centredFrame_place_snd`: all centres are seen at one height.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric
open Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem inSplitHemisphere_iff (b : Bool) (y : E4) :
    InSplitHemisphere b y ↔ 0 < if b then y 0 else -y 0 := by
  simp only [InSplitHemisphere, splitCentre, PiLp.inner_apply, Fin.sum_univ_four,
    RCLike.inner_apply, conj_trivial]
  cases b <;> simp
  all_goals constructor <;> intro h <;> linarith

theorem inSplitHemisphere_not {b : Bool} {y : E4} (h : InSplitHemisphere b y) :
    ¬ InSplitHemisphere (!b) y := by
  rw [inSplitHemisphere_iff] at h ⊢
  cases b <;> simp at h ⊢ <;> linarith

/-- The view keeps the sides. -/
theorem inSplitHemisphere_spaceToBall_iff (b : Bool) (z : R3 × ℝ) :
    InSplitHemisphere b (spaceToBall z) ↔ 0 < sideCoord b z.1 := by
  have hD : 0 < 2 / modelDenom z := div_pos two_pos (zero_lt_one.trans_le (one_le_modelDenom z))
  have h0 : spaceToBall z 0 = 2 / modelDenom z * z.1 0 := by
    rw [spaceToBall_eq, spaceTime_symm_apply]
    simp [Knot.mirrorMap_apply]
  rw [inSplitHemisphere_iff, h0]
  cases b <;> simp only [sideCoord, Bool.false_eq_true, if_false, if_true, ← mul_neg]
  all_goals exact mul_pos_iff_of_pos_left hD

theorem inSplitHemisphere_splitCentre (b : Bool) : InSplitHemisphere b (splitCentre b) := by
  show 0 < ⟪splitCentre b, splitCentre b⟫
  rw [inner_splitCentre_self]
  norm_num

/-- A point near the centre of a side is on the side. -/
theorem inSplitHemisphere_centre_add (b : Bool) {q : E4} (hq : ‖q‖ < 2) :
    InSplitHemisphere b (splitCentre b + (1 / 4 : ℝ) • q) := by
  have h := abs_real_inner_le_norm (splitCentre b) q
  rw [norm_splitCentre] at h
  show 0 < ⟪splitCentre b, splitCentre b + (1 / 4 : ℝ) • q⟫
  rw [inner_add_right, inner_smul_right, inner_splitCentre_self]
  linarith [(abs_le.1 h).1]

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)
  (σ : ι → Bool) (hc : ∀ i, ∀ q ∈ closedBall (0 : E4) 1,
    (D.ball i).toFun q = splitCentre (σ i) + (1 / 4 : ℝ) • q)

/-- **The frame of affine coordinates.** -/
def centredFrame : BallFrame ℝ D :=
  frameOf D BallChange.still fun i => affineChange (D.ball i) (splitCentre (σ i)) (hc i)

theorem centredFrame_view (x : ℝ × (R3 × ℝ)) :
    (centredFrame D σ hc).view.toFun x = spaceToBall x.2 :=
  rfl

theorem centredFrame_coord {i : ι} {u : ℝ} {q : E4}
    (hq : (u, q) ∈ ((centredFrame D σ hc).chart i).source) :
    (centredFrame D σ hc).coord i (u, q) = splitCentre (σ i) + (1 / 4 : ℝ) • q := by
  refine (coord_frameOf D _ _ i (u, q)).trans ?_
  show (D.ball i).toFun ((ballChart (D.ball i)).symm _) = _
  rw [← (ballChart_spec (D.ball i)).1]
  exact (ballChart (D.ball i)).right_inv hq.1

theorem centredFrame_middle (i : ι) (u : ℝ) :
    (centredFrame D σ hc).middle i u = splitCentre (σ i) := by
  rw [BallFrame.middle, centredFrame_coord D σ hc ((centredFrame D σ hc).mem_source' i u 0 (by simp))]
  simp

theorem centredFrame_output_pole (u : ℝ) :
    (centredFrame D σ hc).view.output u Pole.pole = Pole.pole :=
  rfl

/-- The place over a centre is on its side. -/
theorem sideCoord_centredFrame_place (i : ι) (u : ℝ) :
    0 < sideCoord (σ i) ((centredFrame D σ hc).place i u).1 := by
  have h := ((centredFrame D σ hc).place_spec i u).2
  rw [centredFrame_view, centredFrame_middle] at h
  rw [← inSplitHemisphere_spaceToBall_iff, h]
  exact inSplitHemisphere_splitCentre _

/-- **All centres are seen at one height.** -/
theorem centredFrame_place_snd (i j : ι) (u : ℝ) :
    ((centredFrame D σ hc).place i u).2 = ((centredFrame D σ hc).place j u).2 := by
  have hn : ∀ b, ‖splitCentre b‖ < 1 := fun b => by rw [norm_splitCentre]; norm_num
  have h : ∀ i, pressTime ((centredFrame D σ hc).place i u).2 =
      pressTime (ballToSpace (splitCentre false)).2 := fun i => by
    have e : (centredFrame D σ hc).place i u = ballToSpace (splitCentre (σ i)) := by
      rw [BallFrame.place, centredFrame_middle]
      rfl
    have key : ∀ b, pressTime (ballToSpace (boost 0 (splitCentre b))).2 = _ := fun b =>
      pressTime_ballToSpace_boost (h := 0) (by norm_num) (hn b)
    simp only [boost_zero] at key
    rw [e, key, key, norm_splitCentre, norm_splitCentre, (splitCentre_apply _).2,
      (splitCentre_apply false).2]
  exact strictMonoOn_pressTime.injOn ((centredFrame D σ hc).place_spec i u).1
    ((centredFrame D σ hc).place_spec j u).1 ((h i).trans (h j).symm)

variable {D σ} {Tw : ι → Twist ℝ} (X : ConeSetup (centredFrame D σ hc) Tw)

theorem width_lt_half (i : ι) (p : ℝ) : X.width p < 1 / 2 := by
  have hw := X.isWidth'.pos p
  set q : E4 := (2 * (1 + 2 * X.width p)) • splitCentre (σ i)
  have hq : ‖q‖ = 1 + 2 * X.width p := by
    rw [norm_smul, norm_splitCentre, Real.norm_of_nonneg (by linarith)]
    ring
  obtain ⟨hs, hlt⟩ := X.isWidth'.mem i p q hq.le
  rw [centredFrame_coord D σ hc hs, smul_smul,
    show ∀ (t : ℝ) (c : E4), c + t • c = (1 + t) • c from fun t c => by rw [add_smul, one_smul]]
    at hlt
  rw [norm_smul, norm_splitCentre, Real.norm_of_nonneg (by linarith)] at hlt
  linarith

/-- The collars are on the sides of their centres. -/
theorem inSplitHemisphere_of_mem_collarDom {i : ι} {p : ℝ} {y : E4}
    (hy : (p, y) ∈ collarDom (centredFrame D σ hc) X.width i) : InSplitHemisphere (σ i) y := by
  have e := (centredFrame D σ hc).coord_coordInv i hy.1
  rw [centredFrame_coord D σ hc (X.isWidth'.mem i p _ hy.2.le).1] at e
  rw [← e]
  refine inSplitHemisphere_centre_add _ (hy.2.trans_le ?_)
  show 1 + 2 * X.width p ≤ 2
  linarith [width_lt_half hc X i p]

/-- A point seen in a collar is mapped into that collar. -/
theorem coneMap_mem_collarDom {i : ι} {q : ℝ × (R3 × ℝ)}
    (hi : (q.1, (centredFrame D σ hc).view.toFun q) ∈
      collarDom (centredFrame D σ hc) X.width i) :
    (q.1, X.coneMap q) ∈ collarDom (centredFrame D σ hc) X.width i := by
  have hb : (q.1, X.bent q) ∈ collarDom (centredFrame D σ hc) X.width i := by
    by_cases h : ∃ j, X.IsNear j q
    · obtain ⟨j, hj⟩ := h
      obtain rfl := X.isWidth'.eq_of_mem (X.view_of_near hj).1 hi
      rw [X.bent_of_near hj]
      exact X.straightMap_coord_mem hj
    · rwa [ConeSetup.bent, dif_neg h]
  rw [ConeSetup.coneMap, X.isWidth'.collapse_eq hb]
  refine X.isWidth'.coord_mem ?_
  by_cases h0 : (centredFrame D σ hc).coordInv i (q.1, X.bent q) = 0
  · have : radialPush X.width (q.1, (0 : E4)) = 0 := by simp [radialPush]
    rw [h0, this, norm_zero]
    linarith [X.isWidth'.pos q.1]
  · exact X.isWidth'.norm_push_lt hb.2 h0

/-- A point seen in no collar is mapped to its view. -/
theorem coneMap_eq_view {q : ℝ × (R3 × ℝ)}
    (h : ∀ i, (q.1, (centredFrame D σ hc).view.toFun q) ∉
      collarDom (centredFrame D σ hc) X.width i) :
    X.coneMap q = (centredFrame D σ hc).view.toFun q := by
  rw [X.coneMap_of_far fun i hi => h i (X.view_of_near hi).1, collapse,
    dif_neg fun ⟨i, hi⟩ => h i hi]

/-- **The map keeps the sides.** -/
theorem inSplitHemisphere_coneMap_iff (b : Bool) (q : ℝ × (R3 × ℝ)) :
    InSplitHemisphere b (X.coneMap q) ↔ 0 < sideCoord b q.2.1 := by
  rw [← inSplitHemisphere_spaceToBall_iff, ← centredFrame_view D σ hc q]
  by_cases h : ∃ i, (q.1, (centredFrame D σ hc).view.toFun q) ∈
      collarDom (centredFrame D σ hc) X.width i
  · obtain ⟨i, hi⟩ := h
    have h₁ := inSplitHemisphere_of_mem_collarDom hc X hi
    have h₂ := inSplitHemisphere_of_mem_collarDom hc X (coneMap_mem_collarDom hc X hi)
    rcases eq_or_ne b (σ i) with rfl | hne
    · exact iff_of_true h₂ h₁
    · obtain rfl : b = !σ i := by cases b <;> cases h : σ i <;> simp_all
      exact iff_of_false (inSplitHemisphere_not h₂) (inSplitHemisphere_not h₁)
  · rw [coneMap_eq_view hc X (not_exists.1 h)]

end FurtherProofs.LasagnaAlgebra

end
