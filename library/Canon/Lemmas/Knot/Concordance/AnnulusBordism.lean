/-
The annulus of a height function on the periodic strip, as a bordism with a Morse function.
-/
import Canon.Lemmas.Knot.Concordance.Height
import Canon.Bordism.Morse
import Canon.Bordism.Circle
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Morse

/-!
# The annulus of a height function on the periodic strip

The parameter plane of a concordance covers the annulus `[0, 1] × S¹`, which is the cylinder
over the circle, a bordism from the circle to itself.  This file carries a height function `g`
on the periodic strip (`Knot.IsAnnulusHeight`) over to the annulus, where the theory of Morse
functions adapted to a bordism and of their slicings applies.

## Main definitions

* `Knot.annulusPoint p`: the point of the annulus with parameters `p = (t, u)`: height `u`, cut
  off to `[0, 1]`, and angle `exp (i t)`.
* `Knot.annulusLift t₀ w`: the parameters of the point `w` of the annulus whose first coordinate
  lies in `(t₀ - π, t₀ + π]`.
* `Knot.annulusFun g`: the function on the annulus induced by a function `g` on the plane.
* `Knot.IsAnnulusHeight.adaptedMorseFunction`: for a height function `g` whose critical points
  are non-degenerate and have distinct values up to deck translations, the induced function as
  a Morse function adapted to the cylinder over the circle.

## Main results

* `Knot.exists_eq_add_deck_of_annulusPoint_eq`: two points of the closed strip with the same
  image in the annulus differ by a deck translation.
* `Knot.IsAnnulusHeight.isCriticalPoint_annulusFun_annulusPoint_iff`,
  `Knot.IsAnnulusHeight.morseIndex_annulusFun_annulusPoint`: the critical points of the induced
  function are the images of the critical points of `g`, with the Morse index of the Hessian
  of `g`.
-/


open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Knot

open BordismB

/-- The point of the annulus `[0, 1] × S¹`, the cylinder over the circle, with the parameters
`p = (t, u)`: its height is `u`, cut off to `[0, 1]`, and its angle is `exp (i t)`. -/
def annulusPoint (p : ℝ × ℝ) : (cylinder circle).carrier :=
  (cylinderDiffeomorph circle).symm
    (projIcc (0 : ℝ) 1 zero_le_one p.2, (Circle.exp p.1 : Circle))

/-- The angle of a point of the annulus `[0, 1] × S¹`. -/
def annulusAngle (w : (cylinder circle).carrier) : Circle :=
  (cylinderDiffeomorph circle w).2

/-- The lift of a point of the annulus to the parameter plane whose first coordinate lies in
`(t₀ - π, t₀ + π]`. -/
def annulusLift (t₀ : ℝ) (w : (cylinder circle).carrier) : ℝ × ℝ :=
  (Complex.arg ((annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀, cylinderHeight circle w)

/-- Every lift of a point of the annulus is a point of the plane over it. -/
theorem annulusPoint_annulusLift (t₀ : ℝ) (w : (cylinder circle).carrier) :
    annulusPoint (annulusLift t₀ w) = w := by
  have h1 : Circle.exp (annulusLift t₀ w).1 = annulusAngle w :=
    Manifold.circleExp_arg_mul_inv_add t₀ (annulusAngle w)
  have h2 : projIcc (0 : ℝ) 1 zero_le_one (annulusLift t₀ w).2 =
      (cylinderDiffeomorph circle w).1 := projIcc_val zero_le_one _
  unfold annulusPoint
  rw [h1, h2]
  exact (cylinderDiffeomorph circle).symm_apply_apply w

/-- The height of the point with parameters `p` of the closed strip is the second parameter. -/
theorem cylinderHeight_annulusPoint {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    cylinderHeight circle (annulusPoint p) = p.2 := by
  have h := cylinderHeight_symm_apply circle (projIcc (0 : ℝ) 1 zero_le_one p.2)
    (Circle.exp p.1 : Circle)
  rw [show annulusPoint p = (cylinderDiffeomorph circle).symm
    (projIcc (0 : ℝ) 1 zero_le_one p.2, (Circle.exp p.1 : Circle)) from rfl, h,
    projIcc_of_mem zero_le_one hp]

/-- The angle of the point with parameters `(t, u)` is `exp (i t)`. -/
theorem annulusAngle_annulusPoint (p : ℝ × ℝ) : annulusAngle (annulusPoint p) = Circle.exp p.1 := by
  unfold annulusAngle annulusPoint
  rw [Diffeomorph.apply_symm_apply]

/-- The second coordinate of a lift is the height. -/
theorem annulusLift_snd (t₀ : ℝ) (w : (cylinder circle).carrier) :
    (annulusLift t₀ w).2 = cylinderHeight circle w := rfl

/-- The lifts of the points of the annulus lie in the closed strip. -/
theorem annulusLift_snd_mem (t₀ : ℝ) (w : (cylinder circle).carrier) :
    (annulusLift t₀ w).2 ∈ Icc (0 : ℝ) 1 := cylinderHeight_mem_Icc circle w

/-- Deck translations do not change the point of the annulus. -/
theorem annulusPoint_add_deck (p : ℝ × ℝ) (k : ℤ) : annulusPoint (p + deck k) = annulusPoint p := by
  unfold annulusPoint
  have h1 : (p + deck k).2 = p.2 := by simp [deck]
  have h2 : Circle.exp (p + deck k).1 = Circle.exp p.1 := by
    have : (p + deck k).1 = p.1 + k * (2 * Real.pi) := by simp [deck]
    rw [this]
    exact (Circle.periodic_exp.int_mul k) p.1
  rw [h1, h2]

/-- Two points of the closed strip with the same image in the annulus differ by a deck
translation. -/
theorem exists_eq_add_deck_of_annulusPoint_eq {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (h : annulusPoint p = annulusPoint q) : ∃ k : ℤ, p = q + deck k := by
  have h2 : p.2 = q.2 := by
    rw [← cylinderHeight_annulusPoint hp, ← cylinderHeight_annulusPoint hq, h]
  have h1 : Circle.exp p.1 = Circle.exp q.1 := by
    rw [← annulusAngle_annulusPoint, ← annulusAngle_annulusPoint, h]
  rw [Circle.exp_eq_exp] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, deck_fst]
    linarith
  · simp [deck, h2]

/-- The lift of the point with parameters `p`, for `p` in the closed strip, is `p` up to a deck
translation. -/
theorem exists_annulusLift_annulusPoint (t₀ : ℝ) {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℤ, annulusLift t₀ (annulusPoint p) = p + deck k :=
  exists_eq_add_deck_of_annulusPoint_eq (annulusLift_snd_mem _ _) hp
    (annulusPoint_annulusLift t₀ _)

/-- The lift centred at `t₀` inverts the parametrization on the part `|t - t₀| < π` of the
closed strip. -/
theorem annulusLift_annulusPoint {t₀ : ℝ} {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (ht : p.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi)) : annulusLift t₀ (annulusPoint p) = p := by
  refine Prod.ext ?_ (cylinderHeight_annulusPoint hp)
  show Complex.arg ((annulusAngle (annulusPoint p) : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀ = p.1
  rw [annulusAngle_annulusPoint]
  exact Manifold.arg_circleExp_mul_inv_add ht

/-- The parametrization of the annulus by the plane is continuous. -/
theorem continuous_annulusPoint : Continuous annulusPoint := by
  unfold annulusPoint
  refine (cylinderDiffeomorph circle).symm.continuous.comp ?_
  exact (continuous_projIcc.comp continuous_snd).prodMk
    (Circle.exp.continuous.comp continuous_fst)

/-- The angle of a point of the annulus is a smooth map to the circle. -/
theorem contMDiff_annulusAngle : ContMDiff (𝓡∂ 2) (𝓡 1) ∞ annulusAngle :=
  contMDiff_snd.comp (cylinderDiffeomorph circle).contMDiff

/-- The lift centred at `t₀` is smooth at the points of the annulus whose angle is not
`-exp (i t₀)`. -/
theorem contMDiffAt_annulusLift (t₀ : ℝ) {w : (cylinder circle).carrier}
    (hw : (annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (annulusLift t₀) w := by
  have hopen : IsOpen {z : Circle | (z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => Complex.arg ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀) (annulusAngle w) :=
    (Manifold.contMDiffOn_arg_mul_inv_add t₀).contMDiffAt (hopen.mem_nhds hw)
  have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun w => (annulusLift t₀ w).1) w :=
    h1.comp w (contMDiff_annulusAngle w)
  have h3 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun w => (annulusLift t₀ w).2) w :=
    contMDiff_cylinderHeight circle w
  exact h2.prodMk_space h3

/-- The angle of a point of the annulus in `(-π, π]`: a centre at which the lift is smooth. -/
theorem annulusAngle_mul_inv_mem_slitPlane (w : (cylinder circle).carrier) :
    (annulusAngle w : ℂ) * (Circle.exp (Complex.arg (annulusAngle w : ℂ)) : ℂ)⁻¹ ∈
      Complex.slitPlane := by
  rw [Circle.exp_arg, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- The function on the annulus induced by a function `g` on the parameter plane: its value at
the point with parameters `(t, u)`, `-π < t ≤ π`, is `g (t, u)`. -/
def annulusFun (g : ℝ × ℝ → ℝ) (w : (cylinder circle).carrier) : ℝ :=
  g (annulusLift 0 w)

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- The induced function on the annulus is computed with any lift. -/
theorem annulusFun_eq (hg : IsAnnulusHeight g) (t₀ : ℝ) (w : (cylinder circle).carrier) :
    annulusFun g w = g (annulusLift t₀ w) := by
  obtain ⟨k, hk⟩ := exists_eq_add_deck_of_annulusPoint_eq (annulusLift_snd_mem 0 w)
    (annulusLift_snd_mem t₀ w)
    ((annulusPoint_annulusLift 0 w).trans (annulusPoint_annulusLift t₀ w).symm)
  rw [annulusFun, hk, hg.apply_add_deck]

/-- The induced function on the annulus at the point with parameters `p` of the closed strip is
`g p`. -/
theorem annulusFun_annulusPoint (hg : IsAnnulusHeight g) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) : annulusFun g (annulusPoint p) = g p := by
  obtain ⟨k, hk⟩ := exists_annulusLift_annulusPoint 0 hp
  rw [annulusFun, hk, hg.apply_add_deck]

/-- The induced function on the annulus is smooth. -/
theorem contMDiff_annulusFun (hg : IsAnnulusHeight g) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (annulusFun g) := by
  intro w
  have h1 : annulusFun g = g ∘ annulusLift (Complex.arg (annulusAngle w : ℂ)) :=
    funext fun w' => hg.annulusFun_eq _ w'
  rw [h1]
  exact hg.contDiff.contMDiff.contMDiffAt.comp w
    (contMDiffAt_annulusLift _ (annulusAngle_mul_inv_mem_slitPlane w))

/-- Below some positive height the induced function is the height of the cylinder. -/
theorem exists_annulusFun_eq_of_lt (hg : IsAnnulusHeight g) :
    ∃ ε > 0, ∀ w, cylinderHeight circle w < ε → annulusFun g w = cylinderHeight circle w := by
  obtain ⟨ε, hε, h⟩ := hg.bottom
  exact ⟨ε, hε, fun w hw => h _ _ hw⟩

/-- Above some height smaller than `1` the induced function is the height of the cylinder. -/
theorem exists_annulusFun_eq_of_gt (hg : IsAnnulusHeight g) :
    ∃ ε > 0, ∀ w, 1 - ε < cylinderHeight circle w → annulusFun g w = cylinderHeight circle w := by
  obtain ⟨ε, hε, h⟩ := hg.top
  exact ⟨ε, hε, fun w hw => h _ _ hw⟩

/-- At the points of the annulus of height strictly between `0` and `1` the induced function has
its values strictly between `0` and `1`. -/
theorem annulusFun_mem_Ioo (hg : IsAnnulusHeight g) {w : (cylinder circle).carrier}
    (hw : cylinderHeight circle w ∈ Ioo (0 : ℝ) 1) : annulusFun g w ∈ Ioo (0 : ℝ) 1 :=
  hg.mem_Ioo _ _ hw.1 hw.2

/-- The induced function vanishes exactly at the points of height `0`. -/
theorem annulusFun_eq_zero_iff (hg : IsAnnulusHeight g) (w : (cylinder circle).carrier) :
    annulusFun g w = 0 ↔ cylinderHeight circle w = 0 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_annulusFun_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_annulusFun_eq_of_gt
  have hmem := cylinderHeight_mem_Icc circle w
  constructor
  · intro hw
    by_contra hne
    have hpos : 0 < cylinderHeight circle w := lt_of_le_of_ne hmem.1 (Ne.symm hne)
    rcases lt_or_eq_of_le hmem.2 with hlt | heq
    · exact (hg.annulusFun_mem_Ioo ⟨hpos, hlt⟩).1.ne' hw
    · rw [h1 w (by rw [heq]; linarith), heq] at hw
      exact one_ne_zero hw
  · intro hw
    rw [h0 w (by rw [hw]; exact hε₀), hw]

/-- The induced function takes the value `1` exactly at the points of height `1`. -/
theorem annulusFun_eq_one_iff (hg : IsAnnulusHeight g) (w : (cylinder circle).carrier) :
    annulusFun g w = 1 ↔ cylinderHeight circle w = 1 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_annulusFun_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_annulusFun_eq_of_gt
  have hmem := cylinderHeight_mem_Icc circle w
  constructor
  · intro hw
    by_contra hne
    have hlt : cylinderHeight circle w < 1 := lt_of_le_of_ne hmem.2 hne
    rcases lt_or_eq_of_le hmem.1 with hpos | heq
    · exact (hg.annulusFun_mem_Ioo ⟨hpos, hlt⟩).2.ne hw
    · rw [h0 w (by rw [← heq]; exact hε₀), ← heq] at hw
      exact zero_ne_one hw
  · intro hw
    rw [h1 w (by rw [hw]; linarith), hw]

/-- The induced function has its values in `[0, 1]`. -/
theorem annulusFun_mem_Icc (hg : IsAnnulusHeight g) (w : (cylinder circle).carrier) :
    annulusFun g w ∈ Icc (0 : ℝ) 1 := by
  have hmem := cylinderHeight_mem_Icc circle w
  rcases lt_or_eq_of_le hmem.1 with hpos | heq
  · rcases lt_or_eq_of_le hmem.2 with hlt | heq'
    · exact Ioo_subset_Icc_self (hg.annulusFun_mem_Ioo ⟨hpos, hlt⟩)
    · rw [(hg.annulusFun_eq_one_iff w).2 heq']
      exact ⟨zero_le_one, le_rfl⟩
  · rw [(hg.annulusFun_eq_zero_iff w).2 heq.symm]
    exact ⟨le_rfl, zero_le_one⟩

end IsAnnulusHeight

/-- The point of the annulus with parameters `p` depends smoothly on `p` in the open strip. -/
theorem contMDiffAt_annulusPoint {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ annulusPoint p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.2) p := by
    refine Manifold.isRealCoord_Icc.contMDiffAt_of_coord 𝓘(ℝ, ℝ × ℝ) _ p
      (continuous_projIcc.comp continuous_snd).continuousAt ?_
    have hev : (fun q : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one q.2 : Icc (0 : ℝ) 1) : ℝ))
        =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp] with q hq
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hq)]
    exact (contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq hev
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ (fun q : ℝ × ℝ => (Circle.exp q.1 : Circle)) p :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff) p
  exact (cylinderDiffeomorph circle).symm.contMDiff.contMDiffAt.comp p (h1.prodMk h2)

/-- The points of the annulus of height strictly between `0` and `1` are its interior points. -/
theorem isInteriorPoint_iff_cylinderHeight_mem_Ioo (w : (cylinder circle).carrier) :
    (𝓡∂ 2).IsInteriorPoint w ↔ cylinderHeight circle w ∈ Ioo (0 : ℝ) 1 := by
  have hmem := cylinderHeight_mem_Icc circle w
  have hb : (𝓡∂ 2).IsBoundaryPoint w ↔
      w ∈ cylinderHeight circle ⁻¹' {0} ∪ cylinderHeight circle ⁻¹' {1} := by
    rw [cylinderHeight_preimage_zero, cylinderHeight_preimage_one]
    exact Set.ext_iff.1 (cylinder circle).boundary_eq w
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb]
  simp only [mem_union, mem_preimage, mem_singleton_iff, not_or, mem_Ioo]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0.ne', h1.ne⟩

/-- The differential of the lift centred at `t₀` is bijective at the interior points of the
annulus whose angle is not `-exp (i t₀)`. -/
theorem bijective_mfderiv_annulusLift (t₀ : ℝ) {w : (cylinder circle).carrier}
    (hw : (annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane)
    (hint : cylinderHeight circle w ∈ Ioo (0 : ℝ) 1) :
    Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀) w) := by
  set p₀ := annulusLift t₀ w with hp₀
  have hp₀2 : p₀.2 ∈ Ioo (0 : ℝ) 1 := hint
  have hp₀1 : p₀.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) := by
    have harg := (Complex.mem_slitPlane_iff_arg.1 hw).1
    have h1 := Complex.neg_pi_lt_arg ((annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹)
    have h2 := lt_of_le_of_ne
      (Complex.arg_le_pi ((annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹)) harg
    constructor
    · show t₀ - Real.pi < Complex.arg ((annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀
      linarith
    · show Complex.arg ((annulusAngle w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀ < t₀ + Real.pi
      linarith
  have hQw : annulusPoint p₀ = w := annulusPoint_annulusLift t₀ w
  have hQ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) annulusPoint p₀ :=
    (contMDiffAt_annulusPoint hp₀2).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀) (annulusPoint p₀) := by
    rw [hQw]
    exact (contMDiffAt_annulusLift t₀ hw).mdifferentiableAt (by simp)
  have hev : annulusLift t₀ ∘ annulusPoint =ᶠ[𝓝 p₀] id := by
    have hopen : IsOpen {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧
        q.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi)} :=
      (isOpen_Ioo.preimage continuous_snd).inter (isOpen_Ioo.preimage continuous_fst)
    filter_upwards [hopen.mem_nhds ⟨hp₀2, hp₀1⟩] with q hq
    exact annulusLift_annulusPoint (Ioo_subset_Icc_self hq.1) hq.2
  have hcomp := mfderiv_comp p₀ hι hQ
  rw [hev.mfderiv_eq, mfderiv_id, hQw] at hcomp
  have hsurj : Function.Surjective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀) w) := by
    intro v
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) annulusPoint p₀ v, ?_⟩
    have := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ =>
      L v) hcomp
    exact this.symm
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 2) w) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀ w)) := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (ℝ × ℝ)
    simp
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) w) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀ w)) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (annulusLift t₀) w).toLinearMap)).2 hsurj, hsurj⟩

/-- At the point with parameters `p`, the angle is `exp (i t)`, so the lift centred at the first
parameter is smooth there. -/
theorem annulusAngle_annulusPoint_mul_inv_mem_slitPlane (p : ℝ × ℝ) :
    (annulusAngle (annulusPoint p) : ℂ) * (Circle.exp p.1 : ℂ)⁻¹ ∈ Complex.slitPlane := by
  rw [annulusAngle_annulusPoint, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- The lift centred at the first parameter of a point of the closed strip inverts the
parametrization at this point. -/
theorem annulusLift_fst_annulusPoint {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    annulusLift p.1 (annulusPoint p) = p :=
  annulusLift_annulusPoint hp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- A critical point of the induced function has its height strictly between `0` and `1`. -/
theorem cylinderHeight_mem_Ioo_of_isCriticalPoint (hg : IsAnnulusHeight g)
    {w : (cylinder circle).carrier} (hw : IsCriticalPoint (𝓡∂ 2) (annulusFun g) w) :
    cylinderHeight circle w ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_annulusFun_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_annulusFun_eq_of_gt
  have hcont : Continuous (cylinderHeight circle) := (contMDiff_cylinderHeight circle).continuous
  have key : ∀ U : Set ℝ, IsOpen U → cylinderHeight circle w ∈ U →
      (∀ w', cylinderHeight circle w' ∈ U → annulusFun g w' = cylinderHeight circle w') →
      False := by
    intro U hU hwU hUeq
    have hev : annulusFun g =ᶠ[𝓝 w] cylinderHeight circle := by
      filter_upwards [(hU.preimage hcont).mem_nhds hwU] with w' hw'
      exact hUeq w' hw'
    refine mfderiv_cylinderHeight_ne_zero circle w ?_
    rw [← hev.mfderiv_eq]
    exact hw.2
  constructor
  · by_contra hle
    rw [not_lt] at hle
    exact key (Iio ε₀) isOpen_Iio (lt_of_le_of_lt hle hε₀) fun w' hw' => h0 w' hw'
  · by_contra hle
    rw [not_lt] at hle
    exact key (Ioi (1 - ε₁)) isOpen_Ioi (show 1 - ε₁ < cylinderHeight circle w by linarith)
      fun w' hw' => h1 w' hw'

/-- The point of the annulus with parameters `p` in the open strip is a critical point of the
induced function exactly when `p` is a critical point of `g`. -/
theorem isCriticalPoint_annulusFun_annulusPoint_iff (hg : IsAnnulusHeight g) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    IsCriticalPoint (𝓡∂ 2) (annulusFun g) (annulusPoint p) ↔ fderiv ℝ g p = 0 := by
  have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
  have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp)
  have hint : cylinderHeight circle (annulusPoint p) ∈ Ioo (0 : ℝ) 1 := by
    rw [cylinderHeight_annulusPoint (Ioo_subset_Icc_self hp)]
    exact hp
  have h1 : annulusFun g = g ∘ annulusLift p.1 := funext fun w' => hg.annulusFun_eq _ w'
  have h2 := Manifold.isCriticalPoint_comp_iff (I := 𝓡∂ 2) (g := g)
    ((contMDiffAt_annulusLift p.1 hslit).mdifferentiableAt (by simp))
    (bijective_mfderiv_annulusLift p.1 hslit hint).2
    (hg.contDiff.differentiable (by simp) _)
  rw [h1, h2, hlift]

/-- Every critical point of the induced function is the point with parameters `p` for a critical
point `p` of `g` in the open strip. -/
theorem exists_of_isCriticalPoint (hg : IsAnnulusHeight g) {w : (cylinder circle).carrier}
    (hw : IsCriticalPoint (𝓡∂ 2) (annulusFun g) w) :
    ∃ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧ annulusPoint p = w ∧ fderiv ℝ g p = 0 := by
  have hint := hg.cylinderHeight_mem_Ioo_of_isCriticalPoint hw
  refine ⟨annulusLift 0 w, hint, annulusPoint_annulusLift 0 w, ?_⟩
  have h := hg.isCriticalPoint_annulusFun_annulusPoint_iff (p := annulusLift 0 w) hint
  rw [annulusPoint_annulusLift] at h
  exact h.1 hw

/-- A non-degenerate critical point `p` of `g` in the open strip gives a non-degenerate critical
point of the induced function on the annulus. -/
theorem isNondegenerateCriticalPoint_annulusFun_annulusPoint (hg : IsAnnulusHeight g)
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) (h0 : fderiv ℝ g p = 0)
    (hnd : ∀ v : ℝ × ℝ, v ≠ 0 → ∃ v' : ℝ × ℝ, fderiv ℝ (fderiv ℝ g) p v v' ≠ 0) :
    IsNondegenerateCriticalPointB (𝓡∂ 2) (annulusFun g) (annulusPoint p) := by
  have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
  have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp)
  have hint : cylinderHeight circle (annulusPoint p) ∈ Ioo (0 : ℝ) 1 := by
    rw [cylinderHeight_annulusPoint (Ioo_subset_Icc_self hp)]
    exact hp
  have h1 : annulusFun g = g ∘ annulusLift p.1 := funext fun w' => hg.annulusFun_eq _ w'
  refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp (ι := annulusLift p.1)
    (g := g) ((isInteriorPoint_iff_cylinderHeight_mem_Ioo _).2 hint)
    ((contMDiffAt_annulusLift p.1 hslit).of_le (by norm_cast))
    (bijective_mfderiv_annulusLift p.1 hslit hint) ?_ ?_ ?_ (by rw [h1])
  · rw [hlift]
    exact (hg.contDiff.contDiffAt).of_le (by norm_cast)
  · rw [hlift]
    exact h0
  · rw [hlift]
    exact hnd

/-- The index of the induced function at the point with parameters `p`, a critical point of `g`
in the open strip, is the number of negative eigenvalues of the second derivative of `g` at
`p`. -/
theorem morseIndex_annulusFun_annulusPoint (hg : IsAnnulusHeight g) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (0 : ℝ) 1) (h0 : fderiv ℝ g p = 0) :
    morseIndexB (𝓡∂ 2) (annulusFun g) (annulusPoint p) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂) := by
  have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
  have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp)
  have hint : cylinderHeight circle (annulusPoint p) ∈ Ioo (0 : ℝ) 1 := by
    rw [cylinderHeight_annulusPoint (Ioo_subset_Icc_self hp)]
    exact hp
  have h1 : annulusFun g = g ∘ annulusLift p.1 := funext fun w' => hg.annulusFun_eq _ w'
  have h2 := Manifold.morseIndex_of_eventuallyEq_comp (I := 𝓡∂ 2) (f := annulusFun g)
    (ι := annulusLift p.1) (g := g) (x := annulusPoint p)
    ((isInteriorPoint_iff_cylinderHeight_mem_Ioo _).2 hint)
    ((contMDiffAt_annulusLift p.1 hslit).of_le (by norm_cast))
    (bijective_mfderiv_annulusLift p.1 hslit hint)
    (by rw [hlift]; exact (hg.contDiff.contDiffAt).of_le (by norm_cast))
    (by rw [hlift]; exact h0) (by rw [h1])
  rw [h2, hlift]

/-- **The Morse function on the annulus of a Morse height function on the periodic strip.**  Let
`g` be a height function on the periodic strip all of whose critical points are non-degenerate
and such that two critical points with the same value differ by a deck translation.  Then the
induced function on the annulus `[0, 1] × S¹` is a Morse function adapted to the cylinder over
the circle. -/
def adaptedMorseFunction (hg : IsAnnulusHeight g)
    (hnd : ∀ p, fderiv ℝ g p = 0 →
      ∀ v : ℝ × ℝ, v ≠ 0 → ∃ v' : ℝ × ℝ, fderiv ℝ (fderiv ℝ g) p v v' ≠ 0)
    (hinj : ∀ p q, fderiv ℝ g p = 0 → fderiv ℝ g q = 0 → g p = g q → ∃ k : ℤ, p = q + deck k) :
    AdaptedMorseFunction (cylinder circle) where
  toFun := annulusFun g
  contMDiff_toFun := hg.contMDiff_annulusFun
  preimage_zero := by
    rw [← cylinderHeight_preimage_zero]
    ext w
    exact hg.annulusFun_eq_zero_iff w
  preimage_one := by
    rw [← cylinderHeight_preimage_one]
    ext w
    exact hg.annulusFun_eq_one_iff w
  mem_Icc := hg.annulusFun_mem_Icc
  nondegenerate := by
    intro w hw
    obtain ⟨p, hp, rfl, h0⟩ := hg.exists_of_isCriticalPoint hw
    exact hg.isNondegenerateCriticalPoint_annulusFun_annulusPoint hp h0 (hnd p h0)
  isInteriorPoint := fun w hw =>
    (isInteriorPoint_iff_cylinderHeight_mem_Ioo w).2
      (hg.cylinderHeight_mem_Ioo_of_isCriticalPoint hw)
  injOn := by
    intro w hw w' hw' hww'
    obtain ⟨p, hp, rfl, h0⟩ := hg.exists_of_isCriticalPoint hw
    obtain ⟨q, hq, rfl, h0'⟩ := hg.exists_of_isCriticalPoint hw'
    rw [hg.annulusFun_annulusPoint (Ioo_subset_Icc_self hp),
      hg.annulusFun_annulusPoint (Ioo_subset_Icc_self hq)] at hww'
    obtain ⟨k, rfl⟩ := hinj p q h0 h0' hww'
    exact annulusPoint_add_deck q k

end IsAnnulusHeight

end Knot
