/-
Coordinates about the annulus in a closure.
-/
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Complement
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Taut

/-!
# Coordinates about the annulus

The torus `s = π / 2` of the flip manifold lies in the piece, and its points have an angle and a
second coordinate `t`.  With the distance from the torus they are coordinates of a part of the
closures of the piece.

## Main definitions

* `FurtherProofs.DiscClosure.Hole.torus`: the torus.
* `FurtherProofs.DiscClosure.Hole.strip`: the point of a closure with given coordinates.

## Main results

* `FurtherProofs.DiscClosure.Hole.contMDiffAt_strip`: the lines across the torus are immersed.
* `FurtherProofs.DiscClosure.Hole.eq_of_strip_eq`: the coordinates of a point.
-/

open Set Metric Function Filter Topology Sutured FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure.Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  {h : Hole g A}

/-- The place on the torus at the distance `x` from the circle `s = π / 2`, with the parameter
`t`. -/
def stripPlace (x t : ℝ) : Circle × Circle := torusPoint (Real.pi / 2 + x, 2 * Real.pi * t)

/-- The function of the torus in the coordinates of the strip. -/
theorem bowl_stripPlace (x t : ℝ) :
    bowl (stripPlace x t) = 3 + 2 * Real.sin x - 2 * Real.cos (2 * Real.pi * t) := by
  rw [stripPlace, bowl_torusPoint, add_comm, Real.cos_add_pi_div_two]
  ring

/-- The height in the coordinates of the strip. -/
theorem cut_stripPlace (x t : ℝ) : cut (stripPlace x t) =
    3 + 2 * Real.sin x - Real.cos x - 2 * Real.cos (2 * Real.pi * t) := by
  rw [stripPlace, cut_torusPoint, add_comm, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

variable (h) in
/-- The place of a point with given coordinates in the flip manifold. -/
def stripSpot (q : ℝ × ℝ × Circle) : h.flip := h.spotAt (q.2.2, stripPlace q.1 q.2.1)

/-- The height of the point with given coordinates. -/
theorem height_stripSpot {q : ℝ × ℝ × Circle} (hq : 0 < bowl (stripPlace q.1 q.2.1)) :
    h.height (h.stripSpot q) = cut (stripPlace q.1 q.2.1) := by
  rw [height, stripSpot, coe_spotAt hq]

/-- The coordinates are determined by the point. -/
theorem eq_of_stripSpot_eq {q q' : ℝ × ℝ × Circle} (hq : 0 < bowl (stripPlace q.1 q.2.1))
    (hq' : 0 < bowl (stripPlace q'.1 q'.2.1)) (hqq' : h.stripSpot q = h.stripSpot q') :
    stripPlace q.1 q.2.1 = stripPlace q'.1 q'.2.1 ∧ q.2.2 = q'.2.2 := by
  have h1 := congrArg Subtype.val hqq'
  rw [stripSpot, stripSpot, coe_spotAt hq, coe_spotAt hq'] at h1
  have h2 := congrArg (fun p => h.angle p.1) h1
  rw [h.angle_point _ _ ⟨hq, by linarith [bowl_le (stripPlace q.1 q.2.1)]⟩,
    h.angle_point _ _ ⟨hq', by linarith [bowl_le (stripPlace q'.1 q'.2.1)]⟩] at h2
  exact ⟨congrArg Prod.snd h1, h2⟩

/-- On the torus, and between the heights `1 / 4` and `3 / 4` also off it, the coordinates are those
of points of the piece. -/
theorem strip_pos {q : ℝ × ℝ × Circle} (hq : q.1 = 0 ∨ Real.cos (2 * Real.pi * q.2.1) < 0) :
    0 < bowl (stripPlace q.1 q.2.1) ∧ 0 ≤ h.height (h.stripSpot q) := by
  have h1 : 0 < bowl (stripPlace q.1 q.2.1) ∧ 0 ≤ cut (stripPlace q.1 q.2.1) := by
    rw [bowl_stripPlace, cut_stripPlace]
    have h1 := Real.cos_le_one (2 * Real.pi * q.2.1)
    rcases hq with hq | hq
    · rw [hq, Real.sin_zero, Real.cos_zero]
      constructor <;> linarith
    · have h2 := Real.neg_one_le_sin q.1
      have h3 := Real.cos_le_one q.1
      constructor <;> linarith
  exact ⟨h1.1, h1.2.trans_eq (height_stripSpot h1.1).symm⟩

/-- Between `1 / 4` and `3 / 4` the strip lies inside of the piece. -/
theorem height_stripSpot_pos {q : ℝ × ℝ × Circle} (hq : Real.cos (2 * Real.pi * q.2.1) < 0) :
    0 < h.height (h.stripSpot q) := by
  rw [height_stripSpot (strip_pos (h := h) (.inr hq)).1, cut_stripPlace]
  have h2 := Real.neg_one_le_sin q.1
  have h3 := Real.cos_le_one q.1
  linarith

/-- The annulus has the suture at both ends. -/
theorem stripSpot_end {t : ℝ} (ht : Circle.exp (2 * Real.pi * t) = 1) (z : Circle) :
    h.stripSpot (0, t, z) = h.suture z := by
  have h1 : stripPlace 0 t = suturePlace := by
    rw [stripPlace, suturePlace, torusPoint, torusPoint, ht, add_zero, Circle.exp_zero]
  refine Subtype.ext ?_
  rw [stripSpot, coe_spotAt (h1 ▸ bowl_suturePlace ▸ one_pos), h1, bowl_suturePlace]
  rfl

variable (h) in
/-- The torus. -/
def torus : Set h.flip := {p | p.1.2.1 = Circle.exp (Real.pi / 2)}

/-- The points of the strip that lie on the torus. -/
theorem stripSpot_mem_torus_iff {q : ℝ × ℝ × Circle} (hq : 0 < bowl (stripPlace q.1 q.2.1)) :
    h.stripSpot q ∈ h.torus ↔ Circle.exp (Real.pi / 2 + q.1) = Circle.exp (Real.pi / 2) := by
  rw [torus, mem_ofPred, stripSpot, coe_spotAt hq]
  rfl

/-- The torus is closed. -/
theorem isClosed_torus : IsClosed h.torus :=
  isClosed_singleton.preimage
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- The torus meets the edge of the piece in the suture only. -/
theorem sign_eq_zero_of_mem_torus {p : h.flip} (hp : p ∈ h.torus) (h0 : h.height p = 0) :
    h.sign p = 0 := by
  have h1 : (p.1.2.1 : ℂ).re = 0 ∧ (p.1.2.1 : ℂ).im = 1 := by
    rw [show p.1.2.1 = _ from hp, re_circleExp, im_circleExp]
    exact ⟨Real.cos_pi_div_two, Real.sin_pi_div_two⟩
  rw [height, cut, bowl, h1.1, h1.2] at h0
  have h2 := re_sq_add_im_sq p.1.2.2
  have h3 : (p.1.2.2 : ℂ).re = 1 := by linarith
  rw [h3] at h2
  rw [sign, pow_eq_zero_iff two_ne_zero |>.1 (show (p.1.2.2 : ℂ).im ^ 2 = 0 by linarith), mul_zero]

variable [IsManifold (𝓡 2) ∞ A]

variable (h) in
/-- The point depends continuously on its coordinates. -/
theorem continuousOn_stripSpot :
    ContinuousOn h.stripSpot {q | q.1 = 0 ∨ Real.cos (2 * Real.pi * q.2.1) < 0} :=
  h.contMDiffOn_spotAt.continuousOn.comp (Continuous.continuousOn
    ((continuous_snd.comp continuous_snd).prodMk (contMDiff_torusPoint.continuous.comp
      ((continuous_const.add continuous_fst).prodMk
        (continuous_const.mul (continuous_fst.comp continuous_snd)))))) fun _ hq =>
          (strip_pos (h := h) hq).1

/-- The lines across the torus are immersed. -/
theorem contMDiffAt_stripSpot {t : ℝ} (ht : Real.cos (2 * Real.pi * t) < 0) (z : Circle) {x : ℝ}
    (hx : Real.cos x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun x => h.stripSpot (x, t, z)) x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => h.stripSpot (x, t, z)) x ≠ 0 := by
  have h1 : IsOpen {q : Circle × Circle × Circle | 0 < bowl q.2} :=
    isOpen_lt continuous_const (contMDiff_bowl.continuous.comp continuous_snd)
  have h2 (x : ℝ) := (strip_pos (h := h) (q := (x, t, z)) (.inr ht)).1
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun x => h.stripSpot (x, t, z)) x := by
    have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : ℝ => (Real.pi / 2 + x, 2 * Real.pi * t) :=
      ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff
    exact (h.contMDiffOn_spotAt.contMDiffAt (h1.mem_nhds (h2 x))).comp x
      (contMDiffAt_const.prodMk ((contMDiff_torusPoint.comp h3) x))
  refine ⟨h3, fun h4 => ?_⟩
  have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p : h.flip => (p.1.2.1 : ℂ).re)
      (h.stripSpot (x, t, z)) :=
    ((contMDiff_re.comp (contMDiff_fst.comp contMDiff_snd)).comp contMDiff_val _).mdifferentiableAt
      (by simp)
  have h6 := mfderiv_comp x h5 (h3.mdifferentiableAt (by simp))
  have h7 : (fun p : h.flip => (p.1.2.1 : ℂ).re) ∘ (fun x => h.stripSpot (x, t, z)) =
      fun x => -Real.sin x := funext fun x => by
    rw [comp_apply, stripSpot, coe_spotAt (h2 x), stripPlace, torusPoint, re_circleExp, add_comm,
      Real.cos_add_pi_div_two]
  rw [h4, ContinuousLinearMap.comp_zero, h7, mfderiv_eq_fderiv] at h6
  have h8 : HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg
  have h9 := h8.deriv
  rw [← fderiv_apply_one_eq_deriv, h6] at h9
  exact hx (neg_eq_zero.1 h9.symm)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {o₀ : Manifold.Orientation (𝓡 3) h.flip} {e : M → h.flip}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The point of the closure with given coordinates. -/
def strip (C : γ.Closure oY) (e : M → h.flip) (q : ℝ × ℝ × Circle) : Y :=
  sideMap C e (h.stripSpot q)

variable {C : γ.Closure oY}

/-- The point of the closure depends continuously on its coordinates. -/
theorem continuousOn_strip (hc : γ.IsSideCopy o₀ h.height h.sign e) :
    ContinuousOn (strip C e) {q | q.1 = 0 ∨ Real.cos (2 * Real.pi * q.2.1) < 0} :=
  (continuousOn_sideMap hc).comp h.continuousOn_stripSpot fun _ hq => (strip_pos hq).2

/-- The lines across the torus are immersed in the closure. -/
theorem contMDiffAt_strip (hc : γ.IsSideCopy o₀ h.height h.sign e) {t : ℝ}
    (ht : Real.cos (2 * Real.pi * t) < 0) (z : Circle) {x : ℝ} (hx : Real.cos x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun x => strip C e (x, t, z)) x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => strip C e (x, t, z)) x ≠ 0 := by
  obtain ⟨h1, h2⟩ := contMDiffAt_stripSpot (h := h) ht z hx
  have h3 := isLocalDiffeomorphAt_sideMap (C := C) hc (height_stripSpot_pos (h := h)
    (q := (x, t, z)) ht)
  refine ⟨h3.contMDiffAt.comp x h1, fun h4 => h2 ?_⟩
  have h5 := mfderiv_comp x (h3.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  refine ContinuousLinearMap.ext fun v => (h3.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  exact (DFunLike.congr_fun (h5.symm.trans h4) v).trans (map_zero _).symm

/-- Points of the circle with near angles have the same angle. -/
theorem eq_of_circleExp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (hxy : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
    nlinarith [Real.two_pi_pos]
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hm, h2, Int.cast_zero, zero_mul, add_zero]

/-- Between the heights `1 / 4` and `3 / 4`. -/
theorem cos_neg {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : Real.cos (2 * Real.pi * t) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [ht.1, Real.pi_pos])
    (by nlinarith [ht.2, Real.pi_pos])

/-- Between `1 / 4` and `3 / 4` the strip does not meet the product piece. -/
theorem inclT_ne_strip (hc : γ.IsSideCopy o₀ h.height h.sign e) {x t : ℝ} {z : Circle}
    (ht : t ∈ Ioo (1 / 4) (3 / 4)) {p : Icc (-1 : ℝ) 1 × C.T} :
    C.inclT p ≠ strip C e (x, t, z) := by
  have h1 := height_stripSpot_pos (h := h) (q := (x, t, z)) (cos_neg ht)
  obtain ⟨y, hy, hys⟩ := exists_sideMap_eq (C := C) hc h1.le
  rw [← hy, ← isInteriorPoint_iff hc] at h1
  exact fun h2 => inclT_ne_inclM (notMem h1) p (h2.trans hys)

/-- The coordinates of a point off the edge of the piece. -/
theorem eq_of_strip_eq (hc : γ.IsSideCopy o₀ h.height h.sign e) {x x' t t' : ℝ} {z z' : Circle}
    (ht : t ∈ Ioo (1 / 4) (3 / 4)) (ht' : x' = 0 ∧ t' ∈ Ioo 0 1 ∨ t' ∈ Ioo (1 / 4) (3 / 4))
    (hx : |x - x'| < 2 * Real.pi) (hs : strip C e (x, t, z) = strip C e (x', t', z')) :
    x = x' ∧ t = t' ∧ z = z' := by
  have h1 := height_stripSpot_pos (h := h) (q := (x, t, z)) (cos_neg ht)
  have h2 := strip_pos (h := h) (q := (x', t', z')) (ht'.imp And.left cos_neg)
  obtain ⟨y, hy, hys⟩ := exists_sideMap_eq (C := C) hc h1.le
  obtain ⟨y', hy', hys'⟩ := exists_sideMap_eq (C := C) hc h2.2
  rw [← hy, ← isInteriorPoint_iff hc] at h1
  have h3 := eq_of_inclM_eq (notMem h1) (hys'.symm.trans (hs.symm.trans hys))
  obtain ⟨h4, h5⟩ := eq_of_stripSpot_eq (strip_pos (h := h) (q := (x, t, z)) (.inr (cos_neg ht))).1
    h2.1 (hy.symm.trans (h3 ▸ hy'))
  refine ⟨by simpa using eq_of_circleExp_eq (congrArg Prod.fst h4) (by simpa using hx), ?_, h5⟩
  have h6 := eq_of_circleExp_eq (congrArg Prod.snd h4) (by
    change |2 * Real.pi * t - 2 * Real.pi * t'| < _
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_lt_of_lt_one_right Real.two_pi_pos (abs_lt.2 ?_)
    rcases ht' with ⟨-, h6⟩ | h6 <;> constructor <;> linarith [ht.1, ht.2, h6.1, h6.2])
  exact mul_left_cancel₀ Real.two_pi_pos.ne' h6

end FurtherProofs.DiscClosure.Hole

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
