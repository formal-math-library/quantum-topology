/-
Coupons in a cylinder that are turned about their middle line.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.SeamGraph

/-!
# A cylinder with a turned coupon

The cylinder over a surface with a marked point contains two vertical arcs over this point and a
coupon between them, one half of which is turned a full turn about its middle line.

## Main definitions

* `FurtherTheory.GraphHQFT.woundSeam`: this ribbon graph.
* `FurtherTheory.GraphHQFT.woundLine`: the graph, coloured by a line and a scalar.

## Main results

* `FurtherTheory.GraphHQFT.woundSeam_coupon_halfway`: half way through this turn the framing of the
  coupon is reversed.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The part of a box of a quarter of its width and thickness, from the height `c` to the height
`c + d`, turned about its middle line by the angle `θ`. -/
def coil (θ : ℝ → ℝ) (c d : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * (Real.cos (θ p.2.1) * (p.1 - 1 / 2) - Real.sin (θ p.2.1) * p.2.2), c + d * p.2.1,
    1 / 4 * (Real.sin (θ p.2.1) * (p.1 - 1 / 2) + Real.cos (θ p.2.1) * p.2.2))

variable {θ : ℝ → ℝ} {c d : ℝ}

/-- The turned box is smooth. -/
theorem contDiff_coil (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (coil θ c d) := by
  unfold coil
  fun_prop

/-- The turned box is embedded. -/
theorem injective_coil (hd : d ≠ 0) : Function.Injective (coil θ c d) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  simp only [coil, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hd, or_false] at h
  obtain ⟨h₁, rfl, h₂⟩ := h
  have h₃ := Real.cos_sq_add_sin_sq (θ t)
  norm_num at h₁ h₂
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · linear_combination Real.cos (θ t) * h₁ + Real.sin (θ t) * h₂ - (s - s') * h₃
  · linear_combination Real.cos (θ t) * h₂ - Real.sin (θ t) * h₁ - (z - z') * h₃

/-- The turned box keeps the orientation. -/
theorem det_fderiv_coil (hθ : ContDiff ℝ ∞ θ) (p : ℝ × ℝ × ℝ) :
    (fderiv ℝ (coil θ c d) p).det = d / 16 := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2) (.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst.sub_const _
  have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.fst
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.snd
  have hα := ((hθ.differentiable (by simp)).differentiableAt (x := p.2.1)).hasDerivAt
  have hα := hα.comp_hasFDerivAt p ht
  have h : HasFDerivAt (coil θ c d) _ p :=
    ((((hα.cos.mul hs).sub (hα.sin.mul hz)).const_mul (1 / 4)).const_add (1 / 2)).prodMk
      (((ht.const_mul d).const_add c).prodMk
        (((hα.sin.mul hs).add (hα.cos.mul hz)).const_mul (1 / 4)))
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]
  linear_combination d / 16 * Real.cos_sq_add_sin_sq (θ p.2.1)

/-- The turned box lies in the box. -/
theorem mapsTo_coil (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1) : MapsTo (coil θ c d) box box := by
  rintro ⟨s, t, z⟩ ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩
  have key : ∀ x y u v : ℝ, |x| ≤ 1 → |y| ≤ 1 → |u| ≤ 1 → |v| ≤ 1 → |x * u + y * v| ≤ 2 := by
    intro x y u v hx hy hu hv
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_one₀ hx (abs_nonneg u) hu, mul_le_one₀ hy (abs_nonneg v) hv]
  have hC := Real.abs_cos_le_one (θ t)
  have hS := Real.abs_sin_le_one (θ t)
  have hs : |s - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hz : |z| ≤ 1 := abs_le.2 ⟨h₅, h₆⟩
  have k₁ := abs_le.1 (key _ _ _ (-z) hC hS hs (by rwa [abs_neg]))
  have k₂ := abs_le.1 (key _ _ _ z hS hC hs hz)
  have k₃ := mul_nonneg hd h₃
  have k₄ := mul_le_of_le_one_right hd h₄
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [coil] <;> linarith [k₁.1, k₁.2, k₂.1, k₂.2]

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}

/-- The inner part of a square, of a quarter of its width and height. -/
def core (i : ℝ × ℝ → M.M) (q : ℝ × ℝ) : M.M :=
  i (1 / 2 + 1 / 4 * (q.1 - 1 / 2), 1 / 4 * q.2)

/-- Where it is not turned, the turned box lies over the inner part of the square. -/
theorem upright_coil {p : ℝ × ℝ × ℝ} (hc : Real.cos (θ p.2.1) = 1) (hs : Real.sin (θ p.2.1) = 0) :
    upright M i (coil θ c d p) = upright M (core i) (subBox 0 1 c d p) :=
  congrArg (fun q => M.slice _ (i q)) (by simp [coil, subBox, hc, hs])

variable (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)

include hi in
/-- The boxes over the inner part of the square are embedded. -/
theorem isThick_core : IsThick M.cylinderCobordism.toCobordism univ (upright M (core i)) := by
  convert hi.comp_of_det_pos (F' := univ) (A := coil 0 0 1) (contDiff_coil contDiff_const)
    (injective_coil one_ne_zero) (fun p => ?_) (mapsTo_coil le_rfl zero_le_one (by norm_num))
    isOpen_univ (subset_univ _) ?_ using 1
  · funext p
    refine ((upright_coil (by simp) (by simp)).trans ?_).symm
    simp [subBox]
  · rw [det_fderiv_coil (θ := 0) contDiff_const]
    norm_num
  · rintro p ⟨-, hp⟩
    simpa [within, coil] using hp

include h in
/-- The marked point is the middle of the inner part of the square. -/
theorem core_notMem (e : Bool) : upright M (core i) (1 / 2, level e, 0) ∉
    boundaryPoints M.cylinderCobordism.toCobordism := by
  have h₀ : upright M (core i) (1 / 2, level e, 0) = upright M i (1 / 2, level e, 0) :=
    congrArg (fun q => M.slice _ (i q))
      (show ((1 / 2 + 1 / 4 * (1 / 2 - 1 / 2), 1 / 4 * 0) : ℝ × ℝ) = (1 / 2, 0) by norm_num)
  exact h₀ ▸ h e

/-- The angle by which a coupon is turned at the height `t`: a full turn in its lower half, between
the heights `1 / 4` and `1 / 2`, or in its upper half, between the heights `1 / 2` and `3 / 4`. -/
def windAngle (top : Bool) (t : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition (4 * t - 1 - level top)

/-- The turn is smooth. -/
theorem contDiff_windAngle (top : Bool) : ContDiff ℝ ∞ (windAngle top) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Near its bases the coupon is not turned. -/
theorem windAngle_eq (top : Bool) {t : ℝ} {e : Bool} (ht : |t - level e| ≤ 1 / 4) :
    Real.cos (windAngle top t) = 1 ∧ Real.sin (windAngle top t) = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have h₀ : 0 ≤ level top ∧ level top ≤ 1 := by cases top <;> norm_num [level]
  cases e <;> simp only [level, if_true, if_false, Bool.false_eq_true] at h₁ h₂
  · rw [windAngle, Real.smoothTransition.zero_of_nonpos (by linarith [h₀.1]), mul_zero]
    exact ⟨Real.cos_zero, Real.sin_zero⟩
  · rw [windAngle, Real.smoothTransition.one_of_one_le (by linarith [h₀.2]), mul_one]
    exact ⟨Real.cos_two_pi, Real.sin_two_pi⟩

/-- The height on a coupon half way through its turn `windAngle`: the middle of its second or of its
third quarter. -/
def halfway (top : Bool) : ℝ :=
  (3 / 2 + level top) / 4

/-- Half way through its turn the coupon is turned half a turn. -/
theorem windAngle_halfway (top : Bool) : windAngle top (halfway top) = Real.pi := by
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    rw [Real.smoothTransition, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← two_mul,
      div_mul_cancel_right₀ (expNegInvGlue.pos_of_pos one_half_pos).ne']
    norm_num
  rw [windAngle, show 4 * halfway top - 1 - level top = 1 / 2 by rw [halfway]; ring, h]
  ring

/-- The height on a coupon near the end of an arc. -/
theorem abs_joint_sub_le (n k : ℕ) (e top : Bool) (s z : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 12) :
    |(joint n k e top s t z).2.1 - level top| ≤ 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  unfold joint
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The graph with two vertical arcs over a point and a coupon between them, at half the height of
the cylinder, one half of which is turned a full turn about its middle line. -/
def woundSeam (top : Bool) : RibbonGraph M.cylinderCobordism.toCobordism where
  __ := seam (isThick_core hi) (core_notMem h)
  coupon _ := upright M i ∘ coil (windAngle top) (5 / 12) (1 / 6)
  isThick_coupon _ := by
    refine hi.comp_of_det_pos (contDiff_coil (contDiff_windAngle top))
      (injective_coil (by norm_num)) (fun p => ?_) (mapsTo_coil (by norm_num) (by norm_num) (by norm_num)) isOpen_tall
        box_subset_tall ?_
    · rw [det_fderiv_coil (contDiff_windAngle top)]
      norm_num
    · rintro p ⟨hp, -⟩
      obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (mem_ofPred.1 hp)
      simp only [within, coil, level_false, level_true, mem_univ, true_and, true_imp_iff,
        mem_ofPred, Bool.exists_bool, mem_empty_iff_false, false_and, exists_false, iff_false,
        not_or]
      exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩
  arc_eq_coupon c side k := by
    obtain ⟨δ, hδ, H⟩ := (seam (isThick_core hi) (core_notMem h)).arc_eq_coupon c side k
    refine ⟨min δ (1 / 12), by positivity, fun s hs z hz t ht => ?_⟩
    have hj n e := windAngle_eq top
      (abs_joint_sub_le n k e side s z (ht.trans_le (min_le_right _ _)).le)
    exact (H s hs z hz t (ht.trans_le (min_le_left _ _))).trans
      (upright_coil (hj _ _).1 (hj _ _).2).symm
  coupon_disjoint c c' h := absurd (Subsingleton.elim (α := Fin 1) c c') h
  arc_coupon r c p hp q hq e := by
    refine (seam (isThick_core hi) (core_notMem h)).arc_coupon r c p hp
      (1 / 3 + 1 / 3 * p.1, q.2.1, p.2.2) ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hq.2.1,
        hp.2.2⟩ ?_
    exact congrArg₂ M.slice (congrArg (fun w => (pair (M := M) w).1) e)
      (congrArg (fun s => core i (s, p.2.2)) (show _ = 0 + 1 * (1 / 3 + 1 / 3 * p.1) by
        rw [zero_add, one_mul]; rfl))

variable (top : Bool)

/-- The middle line of the coupon is not moved by the turn. -/
theorem woundSeam_coupon_mid (t : ℝ) : (woundSeam hi h top).coupon (0 : Fin 1) (1 / 2, t, 0) =
    (seam (isThick_core hi) (core_notMem h)).coupon (0 : Fin 1) (1 / 2, t, 0) :=
  congrArg (fun q => M.slice _ (i q)) (by norm_num [coil, subBox])

/-- Half way through its turn the framing of the coupon is reversed. -/
theorem woundSeam_coupon_halfway (z : ℝ) :
    (woundSeam hi h top).coupon (0 : Fin 1) (1 / 2, halfway top, z) =
      upright M (core i) (1 / 2, 5 / 12 + 1 / 6 * halfway top, -z) := by
  refine congrArg (fun q => M.slice _ (i q)) ?_
  simp [coil, -one_div, windAngle_halfway]

variable {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The graph with the turned coupon and the map `f` of the surface. -/
def woundMap : GGraph X x :=
  overMap (woundSeam hi h top) ⟨(cylMap f).comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro ⟨_, _⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h)
    exacts [hf m hm, hf m hm, h.elim]⟩

/-- The graph with the turned coupon, coloured by a line and the scalar `c`. -/
def woundLine (c : ℚ) : ColouredXGraph (lines (1 : A →* G)) φ where
  toXGraph := woundMap hi h top f hf
  colouring :=
    { lineColours φ a ⟨_, rfl⟩ (cylMap f) fun _ => rfl with
      hom := fun _ => PointedSkel.ofScalar rfl c
      hom_natural := fun _ _ _ _ _ _ => PointedSkel.hom_ext (mul_comm _ _) }

end FurtherTheory.GraphHQFT
