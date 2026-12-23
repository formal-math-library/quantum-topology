/-
A flat line bundle with cohomology in degree two alone.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Stokes
import Canon.Lemmas.Gauge.SquaringCover.Forms
import Canon.Lemmas.Manifold.SolidAngle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The squaring cover off the axis and a point

Three-space without the axis and without a point off it carries the flat line bundle of the
squaring cover.  Its twisted de Rham complex is exact in the degrees zero and one but not in degree
two: `Gauge.SquaringCover.cohomology_pointRemoved`.

The cover is the complement of the axis and of two opposite points.  In degree one it is written as
the union of the complements of two closed curves, on which primitives exist; in degree two the
solid angle about one point minus that about the other is not exact, because its integral over a
small sphere is positive.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.SquaringCover

open Goldman.FlipGroup

/-- The complement of the axis and of a point. -/
def pointRemoved : TopologicalSpace.Opens R3 :=
  ⟨{x | planeCoord x ≠ 0} ∩ {x | x ≠ axis 0},
    (isOpen_ne_fun planeCoord.continuous continuous_const).inter isOpen_ne⟩

theorem pointRemoved_subset : (pointRemoved : Set R3) ⊆ squareMap '' offAxis := fun x hx =>
  squareMap_surjOn_offAxis ((planeCoord_ne_zero_iff x).1 hx.1)

theorem mem_cover_pointRemoved {x : R3} :
    x ∈ cover pointRemoved ↔ planeCoord x ≠ 0 ∧ (planeCoord x ^ 2 ≠ 1 ∨ x 2 ≠ 0) := by
  show (planeCoord (squareMap x) ≠ 0 ∧ squareMap x ≠ axis 0) ∧ x ∈ offAxis ↔ _
  have h : squareMap x = axis 0 ↔ planeCoord x ^ 2 = 1 ∧ x 2 = 0 := by
    rw [sq_planeCoord]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := (squareMap_coord x).2.2
      rw [h] at h2 ⊢
      exact ⟨by simp [planeCoord_apply], by simpa using h2.symm⟩
    · have h0 := congrArg Complex.re h.1
      have h1 := congrArg Complex.im h.1
      simp [planeCoord_apply] at h0 h1
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using (squareMap_coord x).2.2.trans h.2
  rw [← sq_planeCoord, ← planeCoord_ne_zero_iff, ne_eq (squareMap x), h]
  simp only [ne_eq, pow_eq_zero_iff two_ne_zero]
  tauto

theorem sq_planeCoord_eq_one {x : R3} : planeCoord x ^ 2 = 1 ↔ ‖planeCoord x‖ = 1 ∧ x 1 = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, h, norm_one])
  · rcases sq_eq_one_iff.1 h with h | h
    all_goals simpa [planeCoord_apply] using congrArg Complex.im h
  · have hz : planeCoord x = (x 0 : ℂ) := by simp [planeCoord_apply, h.2]
    rw [hz, Complex.norm_real, Real.norm_eq_abs] at h
    rw [hz, ← Complex.ofReal_pow, ← sq_abs, h.1]
    simp

/-- A set is connected if it contains the points whose distance from the axis is neither zero nor
one, and some point whose distance is one. -/
theorem isPreconnected_of_norm {U : Set R3}
    (hU : ∀ x, planeCoord x ≠ 0 → ‖planeCoord x‖ ≠ 1 → x ∈ U) {a : R3} (ha : a ∈ U)
    (ha' : ‖planeCoord a‖ = 1) : IsPreconnected U := by
  let F : ℝ × ℝ × ℝ → R3 := fun q =>
    (q.1 * Real.cos q.2.1) • axis 0 + (q.1 * Real.sin q.2.1) • axis 1 + q.2.2 • axis 2
  have hF : Continuous F := by fun_prop
  have hn : ∀ q, 0 ≤ q.1 → ‖planeCoord (F q)‖ = q.1 := fun q hq => by
    have h : planeCoord (F q) = q.1 * Complex.exp (q.2.1 * Complex.I) := by
      rw [planeCoord_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [F]
      ring
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hq]
  have hx : ∀ x, F (‖planeCoord x‖, (planeCoord x).arg, x 2) = x := fun x => by
    ext i
    fin_cases i <;> simp [F, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, planeCoord_apply]
  have key : ∀ I : Set ℝ, IsPreconnected I → (∀ r ∈ I, 0 < r ∧ r ≠ 1) →
      IsPreconnected {x | x ∈ U ∧ ‖planeCoord x‖ ∈ closure I} := fun I hI hI' => by
    refine ((hI.prod (isPreconnected_univ (α := ℝ × ℝ))).image F hF.continuousOn).subset_closure
      ?_ fun x hxU => ?_
    · rintro _ ⟨q, hq, rfl⟩
      have h := hn q (hI' _ hq.1).1.le
      refine ⟨hU _ (norm_ne_zero_iff.1 ?_) ?_, ?_⟩ <;> rw [h]
      exacts [(hI' _ hq.1).1.ne', (hI' _ hq.1).2, subset_closure hq.1]
    · rw [← hx x]
      refine image_closure_subset_closure_image hF ⟨_, ?_, rfl⟩
      rw [closure_prod_eq]
      exact ⟨hxU.2, subset_closure (mem_univ _)⟩
  have h := (key (Ioo 0 1) isPreconnected_Ioo fun r hr => ⟨hr.1, hr.2.ne⟩).union a
    (show a ∈ U ∧ _ from ⟨ha, by rw [closure_Ioo zero_ne_one, ha']; simp⟩)
    (show a ∈ U ∧ _ from ⟨ha, by rw [closure_Ioi, ha']; simp⟩)
    (key (Ioi 1) isPreconnected_Ioi fun r hr => ⟨one_pos.trans hr, ne_of_gt hr⟩)
  convert h using 1
  ext x
  simp only [closure_Ioo zero_ne_one, closure_Ioi, mem_union, mem_ofPred_eq, mem_Icc, mem_Ici]
  have := le_total ‖planeCoord x‖ 1
  have := norm_nonneg (planeCoord x)
  tauto

/-! ### Degree one -/

/-- The complement of the axis and of a closed curve over the unit circle. -/
def curveRemoved (c : ℝ) : Set R3 :=
  {x | planeCoord x ≠ 0 ∧ (‖planeCoord x‖ ≠ 1 ∨ x 2 ≠ c * x 1 ^ 2)}

/-- The map that moves the unit circle to the curve. -/
def shear (c : ℝ) (x : R3) : R3 := x + (c * x 1 ^ 2) • axis 2

theorem contDiff_shear (c : ℝ) : ContDiff ℝ ∞ (shear c) :=
  contDiff_id.add ((contDiff_const.mul ((coord 1).contDiff.pow 2)).smul contDiff_const)

theorem shear_coord (c : ℝ) (x : R3) :
    shear c x 0 = x 0 ∧ shear c x 1 = x 1 ∧ shear c x 2 = x 2 + c * x 1 ^ 2 := by
  simp [shear]

theorem planeCoord_shear (c : ℝ) (x : R3) : planeCoord (shear c x) = planeCoord x := by
  rw [planeCoord_apply, planeCoord_apply, (shear_coord c x).1, (shear_coord c x).2.1]

theorem shear_mem (c d : ℝ) (x : R3) : shear c x ∈ curveRemoved (c + d) ↔ x ∈ curveRemoved d := by
  simp only [curveRemoved, mem_ofPred_eq, planeCoord_shear, (shear_coord c x).2.1,
    (shear_coord c x).2.2, ne_eq]
  rw [show x 2 + c * x 1 ^ 2 = (c + d) * x 1 ^ 2 ↔ x 2 = d * x 1 ^ 2 by
    constructor <;> intro h <;> linear_combination h]

theorem shear_halfTurn (c : ℝ) (x : R3) : shear c (halfTurn x) = halfTurn (shear c x) := by
  obtain ⟨a, b, d⟩ := halfTurn_coord x
  obtain ⟨a', b', d'⟩ := halfTurn_coord (shear c x)
  obtain ⟨p, q, r⟩ := shear_coord c x
  obtain ⟨p', q', r'⟩ := shear_coord c (halfTurn x)
  ext i
  fin_cases i
  · exact p'.trans (by rw [a]; exact (a'.trans (by rw [p])).symm)
  · exact q'.trans (by rw [b]; exact (b'.trans (by rw [q])).symm)
  · exact r'.trans (by rw [b, d, neg_sq]; exact (d'.trans r).symm)

theorem isOpen_curveRemoved (c : ℝ) : IsOpen (curveRemoved c) :=
  (isOpen_ne_fun planeCoord.continuous continuous_const).inter
    ((isOpen_ne_fun planeCoord.continuous.norm continuous_const).union
      (isOpen_ne_fun (coord 2).continuous (by fun_prop)))

/-- Pulling back along a map that commutes with the half turn keeps the forms that the half turn
changes into their negatives. -/
theorem pullback_halfTurn {f : R3 → R3} (hf : Differentiable ℝ f)
    (hτ : ∀ x, f (halfTurn x) = halfTurn (f x)) {k : ℕ} {θ : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ} {x : R3}
    (hθ : ∀ v : Fin k → R3, θ (halfTurn (f x)) (halfTurn ∘ v) = -θ (f x) v) (v : Fin k → R3) :
    (θ (f (halfTurn x))).compContinuousLinearMap (fderiv ℝ f (halfTurn x)) (halfTurn ∘ v) =
      -(θ (f x)).compContinuousLinearMap (fderiv ℝ f x) v := by
  have h := ((hf (halfTurn x)).hasFDerivAt.comp x halfTurn.hasFDerivAt).unique
    ((halfTurn.hasFDerivAt.comp x (hf x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall hτ))
  refine Eq.trans ?_ (hθ (fderiv ℝ f x ∘ v))
  rw [← hτ]
  exact congrArg (θ (f (halfTurn x))) (funext fun i => congrArg (· (v i)) h)

/-- Off the axis and the curve a closed form of positive degree that the half turn changes into its
negative has a primitive of the same kind. -/
theorem exists_odd_primitive_curveRemoved (c : ℝ) {k : ℕ} {β : R3 → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (curveRemoved c)) (hc : ∀ x ∈ curveRemoved c, extDeriv β x = 0)
    (hodd : ∀ x ∈ curveRemoved c, ∀ v : Fin (k + 1) → R3,
      β (halfTurn x) (halfTurn ∘ v) = -β x v) :
    ∃ θ : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ θ (curveRemoved c) ∧
      (∀ x ∈ curveRemoved c, extDeriv θ x = β x) ∧
      ∀ x, ∀ v : Fin k → R3, θ (halfTurn x) (halfTurn ∘ v) = -θ x v := by
  have hd : ∀ d, Differentiable ℝ (shear d) := fun d => (contDiff_shear d).differentiable (by simp)
  have hm : ∀ x ∈ curveRemoved 0, shear c x ∈ curveRemoved c := fun x hx => by
    simpa using (shear_mem c 0 x).2 hx
  have hm' : ∀ x ∈ curveRemoved c, shear (-c) x ∈ curveRemoved 0 := fun x hx => by
    simpa using (shear_mem (-c) c x).2 hx
  have hrot : ∀ x ∈ curveRemoved 0, ∀ t, turn t x ∈ curveRemoved 0 := fun x hx t => by
    simpa [curveRemoved, planeCoord_turn, Complex.norm_exp, (turn_apply_coord t x).2.2] using hx
  obtain ⟨θ, hθ, hdθ, hθo⟩ := exists_odd_primitive (isOpen_curveRemoved 0) hrot
    (β := fun x => (β (shear c x)).compContinuousLinearMap (fderiv ℝ (shear c) x))
    (fun x hx => (contDiffAt_pullback (hβ.contDiffAt ((isOpen_curveRemoved c).mem_nhds (hm x hx)))
      (contDiff_shear c).contDiffAt).contDiffWithinAt)
    (fun x hx => by
      rw [extDeriv_pullback ((hβ.differentiableOn (by simp)).differentiableAt
        ((isOpen_curveRemoved c).mem_nhds (hm x hx))) (contDiff_shear c).contDiffAt
          minSmoothness_two_le, hc _ (hm x hx)]
      rfl)
    (fun x hx => pullback_halfTurn (hd c) (shear_halfTurn c) (hodd _ (hm x hx)))
  refine ⟨fun x => (θ (shear (-c) x)).compContinuousLinearMap (fderiv ℝ (shear (-c)) x),
    fun x hx => (contDiffAt_pullback
      (hθ.contDiffAt ((isOpen_curveRemoved 0).mem_nhds (hm' x hx)))
      (contDiff_shear (-c)).contDiffAt).contDiffWithinAt, fun x hx => ?_,
    fun x => pullback_halfTurn (hd (-c)) (shear_halfTurn (-c)) (hθo _)⟩
  have hid : shear c ∘ shear (-c) = id := funext fun y => by simp [shear]
  have h := fderiv_comp x (hd c _) (hd (-c) x)
  rw [hid, fderiv_id] at h
  rw [extDeriv_pullback ((hθ.differentiableOn (by simp)).differentiableAt
    ((isOpen_curveRemoved 0).mem_nhds (hm' x hx))) (contDiff_shear (-c)).contDiffAt
      minSmoothness_two_le, hdθ _ (hm' x hx)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show β ((shear c ∘ shear (-c)) x) (fun i => ((fderiv ℝ (shear c) (shear (-c) x)).comp
    (fderiv ℝ (shear (-c)) x)) (v i)) = β x v
  rw [← h, hid]
  rfl

theorem halfTurn_mem_curveRemoved (c : ℝ) (x : R3) :
    halfTurn x ∈ curveRemoved c ↔ x ∈ curveRemoved c := by
  obtain ⟨-, a, b⟩ := halfTurn_coord x
  simp only [curveRemoved, mem_ofPred_eq, planeCoord_halfTurn, a, b, neg_sq, norm_neg, neg_ne_zero]

theorem coe_cover_pointRemoved :
    (cover pointRemoved : Set R3) = curveRemoved 0 ∪ curveRemoved 1 := by
  ext x
  simp only [SetLike.mem_coe, mem_cover_pointRemoved, curveRemoved, mem_union, mem_ofPred_eq, ne_eq,
    sq_planeCoord_eq_one, zero_mul, one_mul]
  rcases eq_or_ne (x 1) 0 with h | h
  · simp only [h, and_true, zero_pow two_ne_zero]
    tauto
  · have h' : x 2 ≠ 0 ∨ x 2 ≠ x 1 ^ 2 := by
      by_contra! h2
      exact pow_ne_zero 2 h (h2.2.symm.trans h2.1)
    tauto

/-- A closed form of degree one on the cover that the half turn changes into its negative has a
primitive of the same kind. -/
theorem exists_odd_primitive_pointRemoved {β : R3 → R3 [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (cover pointRemoved)) (hc : ∀ x ∈ cover pointRemoved, extDeriv β x = 0)
    (hodd : ∀ x ∈ cover pointRemoved, ∀ v : Fin 1 → R3, β (halfTurn x) (halfTurn ∘ v) = -β x v) :
    ∃ θ : R3 → R3 [⋀^Fin 0]→L[ℝ] ℝ, ContDiffOn ℝ ∞ θ (cover pointRemoved) ∧
      (∀ x ∈ cover pointRemoved, extDeriv θ x = β x) ∧
      ∀ x, ∀ v : Fin 0 → R3, θ (halfTurn x) (halfTurn ∘ v) = -θ x v := by
  simp only [← SetLike.mem_coe, coe_cover_pointRemoved] at hβ hc hodd ⊢
  have hex := fun c h => exists_odd_primitive_curveRemoved c (hβ.mono h) (fun x hx => hc x (h hx))
    fun x hx => hodd x (h hx)
  obtain ⟨θ₀, hθ₀, hd₀, ho₀⟩ := hex 0 subset_union_left
  obtain ⟨θ₁, hθ₁, hd₁, ho₁⟩ := hex 1 subset_union_right
  have hs₀ : ∀ x ∈ curveRemoved 0, ContDiffAt ℝ ∞ θ₀ x := fun x hx =>
    hθ₀.contDiffAt ((isOpen_curveRemoved 0).mem_nhds hx)
  have hs₁ : ∀ x ∈ curveRemoved 1, ContDiffAt ℝ ∞ θ₁ x := fun x hx =>
    hθ₁.contDiffAt ((isOpen_curveRemoved 1).mem_nhds hx)
  have heq : ∀ x ∈ curveRemoved 0 ∩ curveRemoved 1, θ₀ x - θ₁ x = 0 := by
    refine eq_zero_of_odd ((isOpen_curveRemoved 0).inter (isOpen_curveRemoved 1))
      (isPreconnected_of_norm (fun x h0 h1 => ⟨⟨h0, Or.inl h1⟩, h0, Or.inl h1⟩)
        (a := axis 0 + axis 2) ?_ ?_) (fun x hx => ?_)
      (fun x hx => ((hs₀ x hx.1).sub (hs₁ x hx.2)).contDiffWithinAt) (fun x hx => ?_)
      (fun x _ v => ?_)
    · simp [curveRemoved, planeCoord_apply]
    · simp [planeCoord_apply]
    · exact ⟨(halfTurn_mem_curveRemoved 0 x).2 hx.1, (halfTurn_mem_curveRemoved 1 x).2 hx.2⟩
    · rw [extDeriv_sub ((hs₀ x hx.1).differentiableAt (by simp))
        ((hs₁ x hx.2).differentiableAt (by simp)), hd₀ x hx.1, hd₁ x hx.2, sub_self]
    · simp only [ContinuousAlternatingMap.sub_apply, ho₀, ho₁]
      ring
  classical
  let θ : R3 → R3 [⋀^Fin 0]→L[ℝ] ℝ := fun x => if x ∈ curveRemoved 0 then θ₀ x else θ₁ x
  have h₀ : ∀ x ∈ curveRemoved 0, θ =ᶠ[𝓝 x] θ₀ := fun x hx => by
    filter_upwards [(isOpen_curveRemoved 0).mem_nhds hx] with y hy using if_pos hy
  have h₁ : ∀ x ∈ curveRemoved 1, θ =ᶠ[𝓝 x] θ₁ := fun x hx => by
    filter_upwards [(isOpen_curveRemoved 1).mem_nhds hx] with y hy
    by_cases h : y ∈ curveRemoved 0
    · exact (if_pos h).trans (sub_eq_zero.1 (heq y ⟨h, hy⟩))
    · exact if_neg h
  refine ⟨θ, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx => ?_, fun x v => ?_⟩
  · exact hx.elim (fun h => (hs₀ x h).congr_of_eventuallyEq (h₀ x h))
      fun h => (hs₁ x h).congr_of_eventuallyEq (h₁ x h)
  · exact hx.elim (fun h => (h₀ x h).extDeriv_eq.trans (hd₀ x h))
      fun h => (h₁ x h).extDeriv_eq.trans (hd₁ x h)
  · simp only [θ, halfTurn_mem_curveRemoved]
    split_ifs
    exacts [ho₀ x v, ho₁ x v]

/-! ### Degree two -/

open Manifold (solidAngleForm)

theorem halfTurn_axis : halfTurn (axis 0) = -axis 0 := by
  obtain ⟨a, b, c⟩ := halfTurn_coord (axis 0)
  ext i
  fin_cases i
  exacts [a, b.trans (by simp), c.trans (by simp)]

theorem solidAngleForm_halfTurn (y : R3) (v : Fin 2 → R3) :
    solidAngleForm (halfTurn y) (halfTurn ∘ v) = solidAngleForm y v := by
  have hn : ‖halfTurn y‖ = ‖y‖ := by
    obtain ⟨a, b, c⟩ := halfTurn_coord y
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, a, b, c]
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  rw [show halfTurn ∘ ![u, w] = ![halfTurn u, halfTurn w] by ext i; fin_cases i <;> rfl,
    Manifold.SolidAngle.apply_eq_det, Manifold.SolidAngle.apply_eq_det, hn]
  obtain ⟨a, b, c⟩ := halfTurn_coord y
  obtain ⟨a', b', c'⟩ := halfTurn_coord u
  obtain ⟨p, q, r⟩ := halfTurn_coord w
  simp [Matrix.det_fin_three, a, b, c, a', b', c', p, q, r]

/-- The solid angle about the point minus the one about its image under the half turn. -/
def polesForm (x : R3) : R3 [⋀^Fin 2]→L[ℝ] ℝ :=
  solidAngleForm (x - axis 0) - solidAngleForm (x + axis 0)

theorem polesForm_halfTurn (x : R3) (v : Fin 2 → R3) :
    polesForm (halfTurn x) (halfTurn ∘ v) = -polesForm x v := by
  have h₁ : halfTurn x - axis 0 = halfTurn (x + axis 0) := by rw [map_add, halfTurn_axis]; abel
  have h₂ : halfTurn x + axis 0 = halfTurn (x - axis 0) := by rw [map_sub, halfTurn_axis]; abel
  rw [polesForm, polesForm, h₁, h₂, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sub_apply, solidAngleForm_halfTurn, solidAngleForm_halfTurn, neg_sub]

theorem contDiffAt_solidAngleForm {y : R3} (hy : y ≠ 0) : ContDiffAt ℝ ∞ solidAngleForm y :=
  ((contDiffAt_const.mul ((contDiffAt_id.norm ℝ hy).pow 3)).inv
    (by have := norm_ne_zero_iff.2 hy; positivity)).smul
      Manifold.spaceVolume.curryLeft.contDiff.contDiffAt

theorem ne_of_mem_cover_pointRemoved {x : R3} (hx : x ∈ cover pointRemoved) :
    x - axis 0 ≠ 0 ∧ x + axis 0 ≠ 0 := by
  rw [mem_cover_pointRemoved] at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [sub_eq_zero.1 h] at hx
    simp [planeCoord_apply] at hx
  · rw [eq_neg_of_add_eq_zero_left h] at hx
    simp [planeCoord_apply] at hx

theorem contDiffOn_polesForm : ContDiffOn ℝ ∞ polesForm (cover pointRemoved) := fun x hx =>
  ((((contDiffAt_solidAngleForm (ne_of_mem_cover_pointRemoved hx).1).comp x
    (contDiffAt_id.sub contDiffAt_const)).sub
      ((contDiffAt_solidAngleForm (ne_of_mem_cover_pointRemoved hx).2).comp x
        (contDiffAt_id.add contDiffAt_const)))).contDiffWithinAt

theorem extDeriv_polesForm {x : R3} (hx : x ∈ cover pointRemoved) : extDeriv polesForm x = 0 := by
  have h : ∀ a : R3, x + a ≠ 0 → DifferentiableAt ℝ (fun y => solidAngleForm (y + a)) x ∧
      extDeriv (fun y => solidAngleForm (y + a)) x = 0 := fun a ha =>
    ⟨(Manifold.SolidAngle.differentiableAt_solidAngleForm _ ha).comp x
      (differentiableAt_id.add_const a), by
      rw [extDeriv, fderiv_comp_add_right]
      exact Manifold.SolidAngle.extDeriv_eq_zero _ ha⟩
  obtain ⟨h₁, h₂⟩ := ne_of_mem_cover_pointRemoved hx
  obtain ⟨d₁, e₁⟩ := h (-axis 0) (by rwa [← sub_eq_add_neg])
  obtain ⟨d₂, e₂⟩ := h (axis 0) h₂
  refine Eq.trans ?_ ((extDeriv_sub d₁ d₂).trans (by rw [e₁, e₂, sub_self]))
  simp only [← sub_eq_add_neg]
  rfl

/-- The sphere of radius one half about the point, in spherical coordinates. -/
def sphere (p : ℝ × ℝ) : R3 :=
  (1 + Real.cos p.1 / 2) • axis 0 + (Real.sin p.1 * Real.cos p.2 / 2) • axis 1 +
    (Real.sin p.1 * Real.sin p.2 / 2) • axis 2

theorem contDiff_sphere : ContDiff ℝ ∞ sphere := by
  unfold sphere
  fun_prop

theorem fderiv_sphere (p : ℝ × ℝ) :
    fderiv ℝ sphere p (1, 0) = (-Real.sin p.1 / 2) • axis 0 +
        (Real.cos p.1 * Real.cos p.2 / 2) • axis 1 + (Real.cos p.1 * Real.sin p.2 / 2) • axis 2 ∧
      fderiv ℝ sphere p (0, 1) = (Real.sin p.1 * -Real.sin p.2 / 2) • axis 1 +
        (Real.sin p.1 * Real.cos p.2 / 2) • axis 2 := by
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).cos
  have hs := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sin
  have h : HasFDerivAt sphere _ p := (((((hc.mul_const 2⁻¹).const_add 1).smul_const (axis 0)).add
    (((hs.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).cos).mul_const 2⁻¹).smul_const (axis 1))).add
    (((hs.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sin).mul_const 2⁻¹).smul_const (axis 2)))
  rw [h.fderiv]
  constructor
  · ext i
    fin_cases i <;> simp <;> ring
  · ext i
    fin_cases i <;> simp <;> ring

theorem sphere_coord (p : ℝ × ℝ) : sphere p 0 = 1 + Real.cos p.1 / 2 ∧
    sphere p 1 = Real.sin p.1 * Real.cos p.2 / 2 ∧
      sphere p 2 = Real.sin p.1 * Real.sin p.2 / 2 := by
  simp [sphere]

theorem norm_sphere_sub (p : ℝ × ℝ) : ‖sphere p - axis 0‖ = 1 / 2 := by
  obtain ⟨a, b, c⟩ := sphere_coord p
  refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, a, b, c, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination Real.sin_sq_add_cos_sq p.1 / 4 +
    Real.sin p.1 ^ 2 / 4 * Real.sin_sq_add_cos_sq p.2

theorem sphere_mem (p : ℝ × ℝ) : sphere p ∈ cover pointRemoved := by
  have h0 : 0 < sphere p 0 := by
    rw [(sphere_coord p).1]
    linarith [Real.neg_one_le_cos p.1]
  rw [mem_cover_pointRemoved, ne_eq (_ ^ 2), sq_planeCoord_eq_one]
  refine ⟨fun h => h0.ne' (by simpa [planeCoord_apply] using congrArg Complex.re h), ?_⟩
  by_contra! h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hz : planeCoord (sphere p) = (sphere p 0 : ℂ) := by simp [planeCoord_apply, h2]
  rw [hz, Complex.norm_of_nonneg h0.le] at h1
  have h := norm_sphere_sub p
  rw [show sphere p = axis 0 by ext i; fin_cases i <;> simp [h1, h2, h3]] at h
  norm_num at h

theorem polesForm_sphere (p : ℝ × ℝ) (hp : p.1 ∈ Icc 0 Real.pi) :
    Real.sin p.1 * (8 * Real.pi)⁻¹ ≤
      polesForm (sphere p) ![fderiv ℝ sphere p (1, 0), fderiv ℝ sphere p (0, 1)] := by
  have hs := Real.sin_nonneg_of_mem_Icc hp
  have hn : 3 / 2 ≤ ‖sphere p + axis 0‖ := by
    have h := norm_sub_norm_le ((2 : ℝ) • axis 0) (axis 0 - sphere p)
    rw [norm_sub_rev, norm_sphere_sub, norm_smul,
      show (2 : ℝ) • axis 0 - (axis 0 - sphere p) = sphere p + axis 0 by module] at h
    norm_num at h
    linarith
  obtain ⟨a, b, c⟩ := sphere_coord p
  obtain ⟨d₁, d₂⟩ := fderiv_sphere p
  rw [polesForm, ContinuousAlternatingMap.sub_apply, Manifold.SolidAngle.apply_eq_det,
    Manifold.SolidAngle.apply_eq_det, norm_sphere_sub, d₁, d₂]
  simp [Matrix.det_fin_three, a, b, c]
  have hY : (‖sphere p + axis 0‖ ^ 3)⁻¹ ≤ 8 / 27 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 3)
  have hY' : 0 ≤ (‖sphere p + axis 0‖ ^ 3)⁻¹ := by positivity
  generalize (‖sphere p + axis 0‖ ^ 3)⁻¹ = Y at hY hY' ⊢
  have h₁ := Real.sin_sq_add_cos_sq p.1
  have h₂ := Real.sin_sq_add_cos_sq p.2
  have hc := Real.cos_le_one p.1
  generalize Real.sin p.1 = s, Real.cos p.1 = t at h₁ hs hc ⊢
  refine (show _ ≤ Real.pi⁻¹ * (s / 4 - Y * (s * (1 / 8 + t / 2)) / 4) from ?_).trans_eq ?_
  · have h : Y * (s * (1 / 8 + t / 2)) ≤ 8 / 27 * (s * (5 / 8)) :=
      mul_le_mul_of_nonneg hY (mul_le_mul_of_nonneg_left (by linarith) hs) hY' (by positivity)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 Real.pi_pos.le)
  · linear_combination -(2 * Real.pi⁻¹ * (s / 8 * (t ^ 2 + s ^ 2)) -
      Y * Real.pi⁻¹ / 4 * (t * s / 2 + s * (t ^ 2 + s ^ 2) / 8)) * h₂ -
      (2 * Real.pi⁻¹ * (s / 8) - Y * Real.pi⁻¹ / 4 * (s / 8)) * h₁

/-- The form on the cover is not exact. -/
theorem polesForm_not_exact {α : R3 → R3 [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α (cover pointRemoved))
    (hd : ∀ x ∈ cover pointRemoved, extDeriv α x = polesForm x) : False := by
  have hα' : ∀ p, ContDiffAt ℝ ∞ α (sphere p) := fun p =>
    hα.contDiffAt ((cover pointRemoved).isOpen.mem_nhds (sphere_mem p))
  set γ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p =>
    (α (sphere p)).compContinuousLinearMap (fderiv ℝ sphere p) with hγ
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun p =>
    contDiffAt_pullback (hα' p) contDiff_sphere.contDiffAt
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv
  have hL : ∀ (g : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) v, L g v = g ![v] := fun g v =>
    congrArg g (funext fun i => by fin_cases i; rfl)
  have h := EmbeddedContact.Ends.integral_le_sides (β := fun p => L (γ p))
    (g := fun p => Real.sin p.1 * (8 * Real.pi)⁻¹) Real.pi_pos.le Real.two_pi_pos.le
    (fun p _ => (L.contDiff.comp hγs).contDiffAt.of_le (by simp))
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (by fun_prop))
    fun p hp => (polesForm_sphere p hp.1).trans_eq ?_
  · have hγ' : ∀ p v, γ p ![v] = α (sphere p) ![fderiv ℝ sphere p v] := fun p v =>
      congrArg (α (sphere p)) (funext fun i => by fin_cases i; rfl)
    have h0 : ∀ p : ℝ × ℝ, Real.sin p.1 = 0 → γ p ![(0, 1)] = 0 := fun p hp => by
      rw [hγ', (fderiv_sphere p).2, hp]
      exact (α (sphere p)).map_coord_zero 0 (by simp)
    have h1 : ∀ s, γ (s, 2 * Real.pi) ![(1, 0)] = γ (s, 0) ![(1, 0)] := fun s => by
      simp [hγ', (fderiv_sphere _).1, sphere]
    have hint : ∫ p in Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi), Real.sin p.1 * (8 * Real.pi)⁻¹ =
        1 / 2 := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul Real.sin fun _ => (8 * Real.pi)⁻¹,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_sin]
      simp [Real.pi_pos.le]
      field_simp
      norm_num
    simp only [EmbeddedContact.Ends.sides, hL, h1, h0 (Real.pi, _) Real.sin_pi,
      h0 (0, _) Real.sin_zero, hint] at h
    norm_num at h
  · have hf : ∀ u v, fderiv ℝ (fun q => L (γ q)) p u v = fderiv ℝ γ p u ![v] := fun u v => by
      rw [← hL]
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ => T u v)
        (L.hasFDerivAt.comp p (hγs.differentiable (by simp) p).hasFDerivAt).fderiv
    have he : extDeriv γ p = (polesForm (sphere p)).compContinuousLinearMap (fderiv ℝ sphere p) :=
      (extDeriv_pullback ((hα' p).differentiableAt (by simp)) contDiff_sphere.contDiffAt
        minSmoothness_two_le).trans (by rw [hd _ (sphere_mem p)])
    have e := congrArg (fun T : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => T ![(1, 0), (0, 1)]) he
    rw [hf, hf]
    refine Eq.trans ?_ (e.symm.trans
      ((ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).trans
        ((Fin.sum_univ_two _).trans ?_)))
    · exact congrArg (polesForm (sphere p)) (funext fun i => by fin_cases i <;> rfl)
    · rw [show Fin.removeNth 1 ![((1 : ℝ), (0 : ℝ)), (0, 1)] = ![(1, 0)] from
        funext fun i => by fin_cases i; rfl]
      simp [sub_eq_add_neg]

/-- Over the complement of the axis and of a point the twisted de Rham complex is exact in degree
zero and one, but not in degree two. -/
theorem cohomology_pointRemoved :
    (∀ η : (bundle pointRemoved pointRemoved_subset).E → R3 [⋀^Fin 0]→L[ℝ] (ℝ × E₀),
      IsAdjointForm (connection pointRemoved pointRemoved_subset) η →
        IsTwistedDeriv (connection pointRemoved pointRemoved_subset) η 0 → η = 0) ∧
    (∀ η : (bundle pointRemoved pointRemoved_subset).E → R3 [⋀^Fin 1]→L[ℝ] (ℝ × E₀),
      IsAdjointForm (connection pointRemoved pointRemoved_subset) η →
        IsTwistedDeriv (connection pointRemoved pointRemoved_subset) η 0 →
          ∃ ζ, IsAdjointForm (connection pointRemoved pointRemoved_subset) ζ ∧
            IsTwistedDeriv (connection pointRemoved pointRemoved_subset) ζ η) ∧
    ∃ η : (bundle pointRemoved pointRemoved_subset).E → R3 [⋀^Fin 2]→L[ℝ] (ℝ × E₀),
      IsAdjointForm (connection pointRemoved pointRemoved_subset) η ∧
        IsTwistedDeriv (connection pointRemoved pointRemoved_subset) η 0 ∧
          ∀ ζ, IsAdjointForm (connection pointRemoved pointRemoved_subset) ζ →
            ¬ IsTwistedDeriv (connection pointRemoved pointRemoved_subset) ζ η := by
  refine ⟨fun η hη hc => ?_, fun η hη hc => ?_, descended _ _ polesForm, ?_, ?_, fun ζ hζ h => ?_⟩
  · refine eq_zero_of_closed _ _ (isPreconnected_of_norm (fun x h0 h1 => ?_)
      (a := axis 0 + axis 2) ?_ ?_) hη hc
    · exact mem_cover_pointRemoved.2 ⟨h0, Or.inl fun h => h1 (sq_planeCoord_eq_one.1 h).1⟩
    · exact mem_cover_pointRemoved.2 (by simp [planeCoord_apply])
    · simp [planeCoord_apply]
  · obtain ⟨θ, hθ, hd, hodd⟩ := exists_odd_primitive_pointRemoved (contDiffOn_pulled _ _ hη)
      (extDeriv_pulled_eq_zero _ _ hη hc) (pulled_odd _ _ hη)
    exact exists_twisted_primitive _ _ hη hθ hd fun x _ => hodd x
  · exact isAdjointForm_descended _ _ contDiffOn_polesForm fun x _ => polesForm_halfTurn x
  · exact isTwistedDeriv_descended_zero _ _ contDiffOn_polesForm fun x hx => extDeriv_polesForm hx
  · exact polesForm_not_exact (contDiffOn_pulled _ _ hζ) fun x hx =>
      (extDeriv_pulled _ _ hζ h hx).trans (pulled_descended _ _ _ hx)

end Gauge.SquaringCover
