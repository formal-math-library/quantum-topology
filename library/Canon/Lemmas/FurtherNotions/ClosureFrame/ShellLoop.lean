/-
The field of the torus side of a closure is homotopic to the turn along the knot.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.PositiveEndoLoop
import Canon.Lemmas.FurtherNotions.ClosureFrame.Torus
import Canon.Lemmas.Topology.HomotopicPointwise

/-!
# The loops of the torus side of a closure

The coframe of the torus side, read in the coordinates of the tube, is a map of the product of the
circle and an annulus to the positive endomorphisms.  It is homotopic to the turn by the circle.

## Main results

* `FurtherNotions.ClosureFrame.exists_circleMap`: periodic functions as functions on the circle.
* `FurtherNotions.ClosureFrame.exists_shellLoop`: the homotopy.
-/

open Set Filter Function
open scoped Manifold Topology ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherNotions.ClosureFrame

open GaugeAnalysis.KnotClosure Manifold3 Manifold3.KKT

/-- A positive endomorphism is injective. -/
theorem injective_of_mem_posEndo {B : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hB : B ∈ posEndo) : Injective B :=
  (LinearMap.equivOfDetNeZero (B : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) (mem_posEndo.1 hB).ne').injective

/-- A periodic family of functions of the line is a family of functions of the circle. -/
theorem exists_circleMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : ℝ × Y → Z}
    (hf : Continuous f) (hp : ∀ t y, f (t + 2 * π, y) = f (t, y)) :
    ∃ g : C(Circle × Y, Z), ∀ t y, g (Circle.exp t, y) = f (t, y) := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : Y → Y)) :=
    IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩ .id
  have hper : ∀ s t y, Circle.exp s = Circle.exp t → f (s, y) = f (t, y) := fun s t y h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [hm]
    exact (show Periodic (fun t => f (t, y)) (2 * π) from fun t => hp t y).int_mul m t
  let g : Circle × Y → Z := fun x => f (Complex.arg x.1, x.2)
  have hg : ∀ t y, g (Circle.exp t, y) = f (t, y) := fun t y =>
    hper _ _ _ (Circle.exp_arg (Circle.exp t))
  refine ⟨⟨g, hq.isQuotientMap.continuous_iff.2 ?_⟩, hg⟩
  exact hf.congr fun x => (hg x.1 x.2).symm

/-- Endomorphisms like the field of the torus side at the point `w` of the disc. -/
def shellCone (w : ℂ) : Set (ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
  {A | (∃ β > 0, ∀ v, (A v).1 = β * (v.2 * conj w).im) ∧
    (∃ ρ > 0, ∀ v, (A v).2.im = ρ * v.1) ∧ (A (0, w)).2.re < 0}

/-- These endomorphisms are positive. -/
theorem mem_posEndo_of_mem_shellCone {w : ℂ} {A : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hA : A ∈ shellCone w) :
    A ∈ posEndo := by
  obtain ⟨⟨β, hβ, h1⟩, ⟨ρ, hρ, h2⟩, h3⟩ := hA
  have h4 : (A (0, w)).2.re = w.re * (A (0, 1)).2.re + w.im * (A (0, Complex.I)).2.re := by
    have h5 : ((0, w) : ℝ × ℂ) = w.re • (0, 1) + w.im • (0, Complex.I) :=
      Prod.ext (by simp) (by simp [Complex.re_add_im])
    rw [h5, map_add, map_smul, map_smul]
    simp
  rw [h4] at h3
  rw [mem_posEndo]
  show 0 < LinearMap.det (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two, h1, h2]
  nlinarith [mul_pos hβ hρ]

/-- The place in the square lies on the ray of the angle. -/
theorem exp_neg_mul_place (p : ℝ × ℂ) :
    (Circle.exp (-p.1) : ℂ) * place p = (squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1) : ℝ) := by
  have h : (Circle.exp (-p.1) : ℂ) * Circle.exp p.1 = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
  rw [place, squarePoint, mul_left_comm, h, mul_one]

/-- The derivative of the place in the square along a line. -/
theorem hasDerivAt_place {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) (v : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => place (p + s • v)) (fderiv ℝ place p v) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 := ((contDiffAt_place hp).differentiableAt (by simp)).hasFDerivAt
  exact h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)

/-- The place in the square turns with the angle. -/
theorem im_fderiv_place {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) (v : ℝ × ℂ) :
    ((Circle.exp (-p.1) : ℂ) * fderiv ℝ place p v).im =
      squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1) * v.1 := by
  have h1 : HasDerivAt (fun s : ℝ => (Circle.exp (-(p + s • v).1) : ℂ))
      (Circle.exp (-p.1) * (-v.1 * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => -(p + s • v).1) (-v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).fun_neg
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    simp only [Circle.coe_exp]
    simpa using h2
  have h2 := h1.mul (hasDerivAt_place hp v)
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) _ 0 := h3.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by
      show _ = ((Circle.exp (-(p + s • v).1) : ℂ) * place (p + s • v)).im
      rw [exp_neg_mul_place, Complex.ofReal_im])
  have h5 := h4.unique (hasDerivAt_const _ _)
  simp only [zero_smul, add_zero] at h5
  have h6 : (Circle.exp (-p.1) : ℂ) * (-v.1 * Complex.I) * place p =
      ((-v.1 * squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1) : ℝ) : ℂ) * Complex.I := by
    have := exp_neg_mul_place p
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-v.1 * Complex.I) * this
  rw [h6, map_add] at h5
  have h7 : ∀ a : ℝ, Complex.imCLM ((a : ℂ) * Complex.I) = a := fun a => by simp
  rw [h7, Complex.imCLM_apply] at h5
  linarith

/-- The place in the square moves to the centre with the radius. -/
theorem re_fderiv_place_neg {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) :
    ((Circle.exp (-p.1) : ℂ) * fderiv ℝ place p (0, p.2)).re < 0 := by
  have hρ : 0 < squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1) := squareRadius_pos (by positivity)
  have hσ : (‖p.2‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hD := hasDerivAt_place hp (0, p.2)
  have h1 := im_fderiv_place hp (0, p.2)
  set D := fderiv ℝ place p (0, p.2)
  set ρ := squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1)
  set e : ℂ := (Circle.exp p.1 : ℂ) with he
  set r := ((Circle.exp (-p.1) : ℂ) * D).re with hr
  have hDe : D = r * e := by
    have h2 : (Circle.exp (-p.1) : ℂ) * D = r := Complex.ext rfl (by rw [h1]; simp)
    have h3 : e * (Circle.exp (-p.1) : ℂ) = 1 := by
      rw [he, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
    linear_combination e * h2 - D * h3
  have hz : place p = ρ * e := rfl
  have hm : (place p).re ^ 2 < 1 ∧ (place p).im ^ 2 < 1 :=
    (squarePoint_mem (by positivity) hσ.le (circle_re_sq_add (Circle.exp p.1))).2.2 hσ
  have he1 := circle_re_sq_add (Circle.exp p.1)
  have hre : HasDerivAt (fun s : ℝ => (place (p + s • (0, p.2))).re) (r * e.re) 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD).congr_deriv ?_
    rw [Complex.reCLM_apply, hDe, Complex.re_ofReal_mul]
  have him : HasDerivAt (fun s : ℝ => (place (p + s • (0, p.2))).im) (r * e.im) 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD).congr_deriv ?_
    rw [Complex.imCLM_apply, hDe, Complex.im_ofReal_mul]
  have hL := ((hre.pow 2).add (him.pow 2)).sub ((hre.pow 2).mul (him.pow 2))
  have hn : ∀ s : ℝ, ‖(p + s • ((0, p.2) : ℝ × ℂ)).2‖ ^ 2 = (1 + s) ^ 2 * ‖p.2‖ ^ 2 := fun s => by
    have h2 : (p + s • ((0, p.2) : ℝ × ℂ)).2 = (1 + s) • p.2 := by
      rw [add_smul, one_smul]
      rfl
    rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hR : HasDerivAt (fun s : ℝ => ((1 + s) ^ 2 * ‖p.2‖ ^ 2)⁻¹)
      (-(2 * ‖p.2‖ ^ 2) / (‖p.2‖ ^ 2) ^ 2) 0 := by
    have h0 : ‖p.2‖ ^ 2 ≠ 0 := by positivity
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).mul_const (‖p.2‖ ^ 2)
    have h3 := h2.fun_inv (by simpa using h0)
    refine h3.congr_deriv ?_
    simp
  have hev : ∀ᶠ s : ℝ in 𝓝 0, squareLevel (place (p + s • (0, p.2))) =
      ((1 + s) ^ 2 * ‖p.2‖ ^ 2)⁻¹ := by
    have h2 : Continuous fun s : ℝ => (1 + s) ^ 2 * ‖p.2‖ ^ 2 := by fun_prop
    filter_upwards [h2.continuousAt.eventually_mem (Ioi_mem_nhds (a := 1) (by
      simp only [add_zero, one_pow, one_mul]; nlinarith))] with s hs
    rw [← hn, place]
    rw [← hn] at hs
    exact squareLevel_squarePoint (inv_pos.2 (one_pos.trans hs))
      (inv_le_one_of_one_le₀ (le_of_lt hs)) (circle_re_sq_add _)
  have key := (hL.congr_of_eventuallyEq (hev.mono fun s hs => hs.symm)).unique hR
  have hzr : (place p).re = ρ * e.re := by rw [hz, Complex.re_ofReal_mul]
  have hzi : (place p).im = ρ * e.im := by rw [hz, Complex.im_ofReal_mul]
  have hneg : -(2 * ‖p.2‖ ^ 2) / (‖p.2‖ ^ 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  rw [← key] at hneg
  simp only [Pi.pow_apply, zero_smul, add_zero, hzr, hzi, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at hneg
  rw [hzr, hzi] at hm
  by_contra hr0
  have h2 : 0 ≤ 2 * ρ * r * (e.re ^ 2 * (1 - (ρ * e.im) ^ 2) + e.im ^ 2 * (1 - (ρ * e.re) ^ 2)) :=
    mul_nonneg (mul_nonneg (by positivity) (not_lt.1 hr0)) (add_nonneg
      (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hm.2.le)) (mul_nonneg (sq_nonneg _)
        (sub_nonneg.2 hm.1.le)))
  nlinarith

/-- The field of the torus side, turned back by the angle. -/
theorem axisTurn_comp_shellField_mem {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) :
    (axisTurn (Circle.exp (-p.1))).comp (shellField p) ∈ shellCone p.2 := by
  refine ⟨⟨(‖p.2‖ ^ 2)⁻¹, by positivity, fun v => ?_⟩,
    ⟨squareRadius (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1), squareRadius_pos (by positivity),
      fun v => im_fderiv_place hp v⟩, re_fderiv_place_neg hp⟩
  show (p.2⁻¹ * v.2).im = _
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_assoc, mul_left_comm, Complex.im_ofReal_mul,
    mul_comm v.2]

/-- The standard field of the torus side at the point `1` of the disc. -/
def swapEndo : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((-(Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        (ContinuousLinearMap.fst ℝ ℝ ℂ)))

/-- The standard field of the torus side. -/
theorem swapEndo_comp_axisTurn_mem {w : ℂ} (hw : w ≠ 0) :
    swapEndo.comp (axisTurn ((phase w)⁻¹ : Circle)) ∈ shellCone w := by
  have h1 : (((phase w)⁻¹ : Circle) : ℂ) = (‖w‖⁻¹ : ℝ) * conj w := by
    rw [Circle.coe_inv_eq_conj, coe_phase hw, map_div₀, Complex.conj_ofReal, Complex.ofReal_inv,
      div_eq_inv_mul]
  have hn := norm_pos_iff.2 hw
  refine ⟨⟨‖w‖⁻¹, by positivity, fun v => ?_⟩, ⟨1, one_pos, fun v => (one_mul v.1).symm⟩, ?_⟩
  · show ((((phase w)⁻¹ : Circle) : ℂ) * v.2).im = _
    rw [h1, mul_assoc, Complex.im_ofReal_mul, mul_comm v.2]
  · show -((((phase w)⁻¹ : Circle) : ℂ) * w).re < 0
    rw [h1, mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', neg_lt_zero, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    positivity

/-- The combinations of these endomorphisms are of the same kind. -/
theorem convex_shellCone (w : ℂ) : Convex ℝ (shellCone w) := by
  rintro A ⟨⟨β, hβ, h1⟩, ⟨ρ, hρ, h2⟩, h3⟩ B ⟨⟨β', hβ', h1'⟩, ⟨ρ', hρ', h2'⟩, h3'⟩ a b ha hb hab
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy => by
    rcases ha.eq_or_lt with rfl | h
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  refine ⟨⟨a * β + b * β', hpos hβ hβ', fun v => ?_⟩,
    ⟨a * ρ + b * ρ', hpos hρ hρ', fun v => ?_⟩, ?_⟩
  · show a * (A v).1 + b * (B v).1 = _
    rw [h1, h1']
    ring
  · have h4 : ((a • A + b • B) v).2.im = a * (A v).2.im + b * (B v).2.im := by simp
    rw [h4, h2, h2']
    ring
  · have h4 : ((a • A + b • B) (0, w)).2.re = a * (A (0, w)).2.re + b * (B (0, w)).2.re := by simp
    rw [h4]
    linarith [hpos (neg_pos.2 h3) (neg_pos.2 h3')]

/-- The turns multiply. -/
theorem turnEndo_mul (z w : Circle) : turnEndo (z * w) = turnEndo z * turnEndo w :=
  Subtype.ext (axisTurn_mul _ _)

/-- The turn by one is trivial. -/
theorem turnEndo_one : turnEndo 1 = 1 := Subtype.ext axisTurn_one

/-- The turn depends continuously on the point of the circle. -/
theorem continuous_turnEndo : Continuous turnEndo :=
  ((contDiff_axisTurn (n := 0)).continuous.comp continuous_subtype_val).subtype_mk _

/-- The field of the torus side is positive. -/
theorem shellField_mem_posEndo {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) : shellField p ∈ posEndo := by
  have h1 := posEndo.mul_mem (turnEndo (Circle.exp p.1)).2
    (mem_posEndo_of_mem_shellCone (axisTurn_comp_shellField_mem hp))
  have h2 : (turnEndo (Circle.exp p.1) : ℝ × ℂ →L[ℝ] ℝ × ℂ) *
      (axisTurn (Circle.exp (-p.1))).comp (shellField p) = shellField p := by
    show (axisTurn (Circle.exp p.1)).comp ((axisTurn (Circle.exp (-p.1))).comp (shellField p)) = _
    rw [← ContinuousLinearMap.comp_assoc, ← axisTurn_mul, ← Circle.coe_mul, ← Circle.exp_add,
      add_neg_cancel, Circle.exp_zero, Circle.coe_one, axisTurn_one, ContinuousLinearMap.id_comp]
  rwa [h2] at h1

/-- The field of the torus side is continuous. -/
theorem continuousOn_shellField : ContinuousOn shellField {p | 1 < ‖p.2‖} := by
  have ho : IsOpen {p : ℝ × ℂ | 1 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
  have h1 : ContinuousOn (fderiv ℝ place) {p | 1 < ‖p.2‖} :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (n := ∞)
      (fun p hp => (contDiffAt_place hp).contDiffWithinAt) ho (by simp)
  refine continuousOn_clm_apply.2 fun v => ContinuousOn.prodMk ?_ (h1.clm_apply continuousOn_const)
  refine Complex.continuous_im.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
  exact continuousOn_snd.inv₀ fun p hp => norm_pos_iff.1 (one_pos.trans hp)

/-- The field of the torus side is periodic. -/
theorem shellField_add (t : ℝ) (w : ℂ) : shellField (t + 2 * π, w) = shellField (t, w) := by
  have h1 : (fun p : ℝ × ℂ => place (p + (2 * π, 0))) = place := funext fun p => by
    simp [place]
  have h2 : fderiv ℝ place ((t, w) + (2 * π, 0)) = fderiv ℝ place (t, w) := by
    rw [← fderiv_comp_add_right, h1]
  rw [Prod.mk_add_mk, add_zero] at h2
  rw [shellField, shellField, h2]

/-- Maps to convex sets of positive endomorphisms are homotopic. -/
theorem homotopic_of_mem_convex {X : Type*} [TopologicalSpace X] {A B : C(X, posEndo)}
    {S : X → Set (ℝ × ℂ →L[ℝ] ℝ × ℂ)} (hS : ∀ x, Convex ℝ (S x)) (hSp : ∀ x, ∀ C ∈ S x, C ∈ posEndo)
    (hA : ∀ x, (A x : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∈ S x) (hB : ∀ x, (B x : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∈ S x) :
    A.Homotopic B := by
  have hc : Continuous fun p : unitInterval × X =>
      (1 - (p.1 : ℝ)) • (A p.2 : ℝ × ℂ →L[ℝ] ℝ × ℂ) + (p.1 : ℝ) • (B p.2 : ℝ × ℂ →L[ℝ] ℝ × ℂ) := by
    fun_prop
  exact ⟨{
    toFun := fun p => ⟨_, hSp p.2 _ (hS p.2 (hA p.2) (hB p.2) (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _))⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun x => Subtype.ext (ContinuousLinearMap.ext fun v => by simp)
    map_one_left := fun x => Subtype.ext (ContinuousLinearMap.ext fun v => by simp) }⟩

/-- The open annulus of radii `1` and `2`. -/
abbrev Annulus : Type := {w : ℂ // 1 < ‖w‖ ∧ ‖w‖ < 2}

/-- **The field of the torus side is homotopic to the turn along the knot.** -/
theorem exists_shellLoop : ∃ F : C(Circle × Annulus, posEndo),
    (∀ (t : ℝ) (w : Annulus), (F (Circle.exp t, w) : ℝ × ℂ →L[ℝ] ℝ × ℂ) =
      (axisTurn (phase w)).comp (shellField (t, w))) ∧
    F.Homotopic ((turnMap (ContinuousMap.id Circle)).comp ContinuousMap.fst) := by
  have := pathConnectedSpace_posEndo
  have hw0 : ∀ w : Annulus, (w : ℂ) ≠ 0 := fun w => norm_pos_iff.1 (one_pos.trans w.2.1)
  have hu : Continuous fun w : Annulus => phase w := continuous_iff_continuousAt.2 fun w =>
    (contMDiffAt_phase (hw0 w)).continuousAt.comp continuous_subtype_val.continuousAt
  have hs : Continuous fun x : ℝ × Annulus => shellField (x.1, x.2) :=
    continuousOn_shellField.comp_continuous (by fun_prop) fun x => x.2.2.1
  have hs' : Continuous fun x : ℝ × Annulus =>
      (⟨shellField (x.1, x.2), shellField_mem_posEndo x.2.2.1⟩ : posEndo) := hs.subtype_mk _
  obtain ⟨F, hF⟩ := exists_circleMap ((continuous_turnEndo.comp (hu.comp continuous_snd)).mul hs')
    fun t w => congrArg (turnEndo (phase w) * ·) (Subtype.ext (shellField_add t w))
  replace hF : ∀ t w, F (Circle.exp t, w) =
    turnEndo (phase w) * ⟨shellField (t, w), shellField_mem_posEndo w.2.1⟩ := hF
  refine ⟨F, fun t w => congrArg Subtype.val (hF t w), ?_⟩
  let U : C(Circle × Annulus, posEndo) :=
    ⟨fun x => turnEndo (phase x.2), continuous_turnEndo.comp (hu.comp continuous_snd)⟩
  let U' : C(Circle × Annulus, posEndo) :=
    ⟨fun x => turnEndo (phase x.2)⁻¹, continuous_turnEndo.comp (hu.comp continuous_snd).inv⟩
  let Q : C(Circle × Annulus, posEndo) :=
    ⟨fun x => turnEndo x.1, continuous_turnEndo.comp continuous_fst⟩
  let Q' : C(Circle × Annulus, posEndo) :=
    ⟨fun x => turnEndo x.1⁻¹, continuous_turnEndo.comp continuous_fst.inv⟩
  have hJ : swapEndo ∈ posEndo := by
    have h1 := mem_posEndo_of_mem_shellCone (swapEndo_comp_axisTurn_mem one_ne_zero)
    rwa [show phase 1 = 1 by simp [phase], inv_one, Circle.coe_one, axisTurn_one,
      ContinuousLinearMap.comp_id] at h1
  let J : C(Circle × Annulus, posEndo) := ContinuousMap.const _ ⟨swapEndo, hJ⟩
  have h1 : F = U * Q * (Q' * U' * F) := ContinuousMap.ext fun x => by
    show F x = turnEndo (phase x.2) * turnEndo x.1 *
      (turnEndo x.1⁻¹ * turnEndo (phase x.2)⁻¹ * F x)
    rw [← mul_assoc, ← turnEndo_mul, ← turnEndo_mul, ← turnEndo_mul,
      show phase x.2 * x.1 * (x.1⁻¹ * (phase x.2)⁻¹) = 1 by group, turnEndo_one, one_mul]
  have hN : ∀ x, ((Q' * U' * F) x : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∈ shellCone x.2 := fun ⟨z, w⟩ => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h2 : (Q' * U' * F) (Circle.exp t, w) =
        turnEndo (Circle.exp (-t)) * ⟨shellField (t, w), shellField_mem_posEndo w.2.1⟩ := by
      show turnEndo (Circle.exp t)⁻¹ * turnEndo (phase w)⁻¹ * F (Circle.exp t, w) = _
      rw [hF, ← mul_assoc, mul_assoc (turnEndo _), ← turnEndo_mul, inv_mul_cancel, turnEndo_one,
        mul_one, Circle.exp_neg]
    rw [h2]
    exact axisTurn_comp_shellField_mem (p := (t, w)) w.2.1
  have hN' : ∀ x, ((J * U') x : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∈ shellCone x.2 := fun x =>
    swapEndo_comp_axisTurn_mem (hw0 x.2)
  have h2 : (Q' * U' * F).Homotopic (J * U') :=
    homotopic_of_mem_convex (fun x => convex_shellCone x.2)
      (fun _ _ => mem_posEndo_of_mem_shellCone) hN hN'
  have h3 : U * Q * (1 * U') = (turnMap (ContinuousMap.id Circle)).comp ContinuousMap.fst :=
    ContinuousMap.ext fun x => by
      show turnEndo (phase x.2) * turnEndo x.1 * (1 * turnEndo (phase x.2)⁻¹) = turnEndo x.1
      rw [one_mul, ← turnEndo_mul, ← turnEndo_mul, mul_inv_cancel_comm]
  rw [h1, ← h3]
  exact (ContinuousMap.Homotopic.refl _).mul
    (h2.trans ((ContinuousMap.homotopic_const_one _).mul (ContinuousMap.Homotopic.refl _)))

end FurtherNotions.ClosureFrame

end
