/-
The geometry of a space with hyperboloid coordinates.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Centraliser
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Balls, geodesics and isometries in hyperboloid coordinates

A metric space with hyperboloid coordinates onto a finite-dimensional inner product space is a
model of hyperbolic space.  From this alone it follows that the coordinates are a homeomorphism,
that closed balls are compact, that intersections of two balls are connected, that two points lie
on a geodesic line, and that a distance-preserving map of a nonempty open set extends uniquely to
an isometry of the space.  These hold in every dimension and are the input of the Killing–Hopf
theorem of `Canon.Lemmas.Hyperbolic.Rigidity.KillingHopf`.

## Main results

* `Hyperbolic.HyperboloidCoord.IsModel.toHomeomorph`, `IsModel.properSpace`.
* `Hyperbolic.HyperboloidCoord.IsModel.isPreconnected_ball_inter_ball`.
* `Hyperbolic.HyperboloidCoord.IsModel.exists_isometry_geodesic`.
* `Hyperbolic.HyperboloidCoord.IsModel.exists_isometryEquiv_eqOn` and
  `IsModel.eq_of_forall_dist_eq`.
-/

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [MetricSpace X]

/-- The map `c` is a system of hyperboloid coordinates on the whole of a model of hyperbolic
space: it is onto, and the hyperbolic cosine of the distance is the Lorentz product. -/
structure IsModel (c : X → E) : Prop where
  /-- The hyperbolic cosine of the distance is the Lorentz product of the coordinates. -/
  cosh_dist : ∀ x y, cosh (dist x y) = time (c x) * time (c y) - ⟪c x, c y⟫
  /-- Every vector is the coordinate vector of a point. -/
  surjective : Function.Surjective c

/-- The Lorentz product of the pairs `(a, v)` and `(b, w)`, equal to `a b - ⟨v, w⟩`. -/
def lorentzProd : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 - ⟪x.2, y.2⟫)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]; ring)

/-- The formula of the Lorentz product of pairs. -/
theorem lorentzProd_apply (x y : ℝ × E) : lorentzProd x y = x.1 * y.1 - ⟪x.2, y.2⟫ :=
  rfl

/-- The point of the hyperboloid over the vector `v`, as a pair. -/
def lift (v : E) : ℝ × E :=
  (time v, v)

/-- The last coordinate is a continuous function. -/
theorem continuous_time {F : Type*} [NormedAddCommGroup F] : Continuous (time : F → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- The absolute value of the inner product of two vectors is less than the product of the last
coordinates of their points of the hyperboloid. -/
theorem abs_inner_lt_time_mul (v w : E) : |⟪v, w⟫| < time v * time w := by
  refine (abs_real_inner_le_norm v w).trans_lt ?_
  have h : ∀ u : E, ‖u‖ < time u := fun u => by
    refine (Real.lt_sqrt (norm_nonneg u)).2 ?_
    linarith
  exact mul_lt_mul'' (h v) (h w) (norm_nonneg v) (norm_nonneg w)

/-- The last coordinate is not linear near any point: if `a · time + ⟨b, ·⟩` vanishes on a
nonempty open set then `a` and `b` vanish. -/
theorem eq_zero_of_forall_time_add_inner [Nontrivial E] {V : Set E} (hV : IsOpen V)
    (hne : V.Nonempty) {a : ℝ} {b : E} (h : ∀ v ∈ V, a * time v + ⟪b, v⟫ = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hV v hv
  have hmem : ∀ w : E, ‖w‖ < δ → v + w ∈ V := fun w hw => hsub (by simpa using hw)
  obtain ⟨e, he⟩ := exists_norm_eq E (show 0 ≤ δ / 2 by positivity)
  have e0 := h v hv
  have e1 := h (v + e) (hmem e (by linarith))
  have e2 := h (v + -e) (hmem (-e) (by rw [norm_neg]; linarith))
  rw [inner_add_right] at e1
  rw [inner_add_right, inner_neg_right] at e2
  have hstrict : 2 * time v < time (v + e) + time (v + -e) := by
    have hs := time_pos (v + e)
    have ht := time_pos (v + -e)
    have he0 : 0 < ‖e‖ := by linarith
    have hdiff : 0 < ‖(v + e) - (v + -e)‖ ^ 2 := by
      rw [show (v + e) - (v + -e) = (2 : ℝ) • e by rw [two_smul]; abel, norm_smul]
      exact pow_pos (mul_pos (by norm_num) he0) 2
    rw [norm_sub_sq_real] at hdiff
    have hst : 1 + ⟪v + e, v + -e⟫ < time (v + e) * time (v + -e) := by
      refine (abs_lt_of_sq_lt_sq' ?_ (mul_pos hs ht).le).2
      rw [mul_pow, time_sq, time_sq]
      nlinarith [real_inner_mul_inner_self_le (v + e) (v + -e),
        real_inner_self_eq_norm_sq (v + e), real_inner_self_eq_norm_sq (v + -e)]
    have h1 : ⟪v + e, v + -e⟫ = ‖v‖ ^ 2 - ‖e‖ ^ 2 := by
      simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
        real_inner_comm e v]
      ring
    have hpar : ‖v + e‖ ^ 2 + ‖v + -e‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_right]
      ring
    refine (abs_lt_of_sq_lt_sq' ?_ (add_pos hs ht).le).2
    rw [mul_pow, time_sq, add_sq, time_sq, time_sq]
    linarith
  have ha : a = 0 := by
    have : a * (time (v + e) + time (v + -e) - 2 * time v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · linarith
  refine ⟨ha, ?_⟩
  subst ha
  by_contra hb
  have hpos : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e3 := h (v + (δ / (2 * ‖b‖)) • b) (hmem _ (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith))
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at e3
  have : 0 < δ / (2 * ‖b‖) * ‖b‖ ^ 2 := by positivity
  linarith

namespace IsModel

variable {c : X → E} (hm : IsModel c)

include hm

/-- The Lorentz product of the points of the hyperboloid is the hyperbolic cosine of the
distance. -/
theorem lorentzProd_lift (x y : X) : lorentzProd (lift (c x)) (lift (c y)) = cosh (dist x y) :=
  (hm.cosh_dist x y).symm

/-- Hyperboloid coordinates are injective. -/
theorem injective : Function.Injective c := fun x y h => by
  have e := hm.cosh_dist x y
  rw [h, real_inner_self_eq_norm_sq, ← sq, time_sq] at e
  by_contra hne
  have := Real.one_lt_cosh.2 (dist_pos.2 hne).ne'
  linarith

/-- Hyperboloid coordinates are continuous. -/
theorem continuous : Continuous c := by
  obtain ⟨o, ho⟩ := hm.surjective 0
  have ht : Continuous fun x => time (c x) := by
    simp only [← cosh_dist_origin hm.cosh_dist ho]
    fun_prop
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hkey : ∀ x, ‖c x - c y‖ =
      √((time (c x) - time (c y)) ^ 2 + 2 * (cosh (dist x y) - 1)) := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg (c x - c y))]
    congr 1
    rw [norm_sub_sq_real, hm.cosh_dist]
    linear_combination -(time_sq (c x)) - time_sq (c y)
  simp only [hkey]
  have hcont : Continuous fun x => √((time (c x) - time (c y)) ^ 2 + 2 * (cosh (dist x y) - 1)) :=
    by fun_prop
  simpa using hcont.tendsto y

/-- The inverse of hyperboloid coordinates is continuous. -/
theorem continuous_surjInv : Continuous (Function.surjInv hm.surjective) := by
  refine continuous_iff_continuous_dist.2 ?_
  have h : ∀ v w, dist (Function.surjInv hm.surjective v) (Function.surjInv hm.surjective w) =
      arcosh (time v * time w - ⟪v, w⟫) := fun v w => by
    rw [← arcosh_cosh (x := dist _ _) dist_nonneg, hm.cosh_dist,
      Function.surjInv_eq hm.surjective, Function.surjInv_eq hm.surjective]
  have h1 : ∀ v w : E, 1 ≤ time v * time w - ⟪v, w⟫ := fun v w => by
    rw [← Function.surjInv_eq hm.surjective v, ← Function.surjInv_eq hm.surjective w,
      ← hm.cosh_dist]
    exact one_le_cosh _
  simp only [h]
  exact Real.continuousOn_arcosh.comp_continuous
    (((continuous_time.comp continuous_fst).mul (continuous_time.comp continuous_snd)).sub
      continuous_inner) fun p => h1 p.1 p.2

/-- Hyperboloid coordinates as a homeomorphism onto the inner product space. -/
def toHomeomorph : X ≃ₜ E where
  toFun := c
  invFun := Function.surjInv hm.surjective
  left_inv := Function.leftInverse_surjInv ⟨hm.injective, hm.surjective⟩
  right_inv := Function.rightInverse_surjInv hm.surjective
  continuous_toFun := hm.continuous
  continuous_invFun := hm.continuous_surjInv

/-- A model of hyperbolic space of finite dimension has compact closed balls. -/
theorem properSpace [FiniteDimensional ℝ E] : ProperSpace X := by
  obtain ⟨o, ho⟩ := hm.surjective 0
  refine ⟨fun x r => ?_⟩
  have hsub : hm.toHomeomorph '' closedBall x r ⊆ closedBall 0 (cosh (|r| + dist o x)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff]
    have h1 : time (c y) ≤ cosh (|r| + dist o x) := by
      rw [← cosh_dist_origin hm.cosh_dist ho, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
        abs_of_nonneg (by positivity)]
      linarith [dist_triangle_right o y x, le_abs_self r, mem_closedBall.1 hy]
    refine le_trans ?_ h1
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← hm.toHomeomorph.isCompact_image]
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (hm.toHomeomorph.isClosed_image.2 isClosed_closedBall) hsub

/-- In hyperboloid coordinates the intersection of two balls is connected or empty. -/
theorem isPreconnected_ball_inter_ball (p q : X) (r s : ℝ) :
    IsPreconnected (ball p r ∩ ball q s) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_inter]
    exact isPreconnected_empty
  rcases le_or_gt s 0 with hs | hs
  · rw [ball_eq_empty.2 hs, inter_empty]
    exact isPreconnected_empty
  set ψ : E → X := fun u => hm.toHomeomorph.symm ((√(1 - ‖u‖ ^ 2))⁻¹ • u) with hψ
  have hdisc : ∀ u ∈ ball (0 : E) 1, 0 < √(1 - ‖u‖ ^ 2) := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])
  have hcont : ContinuousOn ψ (ball 0 1) := by
    refine hm.toHomeomorph.symm.continuous.comp_continuousOn (ContinuousOn.smul ?_ continuousOn_id)
    exact ContinuousOn.inv₀ (by fun_prop) fun u hu => (hdisc u hu).ne'
  have htime : ∀ u ∈ ball (0 : E) 1, time (c (ψ u)) = (√(1 - ‖u‖ ^ 2))⁻¹ ∧
      c (ψ u) = (√(1 - ‖u‖ ^ 2))⁻¹ • u := fun u hu => by
    have e : c (ψ u) = (√(1 - ‖u‖ ^ 2))⁻¹ • u := hm.toHomeomorph.apply_symm_apply _
    refine ⟨?_, e⟩
    have h0 := hdisc u hu
    have h2 : 0 ≤ 1 - ‖u‖ ^ 2 := le_of_lt (Real.sqrt_pos.1 h0)
    rw [e, time, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_smul, norm_inv,
      Real.norm_of_nonneg h0.le]
    field_simp
    rw [Real.sq_sqrt h2]
    ring
  have hball : ∀ (a : X) (t : ℝ), 0 < t → ∀ u ∈ ball (0 : E) 1,
      ψ u ∈ ball a t ↔ time (c a) - ⟪u, c a⟫ - cosh t * √(1 - ‖u‖ ^ 2) < 0 := by
    intro a t ht u hu
    have h0 := hdisc u hu
    obtain ⟨e1, e2⟩ := htime u hu
    have hiff : dist (ψ u) a < t ↔ cosh (dist (ψ u) a) < cosh t := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos ht]
    rw [mem_ball, hiff, hm.cosh_dist, e1, e2, real_inner_smul_left, sub_neg, ← mul_sub,
      inv_mul_lt_iff₀ h0, mul_comm]
  have hconc : ConcaveOn ℝ (ball (0 : E) 1) fun u : E => √(1 - ‖u‖ ^ 2) := by
    refine ⟨convex_ball _ _, fun u hu v hv a b ha hb hab => ?_⟩
    have hsq : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hu0 := hdisc u hu
    have hv0 := hdisc v hv
    have hu2 := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.1 hu0))
    have hv2 := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.1 hv0))
    simp only [smul_eq_mul]
    refine Real.le_sqrt_of_sq_le ?_
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (√(1 - ‖u‖ ^ 2) - √(1 - ‖v‖ ^ 2)), sq_nonneg (‖u‖ - ‖v‖),
      mul_nonneg ha hb, pow_le_pow_left₀ (norm_nonneg (a • u + (1 - a) • v)) hsq 2]
  have hconvex : ∀ (a : X) (t : ℝ),
      Convex ℝ {u ∈ ball (0 : E) 1 | time (c a) - ⟪u, c a⟫ - cosh t * √(1 - ‖u‖ ^ 2) < 0} := by
    intro a t
    refine ConvexOn.convex_lt (ConvexOn.sub ?_ (hconc.smul (cosh_pos t).le)) 0
    refine ⟨convex_ball _ _, fun u _ v _ a' b' _ _ hab => le_of_eq ?_⟩
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linear_combination -(time (c a)) * hab
  have himage : ball p r ∩ ball q s = ψ '' (
      {u ∈ ball (0 : E) 1 | time (c p) - ⟪u, c p⟫ - cosh r * √(1 - ‖u‖ ^ 2) < 0} ∩
      {u ∈ ball (0 : E) 1 | time (c q) - ⟪u, c q⟫ - cosh s * √(1 - ‖u‖ ^ 2) < 0}) := by
    ext x
    constructor
    · intro hx
      have hu : klein (c x) ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (norm_klein_lt_one _)
      have hψx : ψ (klein (c x)) = x := by
        apply hm.injective
        rw [(htime _ hu).2]
        have hne := (time_pos (c x)).ne'
        have h1 : ‖klein (c x)‖ = (time (c x))⁻¹ * ‖c x‖ := by
          rw [klein, norm_smul, norm_inv, Real.norm_of_nonneg (time_pos _).le]
        have h2 : 1 - ‖klein (c x)‖ ^ 2 = (time (c x))⁻¹ ^ 2 := by
          rw [h1]
          field_simp
          linarith [time_sq (c x)]
        have : √(1 - ‖klein (c x)‖ ^ 2) = (time (c x))⁻¹ := by
          rw [h2, Real.sqrt_sq (inv_nonneg.2 (time_pos _).le)]
        rw [this, inv_inv, klein, smul_smul, mul_inv_cancel₀ hne, one_smul]
      refine ⟨klein (c x), ⟨⟨hu, ?_⟩, hu, ?_⟩, hψx⟩
      · exact (hball p r hr _ hu).1 (by rw [hψx]; exact hx.1)
      · exact (hball q s hs _ hu).1 (by rw [hψx]; exact hx.2)
    · rintro ⟨u, ⟨⟨hu, h1⟩, -, h2⟩, rfl⟩
      exact ⟨(hball p r hr u hu).2 h1, (hball q s hs u hu).2 h2⟩
  rw [himage]
  exact ((hconvex p r).inter (hconvex q s)).isPreconnected.image _
    (hcont.mono fun u hu => hu.1.1)

/-- In hyperboloid coordinates balls are connected or empty. -/
theorem isPreconnected_ball (p : X) (r : ℝ) : IsPreconnected (ball p r) := by
  simpa only [inter_self] using hm.isPreconnected_ball_inter_ball p p r r

/-- A pair with Lorentz square one and positive Lorentz product with one point of the hyperboloid
is a point of the hyperboloid. -/
theorem exists_lift_eq {z : ℝ × E} (h1 : lorentzProd z z = 1) {p : X}
    (h2 : 0 < lorentzProd z (lift (c p))) : ∃ x, lift (c x) = z := by
  obtain ⟨x, hx⟩ := hm.surjective z.2
  refine ⟨x, Prod.ext ?_ hx⟩
  show time (c x) = z.1
  rw [lorentzProd_apply] at h1 h2
  rw [real_inner_self_eq_norm_sq] at h1
  rw [hx]
  have hsq : z.1 ^ 2 = time z.2 ^ 2 := by rw [time_sq]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h.symm
  · exfalso
    simp only [lift, h] at h2
    linarith [(abs_lt.1 (abs_inner_lt_time_mul z.2 (c p))).1]

/-- Two points of a model of hyperbolic space lie on a geodesic line. -/
theorem exists_isometry_geodesic [Nontrivial E] (p q : X) :
    ∃ γ : ℝ → X, Isometry γ ∧ γ 0 = p ∧ γ (dist p q) = q := by
  obtain ⟨q', hq', hqq'⟩ : ∃ q' : X, p ≠ q' ∧ (p = q ∨ q' = q) := by
    rcases eq_or_ne p q with h | h
    · have : Nontrivial X := hm.toHomeomorph.toEquiv.nontrivial
      obtain ⟨q', hq'⟩ := exists_ne p
      exact ⟨q', hq'.symm, Or.inl h⟩
    · exact ⟨q, h, Or.inr rfl⟩
  set d := dist p q' with hd
  have hd0 : sinh d ≠ 0 := fun h => (dist_pos.2 hq').ne' (sinh_eq_zero.1 h)
  set U : ℝ × E := (sinh d)⁻¹ • (lift (c q') - cosh d • lift (c p)) with hU
  have hPU : lorentzProd (lift (c p)) U = 0 := by
    simp only [hU, map_smul, map_sub, smul_eq_mul, hm.lorentzProd_lift, dist_self, cosh_zero, ← hd]
    ring
  have hUP : lorentzProd U (lift (c p)) = 0 := by
    rw [← hPU, lorentzProd_apply, lorentzProd_apply, real_inner_comm, mul_comm]
  have hUU : lorentzProd U U = -1 := by
    simp only [hU, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hm.lorentzProd_lift, dist_self, cosh_zero, dist_comm q' p, ← hd]
    field_simp
    linarith [cosh_sq d]
  have hline : ∀ t t' : ℝ, lorentzProd (cosh t • lift (c p) + sinh t • U)
      (cosh t' • lift (c p) + sinh t' • U) = cosh (t - t') := fun t t' => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hPU,
      hUP, hUU, hm.lorentzProd_lift, dist_self, cosh_zero]
    rw [cosh_sub]
    ring
  have hpt : ∀ t : ℝ, ∃ x, lift (c x) = cosh t • lift (c p) + sinh t • U := fun t =>
    hm.exists_lift_eq (by simpa using hline t t) (p := p) (by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hUP,
        hm.lorentzProd_lift, dist_self, cosh_zero]
      linarith [cosh_pos t])
  choose γ hγ using hpt
  have hiso : Isometry γ := Isometry.of_dist_eq fun t t' => by
    have e := hline t t'
    rw [← hγ, ← hγ, hm.lorentzProd_lift] at e
    rw [Real.dist_eq]
    exact cosh_strictMonoOn.injOn dist_nonneg (Set.mem_Ici.2 (abs_nonneg _))
      (e.trans (cosh_abs _).symm)
  have hlift : ∀ x y : X, lift (c x) = lift (c y) → x = y := fun x y h =>
    hm.injective (congrArg Prod.snd h)
  have h0 : γ 0 = p := hlift _ _ (by rw [hγ, cosh_zero, sinh_zero, one_smul, zero_smul, add_zero])
  refine ⟨γ, hiso, h0, ?_⟩
  rcases hqq' with h | h
  · rw [← h, dist_self, h0]
  · subst h
    refine hlift _ _ ?_
    rw [hγ, ← hd, hU, smul_smul, mul_inv_cancel₀ hd0, one_smul, add_sub_cancel]

/-- The points of the hyperboloid over a nonempty open set span all pairs: a pair with vanishing
Lorentz products with them is zero. -/
theorem eq_zero_of_forall_lorentzProd_lift [Nontrivial E] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) {z : ℝ × E} (h : ∀ u ∈ U, lorentzProd z (lift (c u)) = 0) : z = 0 := by
  obtain ⟨h1, h2⟩ := eq_zero_of_forall_time_add_inner (a := z.1) (b := -z.2)
    (hm.toHomeomorph.isOpenMap U hU) (hne.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      have e := h u hu
      rw [lorentzProd_apply] at e
      rw [inner_neg_left]
      exact e)
  exact Prod.ext h1 (neg_eq_zero.1 h2)

/-- Two points of a model of hyperbolic space with the same distances to the points of a
nonempty open set are equal. -/
theorem eq_of_forall_dist_eq [Nontrivial E] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    {x y : X} (h : ∀ u ∈ U, dist x u = dist y u) : x = y := by
  refine hm.injective (congrArg Prod.snd (sub_eq_zero.1
    (hm.eq_zero_of_forall_lorentzProd_lift hU hne (z := lift (c x) - lift (c y)) fun u hu => ?_)))
  rw [map_sub, LinearMap.sub_apply, hm.lorentzProd_lift, hm.lorentzProd_lift, h u hu, sub_self]

/-- A distance-preserving map of a nonempty open set of a finite-dimensional model of hyperbolic
space into it is, on the points of the hyperboloid, a linear map preserving the Lorentz
product. -/
theorem exists_linearEquiv_lift_eqOn [FiniteDimensional ℝ E] [Nontrivial E] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : X → X}
    (hφ : ∀ a ∈ U, ∀ b ∈ U, dist (φ a) (φ b) = dist a b) :
    ∃ T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E), (∀ x y, lorentzProd (T x) (T y) = lorentzProd x y) ∧
      ∀ a ∈ U, T (lift (c a)) = lift (c (φ a)) := by
  set S : Set (ℝ × E) := (fun u => lift (c u)) '' U with hS
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra hsp
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hsp)
    let z : ℝ × E := (f (1, 0), -((InnerProductSpace.toDual ℝ E).symm
      (LinearMap.toContinuousLinearMap (f.comp (LinearMap.inr ℝ ℝ E)))))
    have hz : ∀ w : ℝ × E, lorentzProd z w = f w := fun w => by
      rw [lorentzProd_apply]
      simp only [z, inner_neg_left, InnerProductSpace.toDual_symm_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.inr_apply]
      have hw : w = w.1 • ((1, 0) : ℝ × E) + (0, w.2) := by ext <;> simp
      rw [hw, map_add, map_smul, smul_eq_mul]
      simp [mul_comm]
    refine hf (LinearMap.ext fun w => ?_)
    rw [← hz, hm.eq_zero_of_forall_lorentzProd_lift hU hne (z := z) fun u hu =>
      (hz _).trans (hle (Submodule.subset_span ⟨u, hu, rfl⟩))]
    simp
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ S
  rw [hspan] at hBspan
  let bv : Module.Basis B ℝ (ℝ × E) := Module.Basis.mk hBli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan])
  choose u huU hu using fun b : B => hBS b.2
  have hbv : ∀ b : B, bv b = lift (c (u b)) := fun b => by
    rw [Module.Basis.mk_apply]
    exact (hu b).symm
  let T : (ℝ × E) →ₗ[ℝ] (ℝ × E) := bv.constr ℝ fun b => lift (c (φ (u b)))
  have hTb : ∀ b : B, T (bv b) = lift (c (φ (u b))) := fun b => bv.constr_basis ℝ _ b
  have hT : ∀ x y, lorentzProd (T x) (T y) = lorentzProd x y := by
    have h : (lorentzProd (E := E)).compl₁₂ T T = lorentzProd :=
      bv.ext fun i => bv.ext fun j => by
        rw [LinearMap.compl₁₂_apply, hTb, hTb, hbv, hbv, hm.lorentzProd_lift, hm.lorentzProd_lift,
          hφ _ (huU i) _ (huU j)]
    exact fun x y => LinearMap.congr_fun₂ h x y
  have hTi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx =>
      hm.eq_zero_of_forall_lorentzProd_lift hU hne fun a _ => ?_
    rw [← hT, hx, map_zero, LinearMap.zero_apply]
  let Te : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) := LinearEquiv.ofInjectiveEndo T hTi
  have hTU : ∀ a ∈ U, T (lift (c a)) = lift (c (φ a)) := fun a ha => by
    obtain ⟨z, hz⟩ := Te.surjective (T (lift (c a)) - lift (c (φ a)))
    have hz' : T z = T (lift (c a)) - lift (c (φ a)) := hz
    have : lorentzProd (T z) = 0 := LinearMap.ext fun w => by
      obtain ⟨w', rfl⟩ := Te.surjective w
      show lorentzProd (T z) (T w') = 0
      have h0 : (lorentzProd (T z)).comp T = 0 := bv.ext fun b => by
        rw [LinearMap.comp_apply, hz', map_sub, LinearMap.sub_apply, hT, hTb, hbv,
          hm.lorentzProd_lift, hm.lorentzProd_lift, hφ a ha _ (huU b), sub_self,
          LinearMap.zero_apply]
      exact LinearMap.congr_fun h0 w'
    have hz0 : z = 0 := hm.eq_zero_of_forall_lorentzProd_lift hU hne fun a' _ => by
      rw [← hT, this, LinearMap.zero_apply]
    rw [hz0, map_zero] at hz'
    exact sub_eq_zero.1 hz'.symm
  exact ⟨Te, hT, hTU⟩

/-- A distance-preserving map of a nonempty open set of a finite-dimensional model of hyperbolic
space into it is the restriction of an isometry of the space. -/
theorem exists_isometryEquiv_eqOn [FiniteDimensional ℝ E] [Nontrivial E] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : X → X}
    (hφ : ∀ a ∈ U, ∀ b ∈ U, dist (φ a) (φ b) = dist a b) :
    ∃ g : X ≃ᵢ X, ∀ a ∈ U, φ a = g a := by
  obtain ⟨Te, hT, hTU⟩ := hm.exists_linearEquiv_lift_eqOn hU hne hφ
  set T : ℝ × E → ℝ × E := ⇑Te
  obtain ⟨a₀, ha₀⟩ := hne
  have hpt : ∀ p, ∃ q, lift (c q) = T (lift (c p)) := fun p =>
    hm.exists_lift_eq (by rw [hT, hm.lorentzProd_lift, dist_self, cosh_zero]) (p := φ a₀)
      (by rw [← hTU a₀ ha₀, hT, hm.lorentzProd_lift]; exact cosh_pos _)
  choose g hg using hpt
  have hgiso : Isometry g := Isometry.of_dist_eq fun p q => by
    refine cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [← hm.lorentzProd_lift, ← hm.lorentzProd_lift, hg, hg, hT]
  have hgs : Function.Surjective g := fun q => by
    obtain ⟨z, hz⟩ := Te.surjective (lift (c q))
    have hz' : T z = lift (c q) := hz
    obtain ⟨p, hp⟩ := hm.exists_lift_eq (z := z)
      (by rw [← hT, hz', hm.lorentzProd_lift, dist_self, cosh_zero]) (p := a₀)
      (by rw [← hT, hz', hTU a₀ ha₀, hm.lorentzProd_lift]; exact cosh_pos _)
    exact ⟨p, hm.injective (congrArg Prod.snd
      (show lift (c (g p)) = lift (c q) by rw [hg, hp, hz']))⟩
  refine ⟨⟨Equiv.ofBijective g ⟨hgiso.injective, hgs⟩, hgiso⟩, fun a ha => ?_⟩
  exact hm.injective (congrArg Prod.snd
    (show lift (c (φ a)) = lift (c (g a)) by rw [← hTU a ha, ← hg]))

/-- An isometry of a model of hyperbolic space that fixes a nonempty open set is the identity. -/
theorem eq_one_of_forall_mem_apply_eq_self [Nontrivial E] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) {g : X ≃ᵢ X} (h : ∀ x ∈ U, g x = x) : g = 1 :=
  IsometryEquiv.ext fun q => hm.eq_of_forall_dist_eq hU hne fun x hx => by
    conv_lhs => rw [← h x hx, g.dist_eq]
    rfl

end IsModel

end Hyperbolic.HyperboloidCoord

end
