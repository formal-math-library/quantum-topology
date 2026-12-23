/-
The model function of a cancelling pair of index zero and one with a circle of minima.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.PlanarSystem
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Straighten
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# The ring model

On four-space, whose low system has one saddle of index one beyond a hole, there is a function
which is least on a circle about the hole, is a sum of squares in a tube about it, has no other
critical point up to a level above zero, and increases along the field near the zero level.

## Main definitions

* `HandleCalculus.Wall.IsRingModel`: such a function with the tube.

## Main results

* `HandleCalculus.Wall.exists_ringModel`: it exists.
-/

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A function `G` on an open set `U` of four-space for a low system with one saddle: below `1/4`
it is proper, it increases along the field where `|G| ≤ 1/4`, and its critical points there make
up the core of a tube in which it is `‖x‖² - 1` within radius `r`. -/
structure IsRingModel (Y : E4 → E4) (ψ : ℝ → E4 → E4) (z : E4) (G : E4 → ℝ) (U : Set E4)
    (T : CircleModel → E4) (r : ℝ) : Prop where
  isLowSystem : IsLowSystem Y ψ 0 fun _ : Fin 1 => z
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ G U
  isCompact : IsCompact {p | p ∈ U ∧ G p ≤ 1 / 4}
  subset_lowBasin : {p | p ∈ U ∧ G p ≤ 1 / 4} ⊆ lowBasin ψ 0 fun _ : Fin 1 => z
  source_low : (0 : E4) ∈ U ∧ G 0 < -(1 / 4)
  saddle_low : z ∈ U ∧ G z < -(1 / 4)
  increasing : ∀ p ∈ U, |G p| ≤ 1 / 4 → 0 < fderiv ℝ G p (Y p)
  critical : ∀ p ∈ U, G p ≤ 1 / 4 → fderiv ℝ G p = 0 → p ∈ T '' {q | q.1 = 0}
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ T
  injective : Injective T
  pos : 0 < r
  le_half : r ≤ 1 / 2
  apply_tube : ∀ (x : EuclideanSpace ℝ (Fin 3)) (θ : Circle), ‖x‖ < r →
    T (x, θ) ∈ U ∧ G (T (x, θ)) = ‖x‖ ^ 2 - 1

/-- The profile across the ring: least at `1/4`, and steep beyond `ρ₁` and `3`. -/
def ringProfile (e ρ₁ κ ρ : ℝ) : ℝ :=
  -1 + κ * Real.log (4 * ρ) ^ 2 +
    2 * (Real.smoothTransition ((ρ₁ - ρ) / (ρ₁ - e)) + Real.smoothTransition (ρ - 3))

/-- The derivative of the profile. -/
theorem hasDerivAt_ringProfile (e ρ₁ κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (ringProfile e ρ₁ κ) (2 * κ * Real.log (4 * ρ) / ρ +
      2 * (deriv Real.smoothTransition ((ρ₁ - ρ) / (ρ₁ - e)) * (-(ρ₁ - e)⁻¹) +
        deriv Real.smoothTransition (ρ - 3))) ρ := by
  have hst : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have hlog := (((hasDerivAt_id ρ).const_mul (4 : ℝ)).log (by simp [hρ.ne'])).fun_pow 2
  have h1 := (hst _).comp ρ (((hasDerivAt_id ρ).const_sub ρ₁).div_const (ρ₁ - e))
  have h2 := (hst _).comp ρ ((hasDerivAt_id ρ).sub_const 3)
  refine (((hlog.const_mul κ).const_add (-1)).add ((h1.add h2).const_mul 2)).congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, neg_div, one_div]
  field_simp

/-- The profile is smooth on positive numbers. -/
theorem contDiffAt_ringProfile (e ρ₁ κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞ (ringProfile e ρ₁ κ) ρ := by
  unfold ringProfile
  have hlog : ContDiffAt ℝ ∞ (fun ρ : ℝ => Real.log (4 * ρ)) ρ :=
    (contDiffAt_const.mul contDiffAt_id).log (by simp [hρ.ne'])
  exact (contDiffAt_const.add (contDiffAt_const.mul (hlog.pow 2))).add (contDiffAt_const.mul
    ((Real.smoothTransition.contDiffAt.comp ρ
      ((contDiffAt_const.sub contDiffAt_id).div_const _)).add
      (Real.smoothTransition.contDiffAt.comp ρ (contDiffAt_id.sub contDiffAt_const))))

/-- The tube about the ring of radius `1/2` about `c`, stretched by `a` across it. -/
def ringTube (c : ℂ) (a : ℝ) (q : CircleModel) : E4 :=
  Kirby.toR4 (⟨q.1 1, q.1 2⟩, c + (Real.exp (a * q.1 0) / 2) • (q.2 : ℂ))

/-- The second coordinate of a point of the ring tube. -/
theorem secondCoord_ringTube (c : ℂ) (a : ℝ) (q : CircleModel) :
    Kirby.secondCoord (ringTube c a q) = c + (Real.exp (a * q.1 0) / 2) • (q.2 : ℂ) := by
  apply Complex.ext <;> simp [ringTube, Kirby.secondCoord, Kirby.toR4_apply]

/-- The ring tube is an embedding. -/
theorem injective_ringTube (c : ℂ) {a : ℝ} (ha : a ≠ 0) : Injective (ringTube c a) := by
  rintro ⟨x, θ⟩ ⟨x', θ'⟩ h
  have h' := Prod.ext_iff.1 (Kirby.toR4.injective h)
  obtain ⟨h1, h2⟩ := h'
  simp only at h1 h2
  have hs : (Real.exp (a * x 0) / 2) • (θ : ℂ) = (Real.exp (a * x' 0) / 2) • (θ' : ℂ) :=
    add_left_cancel h2
  have he : Real.exp (a * x 0) / 2 = Real.exp (a * x' 0) / 2 := by
    have hn : ‖(Real.exp (a * x 0) / 2) • (θ : ℂ)‖ = ‖(Real.exp (a * x' 0) / 2) • (θ' : ℂ)‖ :=
      congrArg _ hs
    rwa [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have hx0 : x 0 = x' 0 := by
    have h0 := Real.exp_injective ((div_left_inj' two_ne_zero).1 he)
    exact mul_left_cancel₀ ha h0
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext i
    fin_cases i
    exacts [hx0, congrArg Complex.re h1, congrArg Complex.im h1]
  · rw [← he] at hs
    exact smul_right_injective ℂ (div_pos (Real.exp_pos _) two_pos).ne' hs

/-- The ring tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ringTube (c : ℂ) {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ (ringTube c a) := by
  let L : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] ℂ × ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (⟨y.1 1, y.1 2⟩, ⟨a * y.1 0, y.2⟩)
      invFun := fun q => (!₂[q.2.re / a, q.1.re, q.1.im], q.2.im)
      map_add' := fun y y' => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [mul_add]
      map_smul' := fun s y => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [mul_left_comm]
      left_inv := fun y => by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp [mul_div_cancel_left₀ _ ha]
      right_inv := fun q => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [mul_div_cancel₀ _ ha] }
  set g : EuclideanSpace ℝ (Fin 3) × ℝ → E4 := ringTube c a ∘ coverModel with hg
  have hge : g = fun y => Kirby.toR4 ((L y).1, c + (1 / 2 : ℝ) • Complex.exp (L y).2) := by
    funext y
    simp only [hg, comp_apply, ringTube, coverModel]
    congr 2
    have hL : (L y).2 = (a * y.1 0 : ℝ) + (y.2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [L]
    rw [hL, Complex.exp_add, ← Complex.ofReal_exp, ← Circle.coe_exp, Complex.real_smul,
      Complex.real_smul, ← mul_assoc]
    push_cast
    ring
  have hd : ContDiff ℝ ∞ g := by
    rw [hge]
    exact Kirby.toR4.contDiff.comp ((contDiff_fst.comp L.contDiff).prodMk
      (contDiff_const.add ((Complex.contDiff_exp.comp (contDiff_snd.comp L.contDiff)).const_smul
        (1 / 2 : ℝ))))
  have hgl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ g y := by
    intro y
    refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contMDiffOn_univ.2 hd.contMDiff) (mem_univ y) ?_
    set A : ℂ →L[ℝ] ℂ :=
      (1 / 2 : ℝ) • Complex.exp (L y).2 • (ContinuousLinearMap.id ℝ ℂ)
    have hA : HasFDerivAt (fun v : ℂ => c + (1 / 2 : ℝ) • Complex.exp v) A (L y).2 := by
      have h := ((Complex.hasDerivAt_exp (L y).2).hasFDerivAt.restrictScalars ℝ)
      refine ((h.const_smul (1 / 2 : ℝ)).const_add c).congr_fderiv ?_
      ext v
      simp [A, mul_comm]
    have hD : HasFDerivAt g ((Kirby.toR4 : (ℂ × ℂ) →L[ℝ] E4).comp
        (((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (A.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
          (L : _ →L[ℝ] ℂ × ℂ))) y := by
      rw [hge]
      have h2 : HasFDerivAt (fun q : ℂ × ℂ => c + (1 / 2 : ℝ) • Complex.exp q.2)
          (A.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (L y) := hA.comp (L y) hasFDerivAt_snd
      exact Kirby.toR4.hasFDerivAt.comp y ((hasFDerivAt_fst.prodMk h2).comp y L.hasFDerivAt)
    rw [mfderiv_eq_fderiv, hD.fderiv]
    show Bijective (⇑Kirby.toR4 ∘ Prod.map id (fun v => A v) ∘ ⇑L)
    refine Kirby.toR4.bijective.comp (Bijective.comp ?_ L.bijective)
    have hne : (1 / 2 : ℝ) • Complex.exp (L y).2 ≠ 0 :=
      smul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    refine Bijective.prodMap bijective_id (g := fun v => A v) ?_
    have hAv : (fun v => A v) = fun v => ((1 / 2 : ℝ) • Complex.exp (L y).2) * v := by
      funext v
      simp [A]
      ring
    rw [hAv]
    exact mulLeft_bijective₀ _ hne
  rintro ⟨x, θ⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := coverModel) (ψ := ringTube c a)
    (w := (x, t)) (isLocalDiffeomorph_coverModel (x, t)) (hgl (x, t))

open Kirby Kirby.PlanarHole

section Model

variable (D : Holes 1)

/-- The centre of the one hole. -/
private def holeCentre : ℂ := D.dir 0 / 2

/-- The square of the distance from the flat disc in the hole. -/
private def holeDistance (p : E4) : ℝ := ‖secondCoord p - holeCentre D‖ ^ 2

/-- Half the velocity of the square of the distance along the field. -/
private def holeVelocity (w : ℂ) : ℝ := inner ℝ (w - holeCentre D) (w - D.correction w)

/-- The function of the model. -/
private def ringHeight (ρ₁ κ : ℝ) (p : E4) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 + ringProfile (D.radius ^ 2) ρ₁ κ (holeDistance D p)

/-- The centre has norm `1/2`. -/
private theorem norm_holeCentre : ‖holeCentre D‖ = 1 / 2 := by simp [holeCentre, D.norm_dir]

/-- The squared radius of the hole is at most `1/400`. -/
private theorem sq_radius_le : D.radius ^ 2 ≤ 1 / 400 := by nlinarith [D.pos, D.le]

/-- The half velocity is continuous. -/
private theorem continuous_holeVelocity : Continuous (holeVelocity D) :=
  (continuous_id.sub continuous_const).inner
    (continuous_id.sub D.contDiff_correction.continuous)

/-- The differential of the squared distance. -/
private theorem hasFDerivAt_holeDistance (p : E4) : HasFDerivAt (holeDistance D)
    (2 • (innerSL ℝ (secondCoord p - holeCentre D)).comp secondCoordL) p := by
  have h := (secondCoordL.hasFDerivAt (x := p)).sub_const (holeCentre D)
  unfold holeDistance
  simpa [secondCoordL_apply] using h.norm_sq

/-- The differential of the squared distance at a vector. -/
private theorem innerSL_holeDistance (a : ℂ) (v : E4) :
    (2 • (innerSL ℝ a).comp secondCoordL : E4 →L[ℝ] ℝ) v = 2 * inner ℝ a (secondCoord v) := by
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, secondCoordL_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- The squared distance is smooth. -/
private theorem contDiff_holeDistance : ContDiff ℝ ∞ (holeDistance D) := by
  have h := (secondCoordL.contDiff (n := ∞)).sub (contDiff_const (c := holeCentre D))
  unfold holeDistance
  simpa [secondCoordL_apply] using h.norm_sq ℝ

/-- The field runs into the hole on its rim. -/
private theorem holeVelocity_neg_rim {w : ℂ} (hw : ‖w - holeCentre D‖ ^ 2 = D.radius ^ 2) :
    holeVelocity D w < 0 := by
  set p := liftSecond w
  have hp : secondCoord p = w := secondCoord_liftSecond w
  obtain ⟨d, hd, hder⟩ := D.exists_inward p 0 (by
    rw [hp]; exact (sq_eq_sq₀ (norm_nonneg _) D.pos.le).1 hw)
  have h := (hasFDerivAt_holeDistance D (D.flow 0 p)).comp_hasDerivAt (0 : ℝ)
    (D.hasDerivAt_flow p 0)
  have := h.unique (f := fun t => holeDistance D (D.flow t p)) hder
  rw [D.isFlowOf_flow.map_zero, innerSL_holeDistance, Holes.secondCoord_field, hp] at this
  simp only [holeVelocity]
  linarith

/-- The field runs into the hole near its rim. -/
private theorem exists_inward_radius : ∃ ρ₁, D.radius ^ 2 < ρ₁ ∧ ρ₁ ≤ 1 / 16 ∧ ∀ w : ℂ,
    D.radius ^ 2 ≤ ‖w - holeCentre D‖ ^ 2 → ‖w - holeCentre D‖ ^ 2 ≤ ρ₁ →
      holeVelocity D w < 0 := by
  have he := sq_radius_le D
  set S : Set ℂ := {w | ‖w - holeCentre D‖ ^ 2 ≤ 1 / 16 ∧
    D.radius ^ 2 ≤ ‖w - holeCentre D‖ ^ 2 ∧ 0 ≤ holeVelocity D w}
  have hn : Continuous fun w : ℂ => ‖w - holeCentre D‖ ^ 2 :=
    (continuous_id.sub continuous_const).norm.pow 2
  have hS : IsCompact S := (isCompact_closedBall (holeCentre D) 1).of_isClosed_subset
    ((isClosed_le hn continuous_const).inter ((isClosed_le continuous_const hn).inter
      (isClosed_le continuous_const (continuous_holeVelocity D)))) fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    nlinarith [norm_nonneg (w - holeCentre D), hw.1]
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · refine ⟨1 / 16, by linarith, le_rfl, fun w h1 h2 => not_le.1 fun h3 => ?_⟩
    exact (Set.eq_empty_iff_forall_notMem.1 hS0) w ⟨h2, h1, h3⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hS.exists_isMinOn hne hn.continuousOn
  have hlt : D.radius ^ 2 < ‖w₀ - holeCentre D‖ ^ 2 := lt_of_le_of_ne hw₀.2.1 fun H =>
    (holeVelocity_neg_rim D H.symm).not_ge hw₀.2.2
  refine ⟨(D.radius ^ 2 + ‖w₀ - holeCentre D‖ ^ 2) / 2, by linarith, by linarith [hw₀.1],
    fun w h1 h2 => not_le.1 fun h3 => ?_⟩
  have h4 : ‖w₀ - holeCentre D‖ ^ 2 ≤ ‖w - holeCentre D‖ ^ 2 :=
    hmin ⟨by linarith [hw₀.1], h1, h3⟩
  linarith

/-- Far from the hole the field leads away from it. -/
private theorem holeVelocity_pos {w : ℂ} (hw : 3 ≤ ‖w - holeCentre D‖ ^ 2) :
    0 < holeVelocity D w := by
  have h1 : 17 / 10 ≤ ‖w - holeCentre D‖ := by nlinarith [norm_nonneg (w - holeCentre D)]
  have hc := norm_holeCentre D
  have h0 : D.correction w = 0 := D.correction_eq_zero fun j => by_contra fun h => by
    obtain ⟨a1, a2, a3⟩ := mem_box_of_weight_ne_zero D.pos h
    have := Complex.norm_le_abs_re_add_abs_im (D.coord j w)
    rw [D.norm_coord, abs_of_pos (show 0 < (D.coord j w).re by nlinarith [D.pos, D.le])] at this
    have := norm_sub_le w (holeCentre D)
    linarith [D.le]
  have h2 : inner ℝ (w - holeCentre D) w =
      ‖w - holeCentre D‖ ^ 2 + inner ℝ (w - holeCentre D) (holeCentre D) := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_right, sub_add_cancel]
  have h3 := abs_real_inner_le_norm (w - holeCentre D) (holeCentre D)
  rw [hc] at h3
  rw [holeVelocity, h0, sub_zero, h2]
  nlinarith [(abs_le.1 h3).1]

variable {ρ₁ κ : ℝ}

/-- The function is smooth off the disc. -/
private theorem contDiffOn_ringHeight :
    ContDiffOn ℝ ∞ (ringHeight D ρ₁ κ) {p | 0 < holeDistance D p} := fun p hp => by
  have hproj : ∀ i : Fin 4, ContDiff ℝ ∞ fun p : E4 => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((((hproj 0).pow 2).add ((hproj 1).pow 2)).contDiffAt.add
    ((contDiffAt_ringProfile _ ρ₁ κ hp).comp p
      (contDiff_holeDistance D).contDiffAt)).contDiffWithinAt

/-- The differential of the function at a vector. -/
private theorem fderiv_ringHeight {p : E4} (hp : 0 < holeDistance D p) (v : E4) :
    fderiv ℝ (ringHeight D ρ₁ κ) p v = 2 * (p 0 * v 0 + p 1 * v 1) +
      (2 * κ * Real.log (4 * holeDistance D p) / holeDistance D p +
        2 * (deriv Real.smoothTransition
            ((ρ₁ - holeDistance D p) / (ρ₁ - D.radius ^ 2)) * (-(ρ₁ - D.radius ^ 2)⁻¹) +
          deriv Real.smoothTransition (holeDistance D p - 3))) *
        (2 * inner ℝ (secondCoord p - holeCentre D) (secondCoord v)) := by
  have hsq : ∀ i : Fin 4, HasFDerivAt (fun q : E4 => q i ^ 2)
      ((2 * p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)
    simpa using h.pow 2
  have h := ((hsq 0).fun_add (hsq 1)).fun_add
    ((hasDerivAt_ringProfile (D.radius ^ 2) ρ₁ κ hp).comp_hasFDerivAt p
      (hasFDerivAt_holeDistance D p))
  rw [show fderiv ℝ (ringHeight D ρ₁ κ) p = _ from h.fderiv]
  rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, innerSL_holeDistance]
  simp
  ring

/-- Below level `1/4` the squared distance stays between those of the steep parts. -/
private theorem range_of_le {p : E4} (hρ₁ : D.radius ^ 2 < ρ₁) (hκ : 0 ≤ κ)
    (hG : ringHeight D ρ₁ κ p ≤ 1 / 4) :
    (D.radius ^ 2 < holeDistance D p ∧ holeDistance D p < 4) ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 5 / 4 := by
  simp only [ringHeight, ringProfile] at hG
  have hκ2 : 0 ≤ κ * Real.log (4 * holeDistance D p) ^ 2 := by positivity
  have h1 := Real.smoothTransition.nonneg (holeDistance D p - 3)
  have h2 := Real.smoothTransition.nonneg
    ((ρ₁ - holeDistance D p) / (ρ₁ - D.radius ^ 2))
  refine ⟨⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩, by linarith⟩
  · rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))] at hG
    linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ holeDistance D p - 3 by linarith)] at hG
    linarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The function increases along the field near level zero. -/
private theorem fderiv_field_pos {V B : ℝ} (hρ₁ : D.radius ^ 2 < ρ₁) (hρ₁' : ρ₁ ≤ 1 / 16)
    (hin : ∀ w : ℂ, D.radius ^ 2 ≤ ‖w - holeCentre D‖ ^ 2 → ‖w - holeCentre D‖ ^ 2 ≤ ρ₁ →
      holeVelocity D w < 0)
    (hV : ∀ w ∈ closedBall (holeCentre D) 2, ‖holeVelocity D w‖ ≤ V)
    (hB : ∀ x, D.radius ^ 2 ≤ x → x ≤ 4 → |Real.log (4 * x)| ≤ B) (hκ : 0 < κ)
    (hκB : κ * B ^ 2 ≤ 1 / 4) (hκV : κ * (32 * B * V + 1) ≤ D.radius ^ 2) {p : E4}
    (hp : 0 < holeDistance D p) (hG : |ringHeight D ρ₁ κ p| ≤ 1 / 4) :
    0 < fderiv ℝ (ringHeight D ρ₁ κ) p (D.field p) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := range_of_le D hρ₁ hκ.le (abs_le.1 hG).2
  rw [fderiv_ringHeight D hp, (D.field_apply_first p).1, (D.field_apply_first p).2,
    Holes.secondCoord_field, ← holeVelocity]
  have he0 : 0 < D.radius ^ 2 := pow_pos D.pos 2
  set e := D.radius ^ 2
  set x := holeDistance D p with hx
  set v := holeVelocity D (secondCoord p)
  set L := Real.log (4 * x)
  set a := deriv Real.smoothTransition ((ρ₁ - x) / (ρ₁ - e)) * (-(ρ₁ - e)⁻¹)
  set b := deriv Real.smoothTransition (x - 3)
  have hmono : ∀ y, 0 ≤ deriv Real.smoothTransition y := fun y =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hbump : 0 ≤ (a + b) * v := by
    by_cases hlo : x < ρ₁
    · have ha : a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hmono _) (neg_nonpos.2 (inv_nonneg.2 (by linarith)))
      rw [show b = 0 from Real.deriv_smoothTransition_of_nonpos (by linarith), add_zero]
      exact mul_nonneg_of_nonpos_of_nonpos ha (hin _ h1.le hlo.le).le
    rw [show a = 0 from mul_eq_zero_of_left (Real.deriv_smoothTransition_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _, zero_add]
    by_cases hhi : 3 ≤ x
    · exact mul_nonneg (hmono _) (holeVelocity_pos D hhi).le
    · rw [show b = 0 from Real.deriv_smoothTransition_of_nonpos (by linarith), zero_mul]
  have hβ' : (2 * κ * L / x + 2 * (a + b)) * (2 * v) =
      4 * (κ / x * (L * v)) + 4 * ((a + b) * v) := by ring
  rw [hβ']
  by_cases hz : 1 / 8 ≤ p 0 ^ 2 + p 1 ^ 2
  · have hv : |v| ≤ V := hV _ (by
      rw [mem_closedBall, dist_eq_norm]
      simp only [x, holeDistance] at h2
      nlinarith [norm_nonneg (secondCoord p - holeCentre D)])
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x h1.le h2.le)
    have hL : |L * v| ≤ B * V := by
      rw [abs_mul]; exact mul_le_mul (hB x h1.le h2.le) hv (abs_nonneg _) hB0
    have hk : κ / x ≤ κ / e := div_le_div_of_nonneg_left hκ.le he0 h1.le
    have hk2 : 32 * (κ / e * (B * V)) < 1 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_lt_one he0]
      nlinarith
    have hm := mul_le_mul hk hL (abs_nonneg _) (div_nonneg hκ.le he0.le)
    rw [← abs_of_pos (div_pos hκ (he0.trans h1)), ← abs_mul] at hm
    nlinarith [neg_abs_le (κ / x * (L * v))]
  push Not at hz
  have hβlow : -3 / 8 < ringProfile e ρ₁ κ x := by
    simp only [ringHeight] at hG
    linarith [(abs_le.1 hG).1]
  have hL2 : κ * L ^ 2 ≤ 1 / 4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) hκB
    exact sq_le_sq' (abs_le.1 (hB x h1.le h2.le)).1 (abs_le.1 (hB x h1.le h2.le)).2
  have hside : x < ρ₁ ∨ 3 < x := by
    by_contra! hno
    simp only [ringProfile] at hβlow
    rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hno.1]) (by linarith)),
      Real.smoothTransition.zero_of_nonpos (show x - 3 ≤ 0 by linarith [hno.2])] at hβlow
    linarith
  have hLv : 0 < L * v := by
    rcases hside with h | h
    · exact mul_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) (hin _ h1.le h.le)
    · exact mul_pos (Real.log_pos (by linarith)) (holeVelocity_pos D h.le)
  have := mul_pos (div_pos hκ (he0.trans h1)) hLv
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Below level `1/4` the critical points are on the ring. -/
private theorem mem_ring_of_fderiv_eq_zero (a : ℝ) (hρ₁ : D.radius ^ 2 < ρ₁)
    (hρ₁' : ρ₁ ≤ 1 / 16) (hκ : 0 < κ) {p : E4} (hp : 0 < holeDistance D p)
    (hG : ringHeight D ρ₁ κ p ≤ 1 / 4) (hd : fderiv ℝ (ringHeight D ρ₁ κ) p = 0) :
    p ∈ ringTube (holeCentre D) a '' {q | q.1 = 0} := by
  obtain ⟨⟨h1, h2⟩, -⟩ := range_of_le D hρ₁ hκ.le hG
  have hv : ∀ v, fderiv ℝ (ringHeight D ρ₁ κ) p v = 0 := fun v => by rw [hd]; rfl
  have h0 : ∀ i : Fin 4, i = 0 ∨ i = 1 → p i = 0 := fun i hi => by
    have := hv (EuclideanSpace.single i 1)
    rw [fderiv_ringHeight D hp] at this
    have hs : secondCoord (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      rcases hi with rfl | rfl <;> apply Complex.ext <;> simp [secondCoord]
    rw [hs, inner_zero_right] at this
    rcases hi with rfl | rfl <;> simpa using this
  have hnorm : ‖secondCoord p - holeCentre D‖ ^ 2 = holeDistance D p := rfl
  have hβ := hv (liftSecond (secondCoord p - holeCentre D))
  rw [fderiv_ringHeight D hp, secondCoord_liftSecond, real_inner_self_eq_norm_sq, hnorm,
    h0 0 (.inl rfl), h0 1 (.inr rfl)] at hβ
  simp only [zero_mul, add_zero, mul_zero, zero_add, mul_eq_zero, OfNat.ofNat_ne_zero,
    hp.ne', or_self, or_false] at hβ
  set x := holeDistance D p
  have he : 0 < D.radius ^ 2 := pow_pos D.pos 2
  have hx : x = 1 / 4 := by
    by_cases hlo : x < ρ₁
    · rw [Real.deriv_smoothTransition_of_nonpos (show x - 3 ≤ 0 by linarith), add_zero] at hβ
      have hn : 2 * κ * Real.log (4 * x) / x < 0 := div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (Real.log_neg (by linarith) (by linarith))) hp
      have hd' : deriv Real.smoothTransition ((ρ₁ - x) / (ρ₁ - D.radius ^ 2)) *
          (-(ρ₁ - D.radius ^ 2)⁻¹) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        Real.smoothTransition.monotone.deriv_nonneg (neg_nonpos.2 (inv_nonneg.2 (by linarith)))
      linarith
    rw [Real.deriv_smoothTransition_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      zero_mul, zero_add] at hβ
    by_cases hhi : 3 ≤ x
    · have h3 : 0 < 2 * κ * Real.log (4 * x) / x :=
        div_pos (mul_pos (by linarith) (Real.log_pos (by linarith))) hp
      linarith [Real.smoothTransition.monotone.deriv_nonneg (x := x - 3)]
    rw [Real.deriv_smoothTransition_of_nonpos (show x - 3 ≤ 0 by linarith), mul_zero, add_zero,
      div_eq_zero_iff] at hβ
    rcases hβ with h | h
    · rcases Real.log_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by linarith)) with h | h | h <;>
        linarith
    · linarith
  have hn : ‖secondCoord p - holeCentre D‖ = 1 / 2 := by
    nlinarith [norm_nonneg (secondCoord p - holeCentre D)]
  let θ : Circle := ⟨(2 : ℝ) • (secondCoord p - holeCentre D), by
    rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
    simp [hn]⟩
  refine ⟨(0, θ), rfl, ?_⟩
  have hs : (Real.exp (a * (0 : EuclideanSpace ℝ (Fin 3)) 0) / 2) • (θ : ℂ) =
      secondCoord p - holeCentre D := by
    simp [θ]
  rw [ringTube]
  simp only [hs, add_sub_cancel]
  ext i
  fin_cases i <;> simp [toR4_apply, secondCoord, h0 0 (.inl rfl), h0 1 (.inr rfl)]

/-- In a thin enough ring tube the function is the norm squared less one. -/
private theorem ringHeight_ringTube (hρ₁ : D.radius ^ 2 < ρ₁) (hρ₁' : ρ₁ ≤ 1 / 16)
    (hκ : 0 < κ) (x : EuclideanSpace ℝ (Fin 3)) (θ : Circle) (hx : ‖x‖ < √κ / 2) :
    0 < holeDistance D (ringTube (holeCentre D) (1 / (2 * √κ)) (x, θ)) ∧
      ringHeight D ρ₁ κ (ringTube (holeCentre D) (1 / (2 * √κ)) (x, θ)) = ‖x‖ ^ 2 - 1 := by
  set a := 1 / (2 * √κ) with ha
  have hsκ := Real.sqrt_pos.2 hκ
  have hρT : holeDistance D (ringTube (holeCentre D) a (x, θ)) =
      Real.exp (2 * a * x 0) / 4 := by
    rw [holeDistance, secondCoord_ringTube, add_sub_cancel_left, norm_smul, Circle.norm_coe,
      Real.norm_of_nonneg (by positivity), mul_one, div_pow, ← Real.exp_nat_mul]
    ring_nf
  have hax : |2 * a * x 0| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a), ha]
    rw [show 2 * (1 / (2 * √κ)) * |x 0| = |x 0| / √κ by field_simp, div_le_iff₀ hsκ]
    have hb : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    linarith
  have hlo : (1 : ℝ) / 2 ≤ Real.exp (2 * a * x 0) := by
    linarith [Real.add_one_le_exp (2 * a * x 0), (abs_le.1 hax).1]
  have hhi : Real.exp (2 * a * x 0) ≤ 2 := by
    have h1 : Real.exp (2 * a * x 0) * Real.exp (-(2 * a * x 0)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp (-(2 * a * x 0)), (abs_le.1 hax).2,
      Real.exp_pos (2 * a * x 0)]
  have hk : κ * (2 * a * x 0) ^ 2 = x 0 ^ 2 := by
    rw [show 2 * a * x 0 = x 0 / √κ by simp only [a]; field_simp, div_pow,
      Real.sq_sqrt hκ.le, mul_div_cancel₀ _ hκ.ne']
  refine ⟨by rw [hρT]; positivity, ?_⟩
  rw [ringHeight, hρT, ringProfile,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    Real.smoothTransition.zero_of_nonpos (show Real.exp (2 * a * x 0) / 4 - 3 ≤ 0 by linarith),
    show 4 * (Real.exp (2 * a * x 0) / 4) = Real.exp (2 * a * x 0) by ring, Real.log_exp, hk,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [ringTube, toR4_apply]
  ring

/-- The sublevel at `1/4` is compact. -/
private theorem isCompact_sublevel (hρ₁ : D.radius ^ 2 < ρ₁) (hκ : 0 ≤ κ) :
    IsCompact {p | p ∈ {q | 0 < holeDistance D q} ∧ ringHeight D ρ₁ κ p ≤ 1 / 4} := by
  have he : 0 < D.radius ^ 2 := pow_pos D.pos 2
  have hcl : IsClosed ({p | D.radius ^ 2 ≤ holeDistance D p} ∩
      ringHeight D ρ₁ κ ⁻¹' Iic (1 / 4)) :=
    ((contDiffOn_ringHeight D).mono fun p (hp : D.radius ^ 2 ≤ holeDistance D p) =>
      lt_of_lt_of_le he hp).continuousOn.preimage_isClosed_of_isClosed
      (isClosed_le continuous_const (contDiff_holeDistance D).continuous) isClosed_Iic
  have heq : {p | p ∈ {q | 0 < holeDistance D q} ∧ ringHeight D ρ₁ κ p ≤ 1 / 4} =
      {p | D.radius ^ 2 ≤ holeDistance D p} ∩ ringHeight D ρ₁ κ ⁻¹' Iic (1 / 4) := by
    ext p
    exact ⟨fun h => ⟨(range_of_le D hρ₁ hκ h.2).1.1.le, h.2⟩,
      fun h => ⟨lt_of_lt_of_le he h.1, h.2⟩⟩
  rw [heq]
  refine (isCompact_closedBall (0 : E4) 4).of_isClosed_subset hcl fun p hp => ?_
  obtain ⟨⟨-, h2⟩, hz⟩ := range_of_le D hρ₁ hκ hp.2
  simp only [holeDistance] at h2
  have h3 : ‖secondCoord p‖ ≤ 5 / 2 := by
    have := norm_le_norm_sub_add (secondCoord p) (holeCentre D)
    rw [norm_holeCentre] at this
    have : ‖secondCoord p - holeCentre D‖ ≤ 2 := by
      nlinarith [norm_nonneg (secondCoord p - holeCentre D)]
    linarith
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_sq_eq_add p, norm_nonneg p, norm_nonneg (secondCoord p)]

/-- The values at the source and the saddle. -/
private theorem zeros_low {B : ℝ} (hρ₁ : D.radius ^ 2 < ρ₁) (hρ₁' : ρ₁ ≤ 1 / 16)
    (hB : ∀ x, D.radius ^ 2 ≤ x → x ≤ 4 → |Real.log (4 * x)| ≤ B) (hκ : 0 < κ)
    (hκB : κ * B ^ 2 ≤ 1 / 4) :
    (0 < holeDistance D 0 ∧ ringHeight D ρ₁ κ 0 < -(1 / 4)) ∧
      0 < holeDistance D (D.saddle 0) ∧ ringHeight D ρ₁ κ (D.saddle 0) < -(1 / 4) := by
  have he := sq_radius_le D
  have hc := norm_holeCentre D
  have hρz : holeDistance D (D.saddle 0) = 1 / 16 := by
    rw [holeDistance, Holes.saddle, secondCoord_liftSecond, holeCentre,
      show D.dir 0 * (3 / 4 : ℝ) - D.dir 0 / 2 = D.dir 0 * ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      norm_mul, D.norm_dir, Complex.norm_real]
    norm_num
  have hρ0 : holeDistance D 0 = 1 / 4 := by
    rw [holeDistance, ← secondCoordL_apply, map_zero, zero_sub, norm_neg, hc]
    norm_num
  have hs : D.saddle 0 0 = 0 ∧ D.saddle 0 1 = 0 := by simp [Holes.saddle, liftSecond_apply]
  have hB' := abs_le.1 (hB (1 / 16) (by linarith) (by norm_num))
  refine ⟨⟨by rw [hρ0]; norm_num, ?_⟩, by rw [hρz]; norm_num, ?_⟩
  · rw [ringHeight, hρ0, ringProfile,
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.zero_of_nonpos (show (1 / 4 : ℝ) - 3 ≤ 0 by norm_num)]
    norm_num
  · rw [ringHeight, hρz, ringProfile, hs.1, hs.2,
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.zero_of_nonpos (show (1 / 16 : ℝ) - 3 ≤ 0 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' hB'.1 hB'.2) hκ.le]

end Model

/-- The model exists. -/
theorem exists_ringModel : ∃ (Y : E4 → E4) (ψ : ℝ → E4 → E4) (z : E4) (G : E4 → ℝ) (U : Set E4)
    (T : CircleModel → E4) (r : ℝ), IsRingModel Y ψ z G U T r := by
  obtain ⟨D⟩ := nonempty_holes 1
  obtain ⟨ρ₁, hρ₁, hρ₁', hin⟩ := exists_inward_radius D
  set e := D.radius ^ 2
  have he : 0 < e := pow_pos D.pos 2
  obtain ⟨V, hV⟩ := (isCompact_closedBall (holeCentre D) 2).exists_bound_of_continuousOn
    (continuous_holeVelocity D).continuousOn
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV _ (mem_closedBall_self zero_le_two))
  set B := |Real.log (4 * e)| + |Real.log 16| + 1
  have hB1 : 0 < B := by positivity
  have hB : ∀ x, e ≤ x → x ≤ 4 → |Real.log (4 * x)| ≤ B := fun x h1 h2 => by
    have ha := Real.log_le_log (by linarith) (by linarith : 4 * e ≤ 4 * x)
    have hb := Real.log_le_log (by linarith) (by linarith : 4 * x ≤ 16)
    simp only [B]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (4 * e)), le_abs_self (Real.log 16),
      abs_nonneg (Real.log (4 * e)), abs_nonneg (Real.log 16)]
  set κ := min (1 / (4 * B ^ 2)) (e / (32 * B * V + 1))
  have hκ : 0 < κ := lt_min (by positivity) (div_pos he (by positivity))
  have hκB : κ * B ^ 2 ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg B)).trans_eq (by field_simp)
  have hκV : κ * (32 * B * V + 1) ≤ e :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨h0, hz⟩ := zeros_low D hρ₁ hρ₁' hB hκ hκB
  have ha : 1 / (2 * √κ) ≠ 0 := by positivity
  refine ⟨D.field, D.flow, D.saddle 0, ringHeight D ρ₁ κ, {p | 0 < holeDistance D p},
    ringTube (holeCentre D) (1 / (2 * √κ)), min (1 / 4) (√κ / 2), ?_⟩
  exact
    { isLowSystem :=
        { isFlow := D.isFlowOf_flow
          contMDiff_field := D.isLowSystem.contMDiff_field
          source := D.isLowSystem.source
          saddle := fun _ => D.isLowSystem.saddle 0
          injective := injective_of_subsingleton _
          branch := fun _ => D.isLowSystem.branch 0 }
      isOpen := isOpen_lt continuous_const (contDiff_holeDistance D).continuous
      contDiffOn := contDiffOn_ringHeight D
      isCompact := isCompact_sublevel D hρ₁ hκ.le
      subset_lowBasin := fun p hp => (D.mem_lowBasin fun j => by
          rw [Subsingleton.elim j 0]
          exact le_of_lt ((sq_lt_sq₀ D.pos.le (norm_nonneg _)).1
            (range_of_le D hρ₁ hκ.le hp.2).1.1)).imp id fun ⟨u, hu⟩ => ⟨0, by
        rwa [Subsingleton.elim u 0] at hu⟩
      source_low := h0
      saddle_low := hz
      increasing := fun p hp hG =>
        fderiv_field_pos D hρ₁ hρ₁' hin hV hB hκ hκB hκV hp hG
      critical := fun p hp hG => mem_ring_of_fderiv_eq_zero D _ hρ₁ hρ₁' hκ hp hG
      isLocalDiffeomorph := isLocalDiffeomorph_ringTube _ ha
      injective := injective_ringTube _ ha
      pos := lt_min (by norm_num) (by positivity)
      le_half := (min_le_left _ _).trans (by norm_num)
      apply_tube := fun x θ hx =>
        ringHeight_ringTube D hρ₁ hρ₁' hκ x θ (hx.trans_le (min_le_right _ _)) }

end HandleCalculus.Wall

end
