/-
The complex Hopf link with a third circle, and the slide of its second circle over the first one.
-/
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.HopfLinking

/-!
# The complex Hopf link with a third circle

To the two circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the complex Hopf link of the
3-sphere a third circle `t ↦ (4i/7, e^{it}) / √(1 + 16/49)` is added.  It lies on the torus
`|z| = (4/7) |w|`, between the solid tori `|w| < √2 |z|` and `2 |z| < |w|` of `Kirby.hopfTube`,
and a solid torus around it, on the disc of radius `1/20` about `4i/7`, is disjoint from these
two.  The band `Kirby.hopfBand k` from the second circle to the parallel of the first one passes
through the points `(x e^{-iπy}, e^{iθ}) / √(1 + x²)` with `0 ≤ y ≤ 1`, whose first coordinate
has imaginary part at most `0`: it misses the third circle.  So the second circle slides over the
first one in the link with three components as it does in the complex Hopf link.

## Main definitions and results

* `Kirby.tripleHopf`: the link with three components.
* `Kirby.tripleTube k`: its tube, twisted `k` times around the first circle.
* `Kirby.tripleSlide k`: the link after the second circle has been slid over the first one.
* `Kirby.sublink_tripleHopf`: the first two components form the complex Hopf link.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

/-- A statement about the three elements of `Fin 3` holds for all of them if it holds for each. -/
theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The centre `4i/7` of the disc of the third solid torus. -/
def tripleCentre : ℂ := ((4 / 7 : ℝ) : ℂ) * Complex.I

/-- The modulus of the centre of the third disc. -/
theorem norm_tripleCentre : ‖tripleCentre‖ = 4 / 7 := by
  unfold tripleCentre
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  norm_num

/-- The imaginary part of the centre of the third disc. -/
theorem im_tripleCentre : tripleCentre.im = 4 / 7 := by
  unfold tripleCentre
  simp

/-- The points of the third disc have modulus between `1/2` and `7/10`. -/
theorem norm_univBall_tripleCentre (w : ℂ) :
    1 / 2 < ‖OpenPartialHomeomorph.univBall tripleCentre (1 / 20) w‖ ∧
      ‖OpenPartialHomeomorph.univBall tripleCentre (1 / 20) w‖ < 7 / 10 := by
  set v := OpenPartialHomeomorph.univBall tripleCentre (1 / 20) w with hv
  have h : ‖v - tripleCentre‖ < 1 / 20 :=
    mem_ball_iff_norm.1 (ThinTube.univBall_mem_ball (by norm_num) w)
  have h1 : ‖tripleCentre‖ ≤ ‖v‖ + ‖v - tripleCentre‖ := by
    have h0 := norm_sub_le v (v - tripleCentre)
    rwa [sub_sub_cancel] at h0
  have h2 : ‖v‖ ≤ ‖tripleCentre‖ + ‖v - tripleCentre‖ := by
    have h0 := norm_add_le tripleCentre (v - tripleCentre)
    rwa [add_sub_cancel] at h0
  rw [norm_tripleCentre] at h1 h2
  constructor <;> linarith

/-- The three solid tori of the complex Hopf link with a third circle, as maps into `ℝ⁴`: the
two solid tori of the complex Hopf link, and the tube of the great circle `t ↦ (0, e^{it})` on the
disc of radius `1/20` about `4i/7`, reparametrized by `ℂ`. -/
def tripleTubeFun (k : ℤ) (i : Fin 3) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then hopfTubeFun k 0 p
  else if i = 1 then hopfTubeFun k 1 p
  else coTubeFun (p.1, OpenPartialHomeomorph.univBall tripleCentre (1 / 20) p.2)

/-- The first solid torus. -/
theorem tripleTubeFun_zero (k : ℤ) : tripleTubeFun k 0 = hopfTubeFun k 0 :=
  funext fun _ => if_pos rfl

/-- The second solid torus. -/
theorem tripleTubeFun_one (k : ℤ) : tripleTubeFun k 1 = hopfTubeFun k 1 :=
  funext fun _ => (if_neg (by decide)).trans (if_pos rfl)

/-- The third solid torus. -/
theorem tripleTubeFun_two (k : ℤ) : tripleTubeFun k 2 = fun p : ℝ × ℂ =>
    coTubeFun (p.1, OpenPartialHomeomorph.univBall tripleCentre (1 / 20) p.2) :=
  funext fun _ => (if_neg (by decide)).trans (if_neg (by decide))

/-- The three solid tori are smooth maps into `ℝ⁴`. -/
theorem contDiff_tripleTubeFun (k : ℤ) (i : Fin 3) : ContDiff ℝ ∞ (tripleTubeFun k i) := by
  refine forall_fin_three (P := fun i => ContDiff ℝ ∞ (tripleTubeFun k i)) ?_ ?_ ?_ i
  · rw [tripleTubeFun_zero]
    exact contDiff_hopfTubeFun k 0
  · rw [tripleTubeFun_one]
    exact contDiff_hopfTubeFun k 1
  · rw [tripleTubeFun_two]
    exact contDiff_comp_univBall contDiff_coTubeFun _

/-- The three solid tori lie on the unit sphere. -/
theorem tripleTubeFun_mem_sphere (k : ℤ) (i : Fin 3) (p : ℝ × ℂ) :
    tripleTubeFun k i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  refine forall_fin_three
    (P := fun i => tripleTubeFun k i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ?_ ?_ ?_ i
  · rw [tripleTubeFun_zero]
    exact hopfTubeFun_mem_sphere k 0 p
  · rw [tripleTubeFun_one]
    exact hopfTubeFun_mem_sphere k 1 p
  · rw [tripleTubeFun_two]
    exact coTubeFun_mem_sphere _

/-- The three solid tori have period `2π` in the circle variable. -/
theorem tripleTubeFun_add_two_pi (k : ℤ) (i : Fin 3) (t : ℝ) (w : ℂ) :
    tripleTubeFun k i (t + 2 * π, w) = tripleTubeFun k i (t, w) := by
  refine forall_fin_three
    (P := fun i => tripleTubeFun k i (t + 2 * π, w) = tripleTubeFun k i (t, w)) ?_ ?_ ?_ i
  · rw [tripleTubeFun_zero]
    exact hopfTubeFun_add_two_pi k 0 t w
  · rw [tripleTubeFun_one]
    exact hopfTubeFun_add_two_pi k 1 t w
  · rw [tripleTubeFun_two]
    exact coTubeFun_add_two_pi t _

/-- The differentials of the three solid tori are injective. -/
theorem fderiv_tripleTubeFun_injective (k : ℤ) (i : Fin 3) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (tripleTubeFun k i) p) := by
  refine forall_fin_three
    (P := fun i => Function.Injective (fderiv ℝ (tripleTubeFun k i) p)) ?_ ?_ ?_ i
  · rw [tripleTubeFun_zero]
    exact fderiv_hopfTubeFun_injective k 0 p
  · rw [tripleTubeFun_one]
    exact fderiv_hopfTubeFun_injective k 1 p
  · rw [tripleTubeFun_two]
    exact fderiv_comp_univBall_injective contDiff_coTubeFun (by norm_num) p
      (fderiv_coTubeFun_injective _)

/-- The first solid torus, in the region `|w| < √2 |z|`, is disjoint from the third one, which
lies in the region `|z| < (7/10) |w|`. -/
theorem tripleTubeFun_zero_ne_two (k l : ℤ) (p q : ℝ × ℂ) :
    tripleTubeFun k 0 p ≠ tripleTubeFun l 2 q := by
  intro h
  rw [tripleTubeFun_zero, tripleTubeFun_two, hopfTubeFun_zero] at h
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2 with hv
  set v' := OpenPartialHomeomorph.univBall tripleCentre (1 / 20) q.2 with hv'
  have hvn : ‖v‖ < √2 := norm_univBall_lt sqrt_two_pos' p.2
  have hvn' : ‖v'‖ < 7 / 10 := (norm_univBall_tripleCentre q.2).2
  have hz : (rho (p.1, v))⁻¹ = (rho (q.1, v'))⁻¹ * ‖v'‖ := by
    rw [← norm_zCoord_tubeFun k (p.1, v), ← norm_zCoord_coTubeFun (q.1, v'), h]
  have hw : (rho (p.1, v))⁻¹ * ‖v‖ = (rho (q.1, v'))⁻¹ := by
    rw [← norm_wCoord_tubeFun k (p.1, v), ← norm_wCoord_coTubeFun (q.1, v'), h]
  have hpos : 0 < (rho (q.1, v'))⁻¹ := inv_pos.2 (rho_pos _)
  have h2 : √2 < 10 / 7 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hprod : ‖v'‖ * ‖v‖ < 1 := by
    nlinarith [norm_nonneg v, norm_nonneg v']
  have h3 : (rho (q.1, v'))⁻¹ * (‖v'‖ * ‖v‖) = (rho (q.1, v'))⁻¹ := by
    rw [← mul_assoc, ← hz, hw]
  nlinarith

/-- The second solid torus, on the disc `|v| < 1/2`, is disjoint from the third one, on a disc
whose points have modulus above `1/2`. -/
theorem tripleTubeFun_one_ne_two (k l : ℤ) (p q : ℝ × ℂ) :
    tripleTubeFun k 1 p ≠ tripleTubeFun l 2 q := by
  intro h
  rw [tripleTubeFun_one, tripleTubeFun_two, hopfTubeFun_one] at h
  have h1 := (coTubeFun_injective h).1
  have h2 : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2‖ < 1 / 2 :=
    norm_univBall_lt (by norm_num) p.2
  have h3 := (norm_univBall_tripleCentre q.2).1
  simp only at h1
  rw [h1] at h2
  linarith

/-- Two points of the solid tori with the same image lie in the same solid torus, have the same
disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem tripleTubeFun_injective (k : ℤ) (i j : Fin 3) (s t : ℝ) (w w' : ℂ)
    (h : tripleTubeFun k i (s, w) = tripleTubeFun k j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  revert h
  refine forall_fin_three (P := fun i => tripleTubeFun k i (s, w) = tripleTubeFun k j (t, w') →
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π)) ?_ ?_ ?_ i
  · refine forall_fin_three (P := fun j => tripleTubeFun k 0 (s, w) = tripleTubeFun k j (t, w') →
      (0 : Fin 3) = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π)) ?_ ?_ ?_ j
    · intro h
      rw [tripleTubeFun_zero] at h
      exact ⟨rfl, (hopfTubeFun_injective k 0 0 s t w w' h).2⟩
    · intro h
      rw [tripleTubeFun_zero, tripleTubeFun_one] at h
      exact absurd h (hopfTubeFun_zero_ne_one k k _ _)
    · intro h
      exact absurd h (tripleTubeFun_zero_ne_two k k _ _)
  · refine forall_fin_three (P := fun j => tripleTubeFun k 1 (s, w) = tripleTubeFun k j (t, w') →
      (1 : Fin 3) = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π)) ?_ ?_ ?_ j
    · intro h
      rw [tripleTubeFun_zero, tripleTubeFun_one] at h
      exact absurd h.symm (hopfTubeFun_zero_ne_one k k _ _)
    · intro h
      rw [tripleTubeFun_one] at h
      exact ⟨rfl, (hopfTubeFun_injective k 1 1 s t w w' h).2⟩
    · intro h
      exact absurd h (tripleTubeFun_one_ne_two k k _ _)
  · refine forall_fin_three (P := fun j => tripleTubeFun k 2 (s, w) = tripleTubeFun k j (t, w') →
      (2 : Fin 3) = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π)) ?_ ?_ ?_ j
    · intro h
      exact absurd h.symm (tripleTubeFun_zero_ne_two k k _ _)
    · intro h
      exact absurd h.symm (tripleTubeFun_one_ne_two k k _ _)
    · intro h
      rw [tripleTubeFun_two] at h
      obtain ⟨h1, h2⟩ := coTubeFun_injective h
      exact ⟨rfl, ThinTube.injective_univBall h1, h2⟩

/-- The cores of the solid tori do not depend on the number of twists. -/
theorem tripleTubeFun_core (k : ℤ) (i : Fin 3) (t : ℝ) :
    tripleTubeFun k i (t, 0) = tripleTubeFun 0 i (t, 0) := by
  refine forall_fin_three
    (P := fun i => tripleTubeFun k i (t, 0) = tripleTubeFun 0 i (t, 0)) ?_ ?_ ?_ i
  · rw [tripleTubeFun_zero, tripleTubeFun_zero]
    exact hopfTubeFun_core k 0 t
  · rw [tripleTubeFun_one, tripleTubeFun_one]
    exact hopfTubeFun_core k 1 t
  · rw [tripleTubeFun_two, tripleTubeFun_two]

/-- The three solid tori, as maps into the 3-sphere. -/
def tripleTubeMap (k : ℤ) (i : Fin 3) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (tripleTubeFun k i) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (tripleTubeFun_mem_sphere k i)

/-- The solid tori are smooth maps into the 3-sphere. -/
theorem contMDiff_tripleTubeMap (k : ℤ) (i : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tripleTubeMap k i) :=
  contMDiff_codRestrict (contDiff_tripleTubeFun k i) (tripleTubeFun_mem_sphere k i)

/-- The differentials of the solid tori, as maps into the 3-sphere, are injective. -/
theorem mfderiv_tripleTubeMap_injective (k : ℤ) (i : Fin 3) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tripleTubeMap k i) p) :=
  mfderiv_codRestrict_injective (contDiff_tripleTubeFun k i) (tripleTubeFun_mem_sphere k i) p
    (fderiv_tripleTubeFun_injective k i p)

/-- Two points of the solid tori with the same image in the sphere lie in the same solid torus,
have the same disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem tripleTubeMap_injective (k : ℤ) (i j : Fin 3) (s t : ℝ) (w w' : ℂ)
    (h : tripleTubeMap k i (s, w) = tripleTubeMap k j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π) :=
  tripleTubeFun_injective k i j s t w w' (congrArg Subtype.val h)

/-- The complex Hopf link with a third circle: the components `0` and `1` are the great circles
`t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the complex Hopf link, and the component `2` is the
circle `t ↦ (4i/7, e^{it}) / √(1 + 16/49)`. -/
def tripleHopf : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 where
  toFun i t := tripleTubeMap 0 i (t, 0)
  contMDiff' i :=
    Knot.Tube.contMDiff_comp_curve (contMDiff_tripleTubeMap 0 i) contDiff_id contDiff_const
  periodic' i t := Subtype.ext (tripleTubeFun_add_two_pi 0 i t 0)
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (contMDiff_tripleTubeMap 0 i) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_tripleTubeMap_injective 0 i _)
  injective' i j s t h :=
    ⟨(tripleTubeMap_injective 0 i j s t 0 0 h).1, (tripleTubeMap_injective 0 i j s t 0 0 h).2.2⟩

/-- The tube of the complex Hopf link with a third circle: the two solid tori of
`Kirby.hopfTube k`, the first of them twisted `k` times, and the solid torus
`(t, w) ↦ (w, e^{it}) / √(1 + |w|²)` on the disc of radius `1/20` about `4i/7`. -/
def tripleTube (k : ℤ) : Knot.Tube tripleHopf where
  toFun := tripleTubeMap k
  contMDiff' := contMDiff_tripleTubeMap k
  periodic' i t w := Subtype.ext (tripleTubeFun_add_two_pi k i t w)
  mfderiv_injective' := mfderiv_tripleTubeMap_injective k
  injective' := tripleTubeMap_injective k
  core' i t := Subtype.ext (tripleTubeFun_core k i t)

/-- The first component is the first circle of the complex Hopf link. -/
theorem tripleHopf_zero : tripleHopf 0 = complexHopf 0 :=
  funext fun t => Subtype.ext (congrFun (tripleTubeFun_zero 0) (t, 0))

/-- The second component is the second circle of the complex Hopf link. -/
theorem tripleHopf_one : tripleHopf 1 = complexHopf 1 :=
  funext fun t => Subtype.ext (congrFun (tripleTubeFun_one 0) (t, 0))

/-- The point of `ℝ⁴` at the parameter `t` of the third component. -/
theorem coe_tripleHopf_two (t : ℝ) :
    ((tripleHopf 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (t, tripleCentre) := by
  change tripleTubeFun 0 2 (t, 0) = _
  rw [tripleTubeFun_two]
  simp only [OpenPartialHomeomorph.univBall_apply_zero]

/-- The point of `ℝ⁴` at the parameter `t` of the third component, in coordinates: the third
circle is `t ↦ (4i, 7e^{it}) / √65`. -/
theorem coe_tripleHopf_two_eq (t : ℝ) :
    ((tripleHopf 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      (√65)⁻¹ • !₂[0, 4, 7 * Real.cos t, 7 * Real.sin t] := by
  have hrho : rho (t, tripleCentre) = √65 / 7 := by
    unfold rho
    rw [norm_tripleCentre]
    have h : (1 : ℝ) + (4 / 7) ^ 2 = 65 / 7 ^ 2 := by norm_num
    rw [h, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have htw : twist 0 (t, tripleCentre) = tripleCentre := by
    unfold twist
    simp
  have hre : tripleCentre.re = 0 := by simp [tripleCentre]
  have h65 : (√65 : ℝ) ≠ 0 := by positivity
  rw [coe_tripleHopf_two, coTubeFun, Manifold.swapPairs_apply, tubeFun_apply_zero,
    tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three, hrho, htw, hre, im_tripleCentre]
  ext i
  fin_cases i
  · simp
  · simp
    field_simp
  · simp
    field_simp
  · simp
    field_simp

/-- The first solid torus of the tube is the first solid torus of `Kirby.hopfTube k`. -/
theorem tripleTube_zero (k : ℤ) : tripleTube k 0 = hopfTube k 0 :=
  funext fun p => Subtype.ext (congrFun (tripleTubeFun_zero k) p)

/-- A link with three components in the 3-sphere whose components are the circles
`t ↦ (e^{it}, 0)`, `t ↦ (0, e^{it})` and `t ↦ (4i, 7e^{it}) / √65` is `Kirby.tripleHopf`. -/
theorem eq_tripleHopf {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h₀ : ∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t, (K 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t, (K 2 t : EuclideanSpace ℝ (Fin 4)) =
      (√65)⁻¹ • !₂[0, 4, 7 * Real.cos t, 7 * Real.sin t]) :
    K = tripleHopf := by
  refine Knot.Link.ext fun i => ?_
  refine forall_fin_three (P := fun i => ∀ t, K i t = tripleHopf i t)
    (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) i
  · rw [h₀, tripleHopf_zero, coe_complexHopf_zero]
  · rw [h₁, tripleHopf_one, coe_complexHopf_one]
  · rw [h₂, coe_tripleHopf_two_eq]

/-- The first two components form the complex Hopf link. -/
theorem sublink_tripleHopf : tripleHopf.sublink Fin.castSuccEmb = complexHopf := by
  refine Knot.Link.ext fun i t => ?_
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact congrFun tripleHopf_zero t
  · exact congrFun tripleHopf_one t

/-- The first two components have linking number `1`, as in the complex Hopf link. -/
theorem sphereLinkingNumber_tripleHopf : tripleHopf.sphereLinkingNumber 1 0 = 1 := by
  have h := Knot.Link.sphereLinkingNumber_sublink tripleHopf Fin.castSuccEmb 1 0
  rw [sublink_tripleHopf, sphereLinkingNumber_complexHopf'] at h
  exact h.symm

/-! ### The slide of the second circle over the first one -/

/-- The tube `tripleTube k`, as a tube of the link with the orientations of its components
kept. -/
def tripleTube' (k : ℤ) : Knot.Tube (tripleHopf.reorient fun _ => false) :=
  (tripleTube k).reorientFalse

/-- The first component and its parallel with respect to the tube `tripleTube' k` are those of
the complex Hopf link with respect to `hopfTube' k`. -/
theorem corePair_tripleTube' (k : ℤ) : (tripleTube' k).corePair 0 = (hopfTube' k).corePair 0 :=
  Knot.Link.ext fun j t => congrFun (tripleTube_zero k) (t, ((j : ℕ) : ℂ))

/-- The first component and its parallel with respect to the tube `tripleTube' k` have linking
number `k`: the tube is adapted to the framing `k` of the first component. -/
theorem sphereLinkingNumber_corePair_tripleTube' (k : ℤ) :
    ((tripleTube' k).corePair 0).sphereLinkingNumber 0 1 = k := by
  rw [corePair_tripleTube', sphereLinkingNumber_corePair_hopfTube']

/-- The second component, as a knot, is the second circle of the complex Hopf link. -/
theorem component_one_tripleHopf :
    (tripleHopf.reorient fun _ => false).component 1 =
      (complexHopf.reorient fun _ => false).component 1 :=
  Knot.Link.ext fun _ t => congrFun tripleHopf_one t

/-- The parallel of the first component is its parallel in the complex Hopf link. -/
theorem parallel_tripleTube' (k : ℤ) : (tripleTube' k).parallel 0 = (hopfTube' k).parallel 0 :=
  Knot.Link.ext fun _ t => congrFun (tripleTube_zero k) (t, 1)

/-- The chart `hopfBand k` is a band between the second component and the parallel of the first
component with respect to the tube `tripleTube' k`. -/
theorem isBand_hopfBand_tripleHopf (k : ℤ) :
    IsBand (hopfBand k) ((tripleHopf.reorient fun _ => false).component 1)
      ((tripleTube' k).parallel 0) := by
  rw [component_one_tripleHopf, parallel_tripleTube']
  exact isBand_hopfBand' k

/-- The side `x = 0` of the band runs along the second component. -/
theorem hopfBand_zero_tripleHopf (k : ℤ) (y : ℝ) :
    hopfBand k (0, y) = (tripleHopf.reorient fun _ => false) 1 (π * y) :=
  (hopfBand_zero' k y).trans (congrFun tripleHopf_one (π * y)).symm

/-- The side `x = 1` of the band runs backwards along the parallel of the first component. -/
theorem hopfBand_one_tripleHopf (k : ℤ) (y : ℝ) :
    hopfBand k (1, y) = tripleTube' k 0 (0 - π * y, 1) :=
  (hopfBand_one' k y).trans (congrFun (tripleTube_zero k) (0 - π * y, 1)).symm

/-- The band misses the third circle: the first complex coordinate of its points has imaginary
part at most `0`, and on the third circle it is a positive multiple of `4i/7`. -/
theorem hopfBand_notMem_range_two (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBand k p ∉ Set.range (tripleHopf 2) := by
  rintro ⟨t, ht⟩
  rw [mem_unitSquare] at hp
  have h1 : coTubeFun (t, tripleCentre) = coTubeFun (hopfBandParam k p) :=
    (coe_tripleHopf_two t).symm.trans (congrArg Subtype.val ht)
  have h2 : tripleCentre = (hopfBandParam k p).2 := (coTubeFun_injective h1).1
  have h3 := congrArg Complex.im h2
  rw [im_tripleCentre] at h3
  unfold hopfBandParam at h3
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im] at h3
  have h4 : 0 ≤ Real.sin (π * p.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hp.2.1])
      (by nlinarith [Real.pi_pos, hp.2.2])
  rw [Real.sin_neg] at h3
  nlinarith [hp.1.1]

/-- The band misses every component other than the second one. -/
theorem hopfBand_notMem_range_tripleHopf (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1)
    (l : Fin 3) (hl : l ≠ 1) : hopfBand k p ∉ Set.range (tripleHopf l) := by
  revert hl
  refine forall_fin_three (P := fun l => l ≠ 1 → hopfBand k p ∉ Set.range (tripleHopf l))
    ?_ ?_ ?_ l
  · intro _
    rw [tripleHopf_zero]
    exact hopfBand_notMem_range k p
  · intro h
    exact absurd rfl h
  · intro _
    exact hopfBand_notMem_range_two k hp

/-- The complex Hopf link with a third circle after its second component has been slid over the
first one along the band `hopfBand k`. -/
def tripleSlide (k : ℤ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  slideLink tripleHopf (fun _ => false) (tripleTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand_tripleHopf k) (hopfBand_zero_tripleHopf k) (hopfBand_one_tripleHopf k)
    fun _ hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl

/-- The components other than the second one are not changed by the slide. -/
theorem tripleSlide_of_ne (k : ℤ) {l : Fin 3} (hl : l ≠ 1) : tripleSlide k l = tripleHopf l :=
  slideLink_of_ne tripleHopf (fun _ => false) (tripleTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand_tripleHopf k) (hopfBand_zero_tripleHopf k) (hopfBand_one_tripleHopf k)
    (fun _ hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl) hl

/-- The second component after the slide is a band sum of the second component and the parallel
of the first one, along the band `hopfBand k`. -/
theorem isBandSum_tripleSlide (k : ℤ) :
    IsBandSum (hopfBand k) ((tripleHopf.reorient fun _ => false).component 1)
      ((tripleTube' k).parallel 0) ((tripleSlide k).component 1) :=
  isBandSum_slideLink tripleHopf (fun _ => false) (tripleTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand_tripleHopf k) (hopfBand_zero_tripleHopf k) (hopfBand_one_tripleHopf k)
    fun _ hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl

/-- At every common point of the second component after the slide and the second component
before it their velocities are positively proportional. -/
theorem tripleSlide_codirected_left (k : ℤ) (s t : ℝ)
    (hst : (tripleSlide k).component 1 0 s = (tripleHopf.reorient fun _ => false).component 1 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((tripleSlide k).component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((tripleHopf.reorient fun _ => false).component 1 0) t (1 : ℝ) :=
  slideLink_codirected_left tripleHopf (fun _ => false) (tripleTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand_tripleHopf k) (hopfBand_zero_tripleHopf k) (hopfBand_one_tripleHopf k)
    (fun _ hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl) s t hst

/-- At every common point of the second component after the slide and the parallel of the first
component their velocities are positively proportional. -/
theorem tripleSlide_codirected_right (k : ℤ) (s t : ℝ)
    (hst : (tripleSlide k).component 1 0 s = (tripleTube' k).parallel 0 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((tripleSlide k).component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((tripleTube' k).parallel 0 0) t (1 : ℝ) :=
  slideLink_codirected_right tripleHopf (fun _ => false) (tripleTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand_tripleHopf k) (hopfBand_zero_tripleHopf k) (hopfBand_one_tripleHopf k)
    (fun _ hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl) s t hst

/-- The linking number of the first two components, with the orientations kept. -/
theorem sphereLinkingNumber_reorient_false_tripleHopf :
    (tripleHopf.reorient fun _ => false).sphereLinkingNumber 1 0 = 1 := by
  rw [Knot.Link.sphereLinkingNumber_reorient_of_eq tripleHopf (ε := fun _ => false) (i := 1)
    (j := 0) rfl, sphereLinkingNumber_tripleHopf]

/-- The second component after the slide is the second component of the Hopf slide: the third
circle plays no part in it. -/
theorem tripleSlide_one (k : ℤ) : tripleSlide k 1 = hopfSlide k 1 := by
  unfold tripleSlide hopfSlide slideLink
  rw [Knot.Link.replaceComponent_self, Knot.Link.replaceComponent_self]
  rfl

/-! ### The Hopf slide with the first circle replaced by the third one -/

/-- The link with two components formed by the third circle and the circle that has been slid:
the Hopf slide `Kirby.hopfSlide k` with its first component, the circle `t ↦ (e^{it}, 0)`,
replaced by the circle `t ↦ (4i/7, e^{it}) / √(1 + 16/49)`. -/
def strayHopfSlide (k : ℤ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  (tripleSlide k).sublink ⟨![2, 1], by decide⟩

/-- The first component is the third circle. -/
theorem strayHopfSlide_zero (k : ℤ) : strayHopfSlide k 0 = tripleHopf 2 :=
  tripleSlide_of_ne k (l := 2) (by decide)

/-- The second component is the second component of the Hopf slide. -/
theorem strayHopfSlide_one (k : ℤ) : strayHopfSlide k 1 = hopfSlide k 1 :=
  tripleSlide_one k

/-- The third circle is not a circle of the complex Hopf link. -/
theorem tripleHopf_two_ne_complexHopf (l : Fin 2) : tripleHopf 2 ≠ complexHopf l := by
  intro h
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro h
    rw [← tripleHopf_zero] at h
    exact absurd (tripleHopf.injective (congrFun h 0)).1 (by decide)
  · intro h
    rw [← tripleHopf_one] at h
    exact absurd (tripleHopf.injective (congrFun h 0)).1 (by decide)

/-- The band of the Hopf slide does not enter the open solid torus around the first circle of
the complex Hopf link with a third circle. -/
theorem hopfBand_notMem_openTube_triple (k : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBand k p ∉ tripleTube' k 0 '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  have e : tripleTube' k 0 = hopfTube' k 0 := tripleTube_zero k
  rw [e]
  exact hopfBand_notMem_openTube k hp

end Kirby
