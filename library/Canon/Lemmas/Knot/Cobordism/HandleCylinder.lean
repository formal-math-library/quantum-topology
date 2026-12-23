/-
The cylinder over the round unknot with one handle, as a regular level set.
-/
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.SaddleSurface

/-!
# The cylinder with a handle

The surface `x₂ = 0`, `x₀² = P x₁ t` of `ℝ³ × ℝ`, where
`P q t = (1 - q²) ψ ((1 - q²) κ t)`, `κ t = 1 / (1 + 12 (t - 1/2)²)` and `ψ u` is `1` for
`u ≤ 1/2`, is `8/9 - u` for `u ≥ 3/4` and changes sign only at `8/9`.  Near the times `0` and `1`
it is the cylinder over the round unknot, and in between the strip `q² ≤ 1` from which it is
doubled has one hole.

## Main results

* `Knot.HandleCylinder.exists_chart`: every point of the surface lies in a positive
  parametrization for `Knot.HandleCylinder.coframe`.
* `Knot.HandleCylinder.coframe_unknot`: near the two ends the coframe is that of a collar over
  the round unknot.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot.HandleCylinder

/-- The factor `κ` of the time. -/
def timeFactor (t : ℝ) : ℝ := (1 + 12 * (t - 1 / 2) ^ 2)⁻¹

theorem timeFactor_pos (t : ℝ) : 0 < timeFactor t := by
  unfold timeFactor
  positivity

theorem contDiff_timeFactor : ContDiff ℝ ∞ timeFactor := by
  unfold timeFactor
  exact ContDiff.inv (by fun_prop) fun t => by positivity

theorem hasDerivAt_timeFactor (t : ℝ) :
    HasDerivAt timeFactor (-24 * (t - 1 / 2) * timeFactor t ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => 1 + 12 * (t - 1 / 2) ^ 2) (24 * (t - 1 / 2)) t := by
    refine (((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).const_mul 12).const_add 1).congr_deriv
      ?_
    simp
    ring
  refine (h.inv (by positivity)).congr_deriv ?_
  rw [timeFactor, inv_pow]
  ring

theorem timeFactor_lt_half {t : ℝ} (ht : t < 1 / 6 ∨ 5 / 6 < t) : timeFactor t < 1 / 2 := by
  have h : 1 / 9 < (t - 1 / 2) ^ 2 := by rcases ht with ht | ht <;> nlinarith
  rw [timeFactor, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The factor `ψ`: `1` up to `1/2`, linear from `3/4` on, with the only zero `8/9`. -/
def holeFactor (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * u - 2) * (u + 1 / 9)

theorem contDiff_holeFactor : ContDiff ℝ ∞ holeFactor := by
  unfold holeFactor
  have h : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (4 * u - 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  fun_prop

theorem holeFactor_of_le {u : ℝ} (hu : u ≤ 1 / 2) : holeFactor u = 1 := by
  rw [holeFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

theorem holeFactor_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : holeFactor u = 8 / 9 - u := by
  rw [holeFactor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem holeFactor_pos {u : ℝ} (hu : u < 8 / 9) : 0 < holeFactor u := by
  rcases le_or_gt u (1 / 2) with h | h
  · rw [holeFactor_of_le h]
    exact one_pos
  · have h1 := Real.smoothTransition.le_one (4 * u - 2)
    have h0 := Real.smoothTransition.nonneg (4 * u - 2)
    unfold holeFactor
    nlinarith

theorem holeFactor_nonneg_iff {u : ℝ} : 0 ≤ holeFactor u ↔ u ≤ 8 / 9 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hu
    rw [holeFactor_of_ge (by linarith)] at h
    linarith
  · rcases h.lt_or_eq with h | h
    · exact (holeFactor_pos h).le
    · rw [holeFactor_of_ge (by linarith), h, sub_self]

theorem holeFactor_eq_zero_iff {u : ℝ} : holeFactor u = 0 ↔ u = 8 / 9 := by
  refine ⟨fun h => le_antisymm (holeFactor_nonneg_iff.1 h.ge) ?_, fun h => ?_⟩
  · by_contra hu
    exact (holeFactor_pos (not_le.1 hu)).ne' h
  · rw [holeFactor_of_ge (by linarith), h, sub_self]

theorem hasDerivAt_holeFactor {u : ℝ} (hu : 3 / 4 < u) : HasDerivAt holeFactor (-1) u := by
  refine ((hasDerivAt_id u).const_sub (8 / 9 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hu] with x hx
  exact holeFactor_of_ge hx.le

/-- The profile `P`. -/
def profile (q t : ℝ) : ℝ := (1 - q ^ 2) * holeFactor ((1 - q ^ 2) * timeFactor t)

theorem profile_eq {q t : ℝ} (ht : t < 1 / 6 ∨ 5 / 6 < t) : profile q t = 1 - q ^ 2 := by
  rw [profile, holeFactor_of_le ?_, mul_one]
  have h1 := timeFactor_lt_half ht
  have h2 := timeFactor_pos t
  nlinarith [sq_nonneg q]

theorem sq_le_one_of_profile_nonneg {q t : ℝ} (h : 0 ≤ profile q t) : q ^ 2 ≤ 1 := by
  by_contra hq
  have hu : (1 - q ^ 2) * timeFactor t ≤ 1 / 2 := by nlinarith [timeFactor_pos t]
  rw [profile, holeFactor_of_le hu, mul_one] at h
  linarith

theorem profile_le {q t : ℝ} (h : 0 ≤ profile q t) : profile q t ≤ 1 := by
  have hq := sq_le_one_of_profile_nonneg h
  have h0 := timeFactor_pos t
  have hu : 0 ≤ (1 - q ^ 2) * timeFactor t := mul_nonneg (by linarith) h0.le
  have hψ : holeFactor ((1 - q ^ 2) * timeFactor t) ≤ 1 := by
    have := Real.smoothTransition.nonneg (4 * ((1 - q ^ 2) * timeFactor t) - 2)
    unfold holeFactor
    nlinarith
  unfold profile
  nlinarith [sq_nonneg q]

/-- The function `(p, q, t) ↦ p² - P q t`, whose zero set in the plane `x₂ = 0` is the
surface. -/
def levelFun (Q : ℝ × ℝ × ℝ) : ℝ := Q.1 ^ 2 - profile Q.2.1 Q.2.2

theorem contDiff_levelFun : ContDiff ℝ ∞ levelFun := by
  unfold levelFun profile
  have h1 : ContDiff ℝ ∞ fun Q : ℝ × ℝ × ℝ => timeFactor Q.2.2 :=
    contDiff_timeFactor.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun Q : ℝ × ℝ × ℝ =>
      holeFactor ((1 - Q.2.1 ^ 2) * timeFactor Q.2.2) :=
    contDiff_holeFactor.comp ((contDiff_const.sub (by fun_prop)).mul h1)
  fun_prop

/-- The gradient of the level function. -/
def grad (Q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ levelFun Q (1, 0, 0), fderiv ℝ levelFun Q (0, 1, 0), fderiv ℝ levelFun Q (0, 0, 1))

theorem fderiv_levelFun (Q v : ℝ × ℝ × ℝ) :
    fderiv ℝ levelFun Q v =
      v.1 * (grad Q).1 + v.2.1 * (grad Q).2.1 + v.2.2 * (grad Q).2.2 := by
  have hv : v = v.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + v.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
      v.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  rfl

theorem hasDerivAt_line {Q w : ℝ × ℝ × ℝ} {c : ℝ → ℝ × ℝ × ℝ} {x : ℝ} (hc : HasDerivAt c w x)
    (hQ : c x = Q) : HasDerivAt (fun y => levelFun (c y)) (fderiv ℝ levelFun Q w) x := by
  subst hQ
  exact ((contDiff_levelFun.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
    x hc

theorem grad_fst (Q : ℝ × ℝ × ℝ) : (grad Q).1 = 2 * Q.1 := by
  obtain ⟨p, q, t⟩ := Q
  have h1 := hasDerivAt_line (Q := (p, q, t)) (c := fun y : ℝ => (y, q, t))
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p (q, t))) rfl
  have h2 : HasDerivAt (fun y : ℝ => levelFun (y, q, t)) (2 * p) p :=
    (((hasDerivAt_id p).pow 2).sub_const (profile q t)).congr_deriv (by simp)
  exact h1.unique h2

theorem grad_snd_of_profile {p q t d : ℝ} (hd : HasDerivAt (fun y => profile y t) d q) :
    (grad (p, q, t)).2.1 = -d := by
  have h1 := hasDerivAt_line (Q := (p, q, t)) (c := fun y : ℝ => (p, y, t))
    ((hasDerivAt_const q p).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q t))) rfl
  exact h1.unique (hd.const_sub (p ^ 2))

theorem grad_trd_of_profile {p q t d : ℝ} (hd : HasDerivAt (fun y => profile q y) d t) :
    (grad (p, q, t)).2.2 = -d := by
  have h1 := hasDerivAt_line (Q := (p, q, t)) (c := fun y : ℝ => (p, q, y))
    ((hasDerivAt_const t p).prodMk ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))) rfl
  exact h1.unique (hd.const_sub (p ^ 2))

theorem grad_snd_of_end {p q t : ℝ} (ht : t < 1 / 6 ∨ 5 / 6 < t) :
    (grad (p, q, t)).2.1 = 2 * q := by
  have h : HasDerivAt (fun y => profile y t) (-(2 * q)) q := by
    simp only [profile_eq ht]
    exact (((hasDerivAt_id q).pow 2).const_sub 1).congr_deriv (by simp)
  rw [grad_snd_of_profile h, neg_neg]

/-- The zero level of the function is regular. -/
theorem grad_ne_zero {Q : ℝ × ℝ × ℝ} (hQ : levelFun Q = 0) : grad Q ≠ 0 := by
  intro h0
  obtain ⟨p, q, t⟩ := Q
  have hp : p = 0 := by
    have h := grad_fst (p, q, t)
    rw [h0] at h
    simpa using h.symm
  subst hp
  have hP : profile q t = 0 := by simpa [levelFun] using hQ
  have hs : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * q)) q :=
    (((hasDerivAt_id q).pow 2).const_sub 1).congr_deriv (by simp)
  rcases mul_eq_zero.1 hP with hq | hu
  · -- on the two edges of the strip
    have hg : DifferentiableAt ℝ (fun y : ℝ => holeFactor ((1 - y ^ 2) * timeFactor t)) q :=
      ((contDiff_holeFactor.differentiable (by simp)).differentiableAt).comp q
        ((hs.mul_const _).differentiableAt)
    have hd := hs.mul hg.hasDerivAt
    have h := grad_snd_of_profile (p := 0) hd
    rw [h0, hq, zero_mul, holeFactor_of_le (by norm_num), mul_one, zero_mul, add_zero,
      neg_neg] at h
    have : q = 0 := by simpa using h.symm
    subst this
    norm_num at hq
  · -- on the rim of the hole
    have hu' := holeFactor_eq_zero_iff.1 hu
    have hq0 : (1 - q ^ 2) ≠ 0 := fun h => by
      rw [h, zero_mul] at hu'
      norm_num at hu'
    have hψ : HasDerivAt holeFactor (-1) ((1 - q ^ 2) * timeFactor t) :=
      hasDerivAt_holeFactor (by rw [hu']; norm_num)
    have hq' := hs.mul (hψ.comp q (hs.mul_const (timeFactor t)))
    have ht' := (hψ.comp t ((hasDerivAt_timeFactor t).const_mul (1 - q ^ 2))).const_mul (1 - q ^ 2)
    have h1 := grad_snd_of_profile (p := 0) hq'
    have h2 := grad_trd_of_profile (p := 0) (q := q) ht'
    rw [h0, Function.comp_apply, hu] at h1
    rw [h0] at h2
    have hκ := timeFactor_pos t
    have eq : q = 0 := by
      simpa [hq0, hκ.ne'] using h1.symm
    have et : t - 1 / 2 = 0 := by
      simpa [hq0, hκ.ne', sub_eq_zero] using h2.symm
    subst eq
    rw [sub_eq_zero] at et
    subst et
    norm_num [timeFactor] at hu'

/-- The surface: the points `(x, t)` with `x₂ = 0` and `x₀² = P x₁ t`. -/
def carrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | x.1 2 = 0 ∧ x.1 0 ^ 2 = profile (x.1 1) x.2}

theorem mem_carrier_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    x ∈ carrier ↔
      saddlePlaneIncl (saddlePlaneCoord x) = x ∧ levelFun (saddlePlaneCoord x) = 0 := by
  rw [saddlePlaneIncl_saddlePlaneCoord_iff, levelFun, saddlePlaneCoord_apply]
  exact and_congr_right fun _ => sub_eq_zero.symm

/-- The orientation of the surface by the gradient: the pair of a collar for the horizontal
tangent vector, and where that vector vanishes the pair (vertical component times `dx₀`,
`dx₁`). -/
def coframe (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if (grad (saddlePlaneCoord x)).1 = 0 ∧ (grad (saddlePlaneCoord x)).2.1 = 0 then
    ((grad (saddlePlaneCoord x)).2.2 • (EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
      (EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  else collarCoframe !₂[-(grad (saddlePlaneCoord x)).2.1 / 2, (grad (saddlePlaneCoord x)).1 / 2, 0]

/-- The coframe is positive on two tangent vectors whose cross product is a positive multiple of
the gradient. -/
theorem wedge_coframe_pos {Q u v : ℝ × ℝ × ℝ} {l : ℝ} (hl : 0 < l) (hN : grad Q ≠ 0)
    (h1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = l * (grad Q).1)
    (h2 : u.2.2 * v.1 - u.1 * v.2.2 = l * (grad Q).2.1)
    (h3 : u.1 * v.2.1 - u.2.1 * v.1 = l * (grad Q).2.2) :
    0 < wedge (coframe (saddlePlaneIncl Q)) (saddlePlaneIncl u) (saddlePlaneIncl v) := by
  rw [coframe, saddlePlaneCoord_saddlePlaneIncl]
  split_ifs with h
  · have hN3 : (grad Q).2.2 ≠ 0 := fun h3' => hN (Prod.ext h.1 (Prod.ext h.2 h3'))
    have e : wedge ((grad Q).2.2 • (EuclideanSpace.proj (0 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
        (EuclideanSpace.proj (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
        (saddlePlaneIncl u) (saddlePlaneIncl v) = l * (grad Q).2.2 ^ 2 := by
      rw [wedge_apply]
      simp
      linear_combination (grad Q).2.2 * h3
    rw [e]
    positivity
  · have hin : ∀ w : ℝ × ℝ × ℝ,
        inner ℝ (!₂[-(grad Q).2.1 / 2, (grad Q).1 / 2, 0] : EuclideanSpace ℝ (Fin 3))
          (saddlePlaneIncl w).1 = (-(grad Q).2.1 * w.1 + (grad Q).1 * w.2.1) / 2 := by
      intro w
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
      ring
    have e : wedge (collarCoframe !₂[-(grad Q).2.1 / 2, (grad Q).1 / 2, 0])
        (saddlePlaneIncl u) (saddlePlaneIncl v) =
          l * ((grad Q).1 ^ 2 + (grad Q).2.1 ^ 2) / 2 := by
      rw [wedge_apply, collarCoframe_eq]
      simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, hin, saddlePlaneIncl_snd]
      linear_combination ((grad Q).1 / 2) * h1 + ((grad Q).2.1 / 2) * h2
    rw [e]
    rcases not_and_or.1 h with h | h <;> positivity

/-- A point of the surface at which the derivative of the level function in the first of the
cyclically ordered coordinates `σ (a, b, c)` does not vanish lies in a positive
parametrization. -/
theorem exists_chart_of_arrangement (σ τ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (hτσ : ∀ P, τ (σ P) = P) (hστ : ∀ P, σ (τ P) = P)
    (hcross : ∀ Q, levelFun Q = 0 → fderiv ℝ levelFun Q (σ (1, 0, 0)) ≠ 0 → ∀ b c : ℝ,
      fderiv ℝ levelFun Q (σ (b, 1, 0)) = 0 → fderiv ℝ levelFun Q (σ (c, 0, 1)) = 0 →
      (fderiv ℝ levelFun Q (σ (1, 0, 0)) > 0 →
        0 < wedge (coframe (saddlePlaneIncl Q)) (saddlePlaneIncl (σ (b, 1, 0)))
          (saddlePlaneIncl (σ (c, 0, 1)))) ∧
      (fderiv ℝ levelFun Q (σ (1, 0, 0)) < 0 →
        0 < wedge (coframe (saddlePlaneIncl Q)) (saddlePlaneIncl (σ (c, 0, 1)))
          (saddlePlaneIncl (σ (b, 1, 0)))))
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ carrier)
    (hd : fderiv ℝ levelFun (saddlePlaneCoord x) (σ (1, 0, 0)) ≠ 0) :
    ∃ V φ, IsPositiveChart carrier coframe V φ ∧ x ∈ φ '' V := by
  obtain ⟨hx1, hx2⟩ := (mem_carrier_iff x).1 hx
  set H : ℝ × ℝ × ℝ → ℝ := fun P => levelFun (σ P) with hHdef
  have hH : ContDiff ℝ ∞ H := contDiff_levelFun.comp σ.contDiff
  have hfd : ∀ P v, fderiv ℝ H P v = fderiv ℝ levelFun (σ P) (σ v) := by
    intro P v
    have h2 : HasFDerivAt H ((fderiv ℝ levelFun (σ P)).comp σ) P :=
      HasFDerivAt.comp (f := fun P => σ P) P
        (contDiff_levelFun.differentiable (by simp)).differentiableAt.hasFDerivAt σ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  set P₀ : ℝ × ℝ × ℝ := τ (saddlePlaneCoord x) with hP₀def
  have hσP₀ : σ P₀ = saddlePlaneCoord x := hστ _
  have h0 : H P₀ = 0 := by
    show levelFun (σ P₀) = 0
    rw [hσP₀]
    exact hx2
  set g : ℝ × ℝ × ℝ → ℝ := fun P => fderiv ℝ levelFun (σ P) (σ (1, 0, 0)) with hgdef
  have hgc : Continuous g :=
    ((contDiff_levelFun.continuous_fderiv (by simp)).comp σ.continuous).clm_apply continuous_const
  have hg0 : g P₀ ≠ 0 := by simpa [hgdef, hσP₀] using hd
  have hd' : fderiv ℝ H P₀ (1, 0, 0) ≠ 0 := by
    rw [hfd]
    exact hg0
  have hW₀ : IsOpen {P | 0 < g P * g P₀} := isOpen_lt continuous_const (hgc.mul continuous_const)
  obtain ⟨W, V, f, hWo, hWsub, hVo, hP₀V, hf₀, hf, hgr, hz⟩ :=
    exists_graph_of_fderiv_ne_zero hH h0 hd' hW₀
      (show P₀ ∈ {P | 0 < g P * g P₀} from mul_self_pos.2 hg0)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := graph_chart (saddlePlaneIncl.comp σ) (τ.comp saddlePlaneCoord)
    (fun P => by
      show τ (saddlePlaneCoord (saddlePlaneIncl (σ P))) = P
      rw [saddlePlaneCoord_saddlePlaneIncl, hτσ])
    (S := carrier) (H := H)
    (fun y => by
      rw [mem_carrier_iff]
      show _ ↔ saddlePlaneIncl (σ (τ (saddlePlaneCoord y))) = y ∧
        levelFun (σ (τ (saddlePlaneCoord y))) = 0
      rw [hστ])
    hWo hVo hf hgr hz
  have key : ∀ bc ∈ V, 0 < g (f bc, bc) * g P₀ ∧ _ := fun bc hbc => by
    have t1 := fderiv_graph_eq_zero hH hVo hf (fun bc hbc => (hgr bc hbc).2) hbc (1, 0)
    have t2 := fderiv_graph_eq_zero hH hVo hf (fun bc hbc => (hgr bc hbc).2) hbc (0, 1)
    rw [hfd] at t1 t2
    have hs : 0 < g (f bc, bc) * g P₀ := hWsub (hgr bc hbc).1
    exact ⟨hs, hcross _ (hgr bc hbc).2 (left_ne_zero_of_mul hs.ne') _ _ t1 t2⟩
  have himg : (saddlePlaneIncl.comp σ) (f P₀.2, P₀.2) = x := by
    rw [hf₀]
    show saddlePlaneIncl (σ P₀) = x
    rw [hσP₀]
    exact hx1
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · refine ⟨_, _, isPositiveChart_comp_swap hVo hc1 hc2 hc3 fun bc hbc => ?_, P₀.2.swap,
      by simpa using hP₀V, by simpa using himg⟩
    rw [hc4 bc hbc, hc4 bc hbc]
    exact (key bc hbc).2.2 (neg_of_mul_pos_left (by linarith [(key bc hbc).1]) hneg.le)
  · refine ⟨V, _, ⟨hVo, hc1, hc2, hc3, fun bc hbc => ?_⟩, P₀.2, hP₀V, himg⟩
    rw [hc4 bc hbc, hc4 bc hbc]
    exact (key bc hbc).2.1 (pos_of_mul_pos_left (key bc hbc).1 hpos.le)

/-- Every point of the surface lies in a positive parametrization. -/
theorem exists_chart {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ carrier) :
    ∃ V φ, IsPositiveChart carrier coframe V φ ∧ x ∈ φ '' V := by
  have hN := grad_ne_zero ((mem_carrier_iff x).1 hx).2
  have hone : ∀ Q : ℝ × ℝ × ℝ, fderiv ℝ levelFun Q (1, 0, 0) = (grad Q).1 := fun _ => rfl
  by_cases ha : (grad (saddlePlaneCoord x)).1 ≠ 0
  · refine exists_chart_of_arrangement (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)
      (fun _ => rfl) (fun _ => rfl) (fun Q hQ hd b c t1 t2 => ?_) hx ha
    simp only [ContinuousLinearMap.id_apply] at hd t1 t2 ⊢
    rw [fderiv_levelFun] at hd t1 t2
    simp only [one_mul, zero_mul, add_zero] at hd t1 t2
    constructor <;> intro hs <;> rw [hone] at hs
    · exact wedge_coframe_pos (inv_pos.2 hs) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
  by_cases hb : (grad (saddlePlaneCoord x)).2.1 ≠ 0
  · refine exists_chart_of_arrangement permCAB permBCA (fun _ => rfl) (fun _ => rfl)
      (fun Q hQ hd b c t1 t2 => ?_) hx hb
    have e : ∀ a b c : ℝ, permCAB (a, b, c) = (c, a, b) := fun _ _ _ => rfl
    simp only [e, fderiv_levelFun] at hd t1 t2 ⊢
    simp only [one_mul, zero_mul, add_zero, zero_add] at hd t1 t2 ⊢
    constructor <;> intro hs
    · exact wedge_coframe_pos (inv_pos.2 hs) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
  · have hc : (grad (saddlePlaneCoord x)).2.2 ≠ 0 := fun h =>
      hN (Prod.ext (not_not.1 ha) (Prod.ext (not_not.1 hb) h))
    refine exists_chart_of_arrangement permBCA permCAB (fun _ => rfl) (fun _ => rfl)
      (fun Q hQ hd b c t1 t2 => ?_) hx hc
    have e : ∀ a b c : ℝ, permBCA (a, b, c) = (b, c, a) := fun _ _ _ => rfl
    simp only [e, fderiv_levelFun] at hd t1 t2 ⊢
    simp only [one_mul, zero_mul, add_zero, zero_add] at hd t1 t2 ⊢
    constructor <;> intro hs
    · exact wedge_coframe_pos (inv_pos.2 hs) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) (grad_ne_zero hQ)
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)

/-- Near the two ends the coframe is that of a collar over the round unknot. -/
theorem coframe_unknot {t : ℝ} (ht : t < 1 / 6 ∨ 5 / 6 < t) (θ : ℝ) :
    coframe (unknotCurve θ, t) = collarCoframe (deriv unknotCurve θ) := by
  have h1 := grad_fst (saddlePlaneCoord (unknotCurve θ, t))
  have h2 : (grad (saddlePlaneCoord (unknotCurve θ, t))).2.1 = 2 * unknotCurve θ 1 := by
    rw [saddlePlaneCoord_apply]
    exact grad_snd_of_end ht
  rw [saddlePlaneCoord_apply] at h1
  rw [coframe, saddlePlaneCoord_apply]
  rw [saddlePlaneCoord_apply] at h2
  simp only [h1, h2]
  rw [if_neg, deriv_unknotCurve]
  · refine congrArg collarCoframe ?_
    ext i
    fin_cases i <;> simp [quarterTurn, neg_div]
  · intro h
    have := Real.sin_sq_add_cos_sq θ
    simp [unknotCurve] at h
    rw [h.1, h.2] at this
    norm_num at this

end Knot.HandleCylinder
