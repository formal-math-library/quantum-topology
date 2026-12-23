import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.IsotopyTrack
import Canon.Lemmas.Reidemeister.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalising a family of closed curves near a base point

Analytic lemmas on smooth one-parameter families of closed curves in `ℝ³`, given as `2π`-periodic
maps, used to bring the members of such a family into a common standard form near the base
parameter `t = 0`.

* `Knot.SumUnique.exists_jetNormal`: a smooth path `v` of nonzero vectors of `ℝ³` starting at
  the second basis vector is carried to the constant path `(0, 1, 0)` by a smooth family of
  linear isomorphisms of `ℝ³`, which is the identity wherever `v` already is `(0, 1, 0)`.
  Applied to the velocities at `t = 0` of a family of regular curves, this normalises the
  first-order behaviour of the family at the base point.
* `Knot.SumUnique.exists_standard_near_zero`: a smooth family of regular closed curves without
  self-intersections, all passing through `(1, 0, 0)` with velocity `(0, 1, 0)` at `t = 0`, can be
  modified near `t = 0` so that all members agree with the unit circle of the `xy`-plane on a
  common arc around `t = 0`, the members remaining regular and without self-intersections.
* `Knot.SumUnique.exists_pos_le_dist_base`: in a continuous family of closed curves without
  self-intersections, the points whose parameter `t` has `cos t ≤ η < 1` stay uniformly away
  from the base points, so that a small ball around the base point meets each curve only in the
  arc `cos t > η`.

## The linear isomorphisms

The isomorphisms are explicit.  A vector `m` is chosen that is parallel to no `v u`
(`NormalFrame.exists_forall_ne_smul`), so that `v u`, `m` and `v u × m` form a basis of `ℝ³` for
every `u`; the isomorphism sends this basis to `(0, 1, 0)`, `m`, `(0, 1, 0) × m`.  The coordinates
of a vector with respect to the basis `a`, `b`, `a × b` are given by the Gram formulas, and
`Knot.SumUnique.jetMap a a' b` is the resulting map, scaled by `|a × b|²` to remain polynomial.

## The interpolation with the circle

The modified family is `G u t = F u t + χ t • (U t - F u t)` for the unit circle `U` and the
periodic cut-off function `χ = Knot.SumUnique.cutoff δ`, which is `1` where `cos t ≥ 1 - δ² / 10`
and `0` where `cos t ≤ 1 - δ² / 5`.  Since `U - F u` vanishes to second order at `t = 0`,
uniformly in `u ∈ [0, 1]` (`Knot.SumUnique.exists_second_order_bound`), the perturbation
`χ • (U - F u)` has derivative of size `O(δ)` (`Knot.SumUnique.norm_deriv_cutoff_smul_le`).  The
curves `F u`, `u ∈ [0, 1]`, satisfy a uniform chord–arc estimate
(`Knot.SumUnique.exists_chordArc`), which survives a perturbation with small Lipschitz constant
and implies both regularity and the absence of self-intersections
(`Knot.SumUnique.deriv_ne_zero_of_chordArc`, `Knot.SumUnique.exists_int_of_chordArc`).
-/

open scoped ContDiff RealInnerProductSpace
open Filter Topology

namespace Knot.SumUnique

/-- The coordinates of `crossRight v a`, the cross product of `a` and `v`. -/
theorem crossRight_apply (v a : EuclideanSpace ℝ (Fin 3)) :
    NormalFrame.crossRight v a 0 = a 1 * v 2 - a 2 * v 1 ∧
    NormalFrame.crossRight v a 1 = a 2 * v 0 - a 0 * v 2 ∧
    NormalFrame.crossRight v a 2 = a 0 * v 1 - a 1 * v 0 := by
  have h := NormalFrame.equiv_crossRight v a
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply] at h0 h1 h2
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- The inner product of `ℝ³` in coordinates. -/
theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The linear map of `ℝ³` that sends `a` to `|a × b|² a'`, fixes `b` up to the same factor and
sends `a × b` to `|a × b|² (a' × b)`: in terms of the coordinates `α`, `β`, `γ` of a vector
`w = α a + β b + γ (a × b)` it is `w ↦ |a × b|² (α a' + β b + γ (a' × b))`, the coordinates being
given by the Gram formulas. -/
noncomputable def jetMap (a a' b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (⟪b, b⟫ • innerSL ℝ a - ⟪a, b⟫ • innerSL ℝ b).smulRight a' +
    (⟪a, a⟫ • innerSL ℝ b - ⟪a, b⟫ • innerSL ℝ a).smulRight b +
    (innerSL ℝ (NormalFrame.crossRight b a)).smulRight (NormalFrame.crossRight b a')

/-- The value of `jetMap a a' b` at a vector `w`. -/
theorem jetMap_apply (a a' b w : EuclideanSpace ℝ (Fin 3)) :
    jetMap a a' b w =
      (⟪b, b⟫ * ⟪a, w⟫ - ⟪a, b⟫ * ⟪b, w⟫) • a' + (⟪a, a⟫ * ⟪b, w⟫ - ⟪a, b⟫ * ⟪a, w⟫) • b +
        ⟪NormalFrame.crossRight b a, w⟫ • NormalFrame.crossRight b a' := by
  simp [jetMap]

/-- The Gram reconstruction formula: `jetMap a a b` is the multiplication by `|a × b|²`. -/
theorem jetMap_self (a b w : EuclideanSpace ℝ (Fin 3)) :
    jetMap a a b w = ⟪NormalFrame.crossRight b a, NormalFrame.crossRight b a⟫ • w := by
  rw [jetMap_apply]
  obtain ⟨h0, h1, h2⟩ := crossRight_apply b a
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, h0, h1,
      h2]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, h0, h1,
      h2]
    ring
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, h0,
      h1, h2]
    ring

/-- The map `jetMap a a' b` sends `a` to `|a × b|² a'`. -/
theorem jetMap_left (a a' b : EuclideanSpace ℝ (Fin 3)) :
    jetMap a a' b a = ⟪NormalFrame.crossRight b a, NormalFrame.crossRight b a⟫ • a' := by
  rw [jetMap_apply]
  obtain ⟨h0, h1, h2⟩ := crossRight_apply b a
  have e1 : ⟪a, a⟫ * ⟪b, a⟫ - ⟪a, b⟫ * ⟪a, a⟫ = 0 := by
    simp only [inner_eq_sum]
    ring
  have e2 : ⟪NormalFrame.crossRight b a, a⟫ = 0 := by
    simp only [inner_eq_sum, h0, h1, h2]
    ring
  have e3 : ⟪b, b⟫ * ⟪a, a⟫ - ⟪a, b⟫ * ⟪b, a⟫ =
      ⟪NormalFrame.crossRight b a, NormalFrame.crossRight b a⟫ := by
    simp only [inner_eq_sum, h0, h1, h2]
    ring
  rw [e1, e2, e3]
  simp

/-- If `a × b ≠ 0`, `a' ≠ 0` and `b` is not a multiple of `a'`, then `jetMap a a' b` is
injective. -/
theorem injective_jetMap {a a' b : EuclideanSpace ℝ (Fin 3)}
    (hab : NormalFrame.crossRight b a ≠ 0) (ha' : a' ≠ 0) (hb : ∀ r : ℝ, b ≠ r • a') :
    Function.Injective (jetMap a a' b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [jetMap_apply] at hw
  obtain ⟨e1, e2, e3⟩ := NormalFrame.eq_zero_of_combination_eq_zero ha' hb hw
  have h := jetMap_self a b w
  rw [jetMap_apply, e1, e2, e3] at h
  simp only [zero_smul, add_zero] at h
  rcases smul_eq_zero.1 h.symm with h0 | h0
  · exact absurd (inner_self_eq_zero.1 h0) hab
  · exact h0

/-- **Normalisation of a path of velocity vectors.**  For a smooth path `v` of nonzero vectors of
`ℝ³` starting at the second basis vector there is a smooth family `A u` of linear isomorphisms
of `ℝ³` with `A u (v u) = (0, 1, 0)` for all `u`, equal to the identity whenever `v u` already is
`(0, 1, 0)`. -/
theorem exists_jetNormal (v : ℝ → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hv0 : ∀ u, v u ≠ 0) (h0 : v 0 = !₂[0, 1, 0]) :
    ∃ A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => A p.1 p.2) ∧
      (∀ u, Function.Injective (A u)) ∧ (∀ u, A u (v u) = !₂[0, 1, 0]) ∧
      ∀ u, v u = !₂[0, 1, 0] → A u = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨m, hm⟩ := NormalFrame.exists_forall_ne_smul (hv.of_le (by norm_cast))
  have hy : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [← h0]
    exact hv0 0
  have hmy : ∀ r : ℝ, m ≠ r • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro r
    rw [← h0]
    exact hm r 0
  have hc : ∀ u, NormalFrame.crossRight m (v u) ≠ 0 := by
    intro u h
    have h3 := NormalFrame.eq_zero_of_combination_eq_zero (hv0 u) (fun r => hm r u)
      (α := 0) (x := 0) (y := 1) (by simp [h])
    exact one_ne_zero h3.2.2
  have hΔ : ∀ u, ⟪NormalFrame.crossRight m (v u), NormalFrame.crossRight m (v u)⟫ ≠ 0 :=
    fun u h => hc u (inner_self_eq_zero.1 h)
  refine ⟨fun u => (⟪NormalFrame.crossRight m (v u), NormalFrame.crossRight m (v u)⟫)⁻¹ •
    jetMap (v u) !₂[0, 1, 0] m, ?_, ?_, ?_, ?_⟩
  · have hcv : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        NormalFrame.crossRight m (v p.1) :=
      (NormalFrame.crossRight m).contDiff.comp (hv.comp contDiff_fst)
    have hv1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => v p.1 :=
      hv.comp contDiff_fst
    have hw : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 := contDiff_snd
    have hm' : ContDiff ℝ ∞ fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => m := contDiff_const
    have hy' : ContDiff ℝ ∞ fun _ : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := contDiff_const
    have hcy : ContDiff ℝ ∞ fun _ : ℝ × EuclideanSpace ℝ (Fin 3) =>
        NormalFrame.crossRight m (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := contDiff_const
    simp only [FunLike.coe_smul, Pi.smul_apply, jetMap_apply]
    refine ContDiff.smul ((hcv.inner ℝ hcv).inv fun p => hΔ p.1) ?_
    exact (((((hm'.inner ℝ hm').mul (hv1.inner ℝ hw)).sub
      ((hv1.inner ℝ hm').mul (hm'.inner ℝ hw))).smul hy').add
      ((((hv1.inner ℝ hv1).mul (hm'.inner ℝ hw)).sub
        ((hv1.inner ℝ hm').mul (hv1.inner ℝ hw))).smul hm')).add ((hcv.inner ℝ hw).smul hcy)
  · intro u
    have hinj := injective_jetMap (hc u) hy hmy
    intro x y hxy
    simp only [FunLike.coe_smul, Pi.smul_apply] at hxy
    exact hinj (smul_right_injective _ (inv_ne_zero (hΔ u)) hxy)
  · intro u
    simp only [FunLike.coe_smul, Pi.smul_apply]
    rw [jetMap_left, smul_smul, inv_mul_cancel₀ (hΔ u), one_smul]
  · intro u hu
    ext1 w
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    rw [← hu, jetMap_self, smul_smul, inv_mul_cancel₀ (hΔ u), one_smul]

/-- **A ball around the base point meets each curve only near the base parameter.**  For a
continuous family `G u` of closed curves without self-intersections, `u ∈ [0, 1]`, and `η < 1`,
the points `G u t` with `cos t ≤ η` stay at a distance from the base point `G u 0` that is
bounded below uniformly in `u`. -/
theorem exists_pos_le_dist_base {X : Type*} [MetricSpace X] (G : ℝ → ℝ → X)
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hper : ∀ u, Function.Periodic (G u) (2 * Real.pi))
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, G u s = G u t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {η : ℝ} (hη : η < 1) :
    ∃ ρ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, Real.cos t ≤ η → ρ ≤ dist (G u t) (G u 0) := by
  have hK : IsCompact
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ {p : ℝ × ℝ | Real.cos p.2 ≤ η}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (Real.continuous_cos.comp continuous_snd) continuous_const)
  have hcont : Continuous fun p : ℝ × ℝ => dist (G p.1 p.2) (G p.1 0) :=
    hG.dist (hG.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨ρ, hρ, h⟩ := IsotopyTrack.exists_pos_forall_ge_of_isCompact hK hcont.continuousOn
    (fun p hp => by
      rw [dist_pos]
      intro heq
      obtain ⟨k, hk⟩ := hinj p.1 hp.1.1 p.2 0 heq
      have hcos : Real.cos p.2 = 1 := by
        have : p.2 = (k : ℝ) * (2 * Real.pi) := by linarith
        rw [this]
        exact (Real.cos_eq_one_iff _).2 ⟨k, rfl⟩
      have : Real.cos p.2 ≤ η := hp.2
      linarith)
  refine ⟨ρ, hρ, fun u hu t ht => ?_⟩
  obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
  have h1 : G u (t' + m * (2 * Real.pi)) = G u t' := (hper u).int_mul m t'
  have h2 : Real.cos (t' + m * (2 * Real.pi)) = Real.cos t' := Real.cos_periodic.int_mul m t'
  rw [h1]
  rw [h2] at ht
  exact h (u, t') ⟨⟨hu, ht'.1, ht'.2.le⟩, ht⟩

/-- Every real number is within `π` of a translate of another given number by an integer
multiple of `2π`. -/
theorem exists_int_abs_sub_le_pi (s t : ℝ) :
    ∃ k : ℤ, |s - k * (2 * Real.pi) - t| ≤ Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨round ((s - t) / (2 * Real.pi)), ?_⟩
  have h := abs_sub_round ((s - t) / (2 * Real.pi))
  have e : s - round ((s - t) / (2 * Real.pi)) * (2 * Real.pi) - t =
      ((s - t) / (2 * Real.pi) - round ((s - t) / (2 * Real.pi))) * (2 * Real.pi) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

/-- A closed curve satisfying a chord–arc estimate has no self-intersections. -/
theorem exists_int_of_chordArc {E : Type*} [NormedAddCommGroup E] {G : ℝ → E}
    (hper : Function.Periodic G (2 * Real.pi)) {κ : ℝ}
    (hκ : 0 < κ) (hG : ∀ s t, |s - t| ≤ Real.pi → κ * |s - t| ≤ ‖G s - G t‖) {s t : ℝ}
    (hst : G s = G t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_pi s t
  refine ⟨k, ?_⟩
  have h1 := hG _ _ hk
  have e : G (s - k * (2 * Real.pi)) = G s := hper.sub_int_mul_eq k
  rw [e, hst, sub_self, norm_zero] at h1
  have h2 : |s - k * (2 * Real.pi) - t| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h3 := abs_nonpos_iff.1 h2
  linarith

section ChordArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform chord–arc estimate.**  In a twice continuously differentiable family `F u` of
closed regular curves without self-intersections, `u ∈ [0, 1]`, the distance of two points of a
curve is bounded below by a fixed multiple of the distance of their parameters, as long as these
are at most half a period apart. -/
theorem exists_chordArc (F : ℝ → ℝ → E) (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2))
    (hper : ∀ u, Function.Periodic (F u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, deriv (F u) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, F u s = F u t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ κ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, |s - t| ≤ Real.pi →
      κ * |s - t| ≤ ‖F u s - F u t‖ := by
  have hpi := Real.pi_pos
  set F' : ℝ → Unit → ℝ → E := fun u _ t => F u t with hF'def
  have hF' : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F' p.1 i p.2 := fun _ => hF
  have hvel : ∀ u i t, IsotopyTrack.velT F' u i t = deriv (F u) t := fun u i t =>
    (IsotopyTrack.hasDerivAt_velT hF' u i t).deriv.symm
  obtain ⟨m, hm0, hm⟩ := IsotopyTrack.exists_pos_le_norm (IsotopyTrack.velT F')
    (fun i => (IsotopyTrack.contDiff_velT hF' i).continuous) 0 (2 * Real.pi)
    (fun u hu i t _ => by rw [hvel]; exact hderiv u hu t)
  obtain ⟨M₂, hM₂0, hM₂⟩ := IsotopyTrack.exists_lipschitz_time (IsotopyTrack.velT F')
    (IsotopyTrack.contDiff_velT hF') (-(2 * Real.pi)) (2 * (2 * Real.pi))
  set δ : ℝ := min Real.pi (m / (2 * (M₂ + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min hpi (by positivity)
  have hδpi : δ ≤ Real.pi := min_le_left _ _
  have hδm : M₂ * δ ≤ m / 2 := by
    have h1 : δ ≤ m / (2 * (M₂ + 1)) := min_le_right _ _
    have h2 : M₂ * δ ≤ M₂ * (m / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left h1 hM₂0
    have h3 : M₂ * (m / (2 * (M₂ + 1))) ≤ m / 2 := by
      rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    exact h2.trans h3
  obtain ⟨d, hd0, hd⟩ := IsotopyTrack.exists_far_lower_bound hF' (P := 2 * Real.pi) hδ0
    (fun u hu i j s t h => ⟨rfl, hinj u hu s t h⟩)
  refine ⟨min (m / 2) (d / (2 * Real.pi)), lt_min (by positivity) (by positivity), ?_⟩
  intro u hu s t hst
  obtain ⟨t', ht', k, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
  have ht'' : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht'.1, ht'.2.le⟩
  set s' : ℝ := s - k * (2 * Real.pi) with hs'def
  have hs : s = s' + k * (2 * Real.pi) := by rw [hs'def]; ring
  have e1 : F u s = F u s' := by rw [hs]; exact (hper u).int_mul k s'
  have e2 : F u (t' + k * (2 * Real.pi)) = F u t' := (hper u).int_mul k t'
  have e3 : s - (t' + k * (2 * Real.pi)) = s' - t' := by rw [hs'def]; ring
  rw [e1, e2, e3]
  rw [e3] at hst
  have hκ1 : min (m / 2) (d / (2 * Real.pi)) ≤ m / 2 := min_le_left _ _
  have hκ2 : min (m / 2) (d / (2 * Real.pi)) ≤ d / (2 * Real.pi) := min_le_right _ _
  have hfar : min (m / 2) (d / (2 * Real.pi)) * |s' - t'| ≤ d := by
    calc min (m / 2) (d / (2 * Real.pi)) * |s' - t'|
        ≤ d / (2 * Real.pi) * Real.pi :=
          mul_le_mul hκ2 hst (abs_nonneg _) (by positivity)
      _ ≤ d := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  by_cases hnear : |s' - t'| ≤ δ
  · have h1 := IsotopyTrack.near_lower_bound hF' (P := 2 * Real.pi) (m := m) (M₂ := M₂) (δ := δ)
      hm hM₂0 (by
        intro i u hu s hs t ht
        refine hM₂ i u hu s ?_ t ?_
        · simpa using hs
        · simpa using ht) (by linarith) hδm () hu ht'' hnear
    have e4 : F' u () (t' + (s' - t')) = F u s' := by
      simp [hF'def]
    rw [e4] at h1
    exact (mul_le_mul_of_nonneg_right hκ1 (abs_nonneg _)).trans h1
  · push Not at hnear
    rcases le_or_gt t' s' with hle | hlt
    · have habs : |s' - t'| = s' - t' := abs_of_nonneg (by linarith)
      rw [habs] at hnear hst
      have h1 := hd () () u hu t' ht'' s' ⟨hle, by linarith⟩ (Or.inr ⟨hnear.le, by linarith⟩)
      exact hfar.trans h1
    · have habs : |s' - t'| = t' - s' := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [habs] at hnear hst
      have h1 := hd () () u hu t' ht'' (s' + 2 * Real.pi) ⟨by linarith, by linarith⟩
        (Or.inr ⟨by linarith, by linarith⟩)
      have e4 : F' u () (s' + 2 * Real.pi) = F u s' := hper u s'
      rw [e4] at h1
      exact hfar.trans h1

/-- A curve satisfying a chord–arc estimate has nonzero velocity wherever it is
differentiable. -/
theorem deriv_ne_zero_of_chordArc {G : ℝ → E} {κ : ℝ}
    (hκ : 0 < κ) (hG : ∀ s t, |s - t| ≤ Real.pi → κ * |s - t| ≤ ‖G s - G t‖) {t : ℝ}
    (hd : DifferentiableAt ℝ G t) : deriv G t ≠ 0 := by
  intro h0
  have h1 := hd.hasDerivAt
  rw [h0, hasDerivAt_iff_isLittleO_nhds_zero] at h1
  have h2 := h1.def (half_pos hκ)
  have h3 : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ Real.pi := by
    have : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Metric.ball (0 : ℝ) Real.pi :=
      Metric.ball_mem_nhds _ Real.pi_pos
    filter_upwards [this] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact hh.le
  have h4 : ∀ᶠ h : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin]
      with h hh1 hh2 hh3
    have h5 := hG (t + h) t (by simpa using hh2)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, add_sub_cancel_left] at hh1 h5
    have h6 : 0 < |h| := abs_pos.2 hh3
    nlinarith
  exact (h4.exists).elim fun _ h => h

end ChordArc


/-- The derivative of the smooth transition function is bounded on `[0, 2]`. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ L, 0 ≤ L ∧ ∀ y ∈ Set.Icc (0 : ℝ) 2, |deriv Real.smoothTransition y| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max L 0, le_max_right _ _, fun y hy => (hL y hy).trans (le_max_left _ _)⟩

/-- A periodic cut-off function concentrated near the multiples of `2π`: it is `1` where
`cos t ≥ 1 - δ² / 10` and `0` where `cos t ≤ 1 - δ² / 5`. -/
noncomputable def cutoff (δ t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 10 * (1 - Real.cos t) / δ ^ 2)

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).div_const _))

/-- The cut-off function is `2π`-periodic. -/
theorem cutoff_periodic (δ : ℝ) : Function.Periodic (cutoff δ) (2 * Real.pi) := by
  intro t
  simp only [cutoff, Real.cos_add_two_pi]

/-- The cut-off function takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (δ t : ℝ) : cutoff δ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off function is `1` where `cos t ≥ 1 - δ² / 10`. -/
theorem cutoff_eq_one {δ t : ℝ} (hδ : δ ≠ 0) (h : 1 - δ ^ 2 / 10 ≤ Real.cos t) :
    cutoff δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hδ2 : 0 < δ ^ 2 := by positivity
  have : 10 * (1 - Real.cos t) / δ ^ 2 ≤ 1 := by
    rw [div_le_one hδ2]
    linarith
  linarith

/-- The cut-off function is `0` where `cos t ≤ 1 - δ² / 5`. -/
theorem cutoff_eq_zero {δ t : ℝ} (hδ : δ ≠ 0) (h : Real.cos t ≤ 1 - δ ^ 2 / 5) :
    cutoff δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hδ2 : 0 < δ ^ 2 := by positivity
  have : 2 ≤ 10 * (1 - Real.cos t) / δ ^ 2 := by
    rw [le_div_iff₀ hδ2]
    linarith
  linarith

/-- The derivative of the cut-off function. -/
theorem hasDerivAt_cutoff (δ t : ℝ) :
    HasDerivAt (cutoff δ)
      (deriv Real.smoothTransition (2 - 10 * (1 - Real.cos t) / δ ^ 2) *
        (-(10 * Real.sin t / δ ^ 2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 - 10 * (1 - Real.cos t) / δ ^ 2)
      (-(10 * Real.sin t / δ ^ 2)) t := by
    have h2 : HasDerivAt (fun t : ℝ => 10 * (1 - Real.cos t) / δ ^ 2)
        (10 * Real.sin t / δ ^ 2) t := by
      have h3 := (((Real.hasDerivAt_cos t).const_sub 1).const_mul 10).div_const (δ ^ 2)
      simpa using h3
    simpa using h2.const_sub 2
  have h4 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - 10 * (1 - Real.cos t) / δ ^ 2))
      (2 - 10 * (1 - Real.cos t) / δ ^ 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  exact h4.comp t h1

/-- For `|t| ≤ π`, the inequality `cos t ≥ 1 - δ² / 5` forces `|t| ≤ |δ|`. -/
theorem abs_le_of_le_cos {δ t : ℝ} (ht : |t| ≤ Real.pi) (h : 1 - δ ^ 2 / 5 ≤ Real.cos t) :
    |t| ≤ |δ| := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq ht
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith
  have h2 : 2 / Real.pi ^ 2 * t ^ 2 ≤ δ ^ 2 / 5 := by linarith
  have h3 : t ^ 2 ≤ δ ^ 2 := by
    have hpos : 0 < Real.pi ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at h2
    nlinarith [sq_nonneg δ]
  exact sq_le_sq.1 h3


section SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order vanishing, uniformly.**  If the members `D u`, `u ∈ [0, 1]`, of a twice
continuously differentiable family of curves vanish at `0` together with their derivative, then
`D u t` is bounded by a multiple of `t²` and its derivative by a multiple of `|t|`, uniformly in
`u ∈ [0, 1]` and `|t| ≤ 1`. -/
theorem exists_second_order_bound (D : ℝ → ℝ → E)
    (hD : ContDiff ℝ 2 fun p : ℝ × ℝ => D p.1 p.2)
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, D u 0 = 0) (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv (D u) 0 = 0) :
    ∃ M, 0 ≤ M ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 →
      ‖deriv (D u) t‖ ≤ M * |t| ∧ ‖D u t‖ ≤ M * |t| ^ 2 := by
  set D' : ℝ → Unit → ℝ → E := fun u _ t => D u t with hD'def
  have hD' : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => D' p.1 i p.2 := fun _ => hD
  have hvel : ∀ u i t, IsotopyTrack.velT D' u i t = deriv (D u) t := fun u i t =>
    (IsotopyTrack.hasDerivAt_velT hD' u i t).deriv.symm
  obtain ⟨M, hM0, hM⟩ := IsotopyTrack.exists_lipschitz_time (IsotopyTrack.velT D')
    (IsotopyTrack.contDiff_velT hD') (-1) 1
  refine ⟨M, hM0, fun u hu t ht => ?_⟩
  have hd : ∀ s, |s| ≤ 1 → ‖deriv (D u) s‖ ≤ M * |s| := by
    intro s hs
    have := hM () u hu s (abs_le.1 hs) 0 (by simp)
    rwa [hvel, hvel, h1 u hu, sub_zero, sub_zero] at this
  refine ⟨hd t ht, ?_⟩
  have hdiff : ∀ s, HasDerivAt (D u) (deriv (D u) s) s := fun s => by
    have := IsotopyTrack.hasDerivAt_velT hD' u () s
    rwa [hvel] at this
  have key := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := D u) (f' := deriv (D u)) (C := M * |t|)
    (fun s _ => (hdiff s).hasDerivWithinAt)
    (fun s hs => (hd s ((abs_le.2 hs).trans ht)).trans
      (mul_le_mul_of_nonneg_left (abs_le.2 hs) hM0))
    (x := 0) (y := t) ⟨by simp, by simp⟩ ⟨neg_abs_le t, le_abs_self t⟩
  rw [h0 u hu, sub_zero, sub_zero, Real.norm_eq_abs] at key
  calc ‖D u t‖ ≤ M * |t| * |t| := key
    _ = M * |t| ^ 2 := by ring

end SecondOrder


section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The cut-off of a curve vanishing to second order is slowly varying.**  If a periodic
curve `D` is bounded by `M t²` and its derivative by `M |t|` for `|t| ≤ 1`, then the derivative
of `t ↦ cutoff δ t • D t` is bounded by a multiple of `δ`. -/
theorem norm_deriv_cutoff_smul_le {D : ℝ → E} {M L δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 2, |deriv Real.smoothTransition y| ≤ L)
    (hDd : Differentiable ℝ D) (hper : Function.Periodic D (2 * Real.pi))
    (hD : ∀ t, |t| ≤ 1 → ‖deriv D t‖ ≤ M * |t| ∧ ‖D t‖ ≤ M * |t| ^ 2) (t : ℝ) :
    ‖deriv (fun t => cutoff δ t • D t) t‖ ≤ (10 * L + 1) * M * δ := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 ⟨le_rfl, by norm_num⟩)
  have hM0 : 0 ≤ M := by
    have := (hD 1 (by simp)).1
    simp only [abs_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hPper : Function.Periodic (fun t => cutoff δ t • D t) (2 * Real.pi) := by
    intro s
    simp only [cutoff_periodic δ s, hper s]
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_pi t 0
  rw [sub_zero] at hk
  rw [← (Reidemeister.periodic_deriv hPper).sub_int_mul_eq k]
  set t' : ℝ := t - k * (2 * Real.pi) with ht'def
  rcases lt_or_ge (Real.cos t') (1 - δ ^ 2 / 5) with hfar | hnear
  · have hev : (fun t => cutoff δ t • D t) =ᶠ[𝓝 t'] fun _ => (0 : E) := by
      have hopen : IsOpen {s : ℝ | Real.cos s < 1 - δ ^ 2 / 5} :=
        isOpen_lt Real.continuous_cos continuous_const
      filter_upwards [hopen.mem_nhds hfar] with s hs
      rw [cutoff_eq_zero hδ0.ne' (le_of_lt hs), zero_smul]
    rw [hev.deriv_eq, deriv_const, norm_zero]
    positivity
  · have ht'δ : |t'| ≤ δ := by
      have := abs_le_of_le_cos hk hnear
      rwa [abs_of_pos hδ0] at this
    have ht'1 : |t'| ≤ 1 := ht'δ.trans hδ1
    obtain ⟨hD1, hD2⟩ := hD t' ht'1
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hy : 2 - 10 * (1 - Real.cos t') / δ ^ 2 ∈ Set.Icc (0 : ℝ) 2 := by
      constructor
      · have : 10 * (1 - Real.cos t') / δ ^ 2 ≤ 2 := by
          rw [div_le_iff₀ hδ2]
          linarith
        linarith
      · have : 0 ≤ 10 * (1 - Real.cos t') / δ ^ 2 :=
          div_nonneg (by linarith [Real.cos_le_one t']) hδ2.le
        linarith
    have hderiv : HasDerivAt (fun t => cutoff δ t • D t) _ t' :=
      (hasDerivAt_cutoff δ t').smul (hDd t').hasDerivAt
    rw [hderiv.deriv]
    have hsin : |Real.sin t'| ≤ |t'| := Real.abs_sin_le_abs
    have hc1 : |deriv Real.smoothTransition (2 - 10 * (1 - Real.cos t') / δ ^ 2) *
        (-(10 * Real.sin t' / δ ^ 2))| ≤ L * (10 * δ / δ ^ 2) := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hδ2, abs_of_pos (by norm_num : (0:ℝ) < 10)]
      refine mul_le_mul (hL _ hy) ?_ (by positivity) hL0
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsin.trans ht'δ) (by norm_num)) hδ2.le
    have hc2 : ‖D t'‖ ≤ M * δ ^ 2 :=
      hD2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht'δ 2) hM0)
    have hc3 : ‖deriv D t'‖ ≤ M * δ := hD1.trans (mul_le_mul_of_nonneg_left ht'δ hM0)
    have hc4 : |cutoff δ t'| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_mem_Icc δ t').1]
      exact (cutoff_mem_Icc δ t').2
    calc ‖cutoff δ t' • deriv D t' + (deriv Real.smoothTransition
          (2 - 10 * (1 - Real.cos t') / δ ^ 2) * (-(10 * Real.sin t' / δ ^ 2))) • D t'‖
        ≤ ‖cutoff δ t' • deriv D t'‖ + ‖(deriv Real.smoothTransition
          (2 - 10 * (1 - Real.cos t') / δ ^ 2) * (-(10 * Real.sin t' / δ ^ 2))) • D t'‖ :=
          norm_add_le _ _
      _ ≤ 1 * (M * δ) + L * (10 * δ / δ ^ 2) * (M * δ ^ 2) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul hc4 hc3 (norm_nonneg _) zero_le_one)
            (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity))
      _ = (10 * L + 1) * M * δ := by
          field_simp
          ring

end Perturbation


/-- The unit circle of the `xy`-plane in terms of the first two basis vectors of `ℝ³`. -/
theorem circle_eq (t : ℝ) :
    (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) =
      Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp

/-- **Making a family of knots standard near the base point.**  Let `F u` be a smooth family of
closed curves in `ℝ³` which for `u ∈ [0, 1]` are regular, without self-intersections, pass
through `(1, 0, 0)` at `t = 0` and have velocity `(0, 1, 0)` there.  Then for every `c < 1` the
family can be modified on the arcs `cos t > c` only, to a smooth family `G u` of curves, again
regular and without self-intersections for `u ∈ [0, 1]`, that agree with the unit circle
`t ↦ (cos t, sin t, 0)` on a common arc `cos t > η`; the members of `F` are not changed at the
parameters where they already agree with the circle. -/
theorem exists_standard_near_zero (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2))
    (hper : ∀ u, Function.Periodic (F u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, deriv (F u) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, F u s = F u t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u 0 = !₂[1, 0, 0])
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv (F u) 0 = !₂[0, 1, 0]) {c : ℝ} (hc : c < 1) :
    ∃ (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), η < 1 ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ u, Function.Periodic (G u) (2 * Real.pi)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, deriv (G u) t ≠ 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, G u s = G u t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ u t, η < Real.cos t → G u t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ u t, Real.cos t ≤ c → G u t = F u t) ∧
      (∀ u t, F u t = !₂[Real.cos t, Real.sin t, 0] → G u t = F u t) := by
  set U : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) with hUdef
  have hUeq : ∀ t, (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) = U t := circle_eq
  have hU : ContDiff ℝ ∞ U :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hUper : Function.Periodic U (2 * Real.pi) := fun t => by
    simp only [hUdef, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hUd : ∀ t, HasDerivAt U (-Real.sin t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      Real.cos t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  set D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => U t - F u t with hDdef
  have hDs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => D p.1 p.2) := (hU.comp contDiff_snd).sub hF
  have hFd : ∀ u, Differentiable ℝ (F u) := fun u =>
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hDd : ∀ u, Differentiable ℝ (D u) := fun u => (hU.differentiable (by simp)).sub (hFd u)
  have hD0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, D u 0 = 0 := by
    intro u hu
    simp [hDdef, hUdef, h0 u hu]
  have hD1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv (D u) 0 = 0 := by
    intro u hu
    have h : HasDerivAt (D u) _ 0 := (hUd 0).sub (hFd u 0).hasDerivAt
    rw [h.deriv, h1 u hu]
    simp
  have hDper : ∀ u, Function.Periodic (D u) (2 * Real.pi) := fun u t => by
    simp only [hDdef, hUper t, hper u t]
  obtain ⟨M, hM0, hM⟩ := exists_second_order_bound D (hDs.of_le (by norm_cast)) hD0 hD1
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨κ, hκ, hchord⟩ := exists_chordArc F (hF.of_le (by norm_cast)) hper hderiv hinj
  obtain ⟨δ, hδ0, hδ1, hδc, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ 2 ≤ 5 * (1 - c) ∧
      (10 * L + 1) * M * δ < κ := by
    have hB : 0 ≤ (10 * L + 1) * M := by positivity
    refine ⟨min 1 (min (5 * (1 - c)) (κ / (2 * ((10 * L + 1) * M + 1)))), ?_, min_le_left _ _,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (by linarith) (by positivity))
    · set δ := min 1 (min (5 * (1 - c)) (κ / (2 * ((10 * L + 1) * M + 1))))
      have h1 : δ ≤ 1 := min_le_left _ _
      have h2 : δ ≤ 5 * (1 - c) := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : 0 < δ := lt_min one_pos (lt_min (by linarith) (by positivity))
      nlinarith
    · set δ := min 1 (min (5 * (1 - c)) (κ / (2 * ((10 * L + 1) * M + 1))))
      have h2 : δ ≤ κ / (2 * ((10 * L + 1) * M + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h3 : (10 * L + 1) * M * δ ≤
          (10 * L + 1) * M * (κ / (2 * ((10 * L + 1) * M + 1))) :=
        mul_le_mul_of_nonneg_left h2 hB
      have h4 : (10 * L + 1) * M * (κ / (2 * ((10 * L + 1) * M + 1))) < κ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h3 h4
  have hPd : ∀ u, Differentiable ℝ fun t => cutoff δ t • D u t := fun u =>
    ((contDiff_cutoff δ).differentiable (by simp)).smul (hDd u)
  have hGchord : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, |s - t| ≤ Real.pi →
      (κ - (10 * L + 1) * M * δ) * |s - t| ≤
        ‖(F u s + cutoff δ s • D u s) - (F u t + cutoff δ t • D u t)‖ := by
    intro u hu s t hst
    have hP : ‖cutoff δ s • D u s - cutoff δ t • D u t‖ ≤ (10 * L + 1) * M * δ * |s - t| := by
      have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun t => cutoff δ t • D u t) (C := (10 * L + 1) * M * δ)
        (fun x _ => hPd u x)
        (fun x _ => norm_deriv_cutoff_smul_le hδ0 hδ1 hL (hDd u) (hDper u) (hM u hu) x)
        (Set.mem_univ t) (Set.mem_univ s)
      simpa [Real.norm_eq_abs] using this
    have h2 := hchord u hu s t hst
    have h3 : ‖F u s - F u t‖ ≤ ‖(F u s + cutoff δ s • D u s) - (F u t + cutoff δ t • D u t)‖ +
        ‖cutoff δ s • D u s - cutoff δ t • D u t‖ := by
      have := norm_sub_le ((F u s + cutoff δ s • D u s) - (F u t + cutoff δ t • D u t))
        (cutoff δ s • D u s - cutoff δ t • D u t)
      have e : (F u s + cutoff δ s • D u s) - (F u t + cutoff δ t • D u t) -
          (cutoff δ s • D u s - cutoff δ t • D u t) = F u s - F u t := by abel
      rwa [e] at this
    have h4 : (κ - (10 * L + 1) * M * δ) * |s - t| =
        κ * |s - t| - (10 * L + 1) * M * δ * |s - t| := by ring
    linarith
  refine ⟨fun u t => F u t + cutoff δ t • D u t, 1 - δ ^ 2 / 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < δ ^ 2 := by positivity
    linarith
  · exact hF.add (((contDiff_cutoff δ).comp contDiff_snd).smul hDs)
  · intro u t
    simp only [hper u t, cutoff_periodic δ t, hDper u t]
  · intro u hu t
    exact deriv_ne_zero_of_chordArc (by linarith) (hGchord u hu) ((hFd u t).add (hPd u t))
  · intro u hu s t hst
    refine exists_int_of_chordArc ?_ (sub_pos.2 hδκ) (hGchord u hu) hst
    intro t
    simp only [hper u t, cutoff_periodic δ t, hDper u t]
  · intro u t ht
    simp only
    rw [cutoff_eq_one hδ0.ne' ht.le, one_smul, hUeq]
    simp [hDdef]
  · intro u t ht
    simp only
    rw [cutoff_eq_zero hδ0.ne' (by linarith), zero_smul, add_zero]
  · intro u t ht
    have h : D u t = 0 := by
      simp only [hDdef, ← hUeq, ht, sub_self]
    simp only
    rw [h, smul_zero, add_zero]

end Knot.SumUnique
