/-
Invariant coefficients as parameters near a point of the space of deformations.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Segment

/-!
# Invariant coefficients as parameters

The bounded coefficients invariant under the group deformed by `x` form a subspace of `L^∞`;
those of norm less than `1` parametrise the classes, the distance from the class of `x` is at
most `artanh` of the norm, and each class is reached by a coefficient of norm at most nearly its
distance.

## Main definitions

* `Kleinian.Teichmueller.coefficientSpace x`: the invariant coefficients at `x`.
* `Kleinian.Teichmueller.param x v`: the class deformed further by `v`.

## Main results

* `Kleinian.Teichmueller.param_eq`: the class is that of any solution.
* `Kleinian.Teichmueller.dist_param_le`: the upper bound for the distance.
* `Kleinian.Teichmueller.exists_param_eq`: every class is reached.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {A : Frame} {x x' y : Deformation A}

/-- Invariance depends only on the class. -/
theorem IsInvariant.congr {μ : ℂ → ℂ} (h : IsInvariant x μ) (hx : x ≈ x') : IsInvariant x' μ :=
  fun a ha g hg => h a ha g (Deformation.conjugates_congr (Setoid.symm hx) ha hg)

/-- Pulling back respects equality almost everywhere. -/
theorem beltramiPullback_congr_ae (g : SL(2, ℂ)) {μ μ' : ℂ → ℂ} (h : μ =ᵐ[volume] μ') :
    beltramiPullback g μ =ᵐ[volume] beltramiPullback g μ' :=
  (ae_comp_moebiusMap g h).mono fun z hz => by rw [beltramiPullback, beltramiPullback, hz]

/-- The coefficients of `L^∞` invariant under the deformed group. -/
def coefficientSpace (x : Deformation A) : Submodule ℂ (Lp ℂ ⊤ (volume : Measure ℂ)) where
  carrier := {v | IsInvariant x v}
  add_mem' {v w} hv hw a ha g hg := by
    filter_upwards [Lp.coeFn_add v w, beltramiPullback_congr_ae g (Lp.coeFn_add v w),
      hv a ha g hg, hw a ha g hg] with z h1 h2 h3 h4
    rw [h1, h2, beltramiPullback, Pi.add_apply, Pi.add_apply, add_mul, h3, h4, beltramiPullback,
      beltramiPullback]
  zero_mem' a ha g hg := by
    have h0 := Lp.coeFn_zero (E := ℂ) (p := ⊤) (μ := (volume : Measure ℂ))
    filter_upwards [h0, beltramiPullback_congr_ae g h0] with z h1 h2
    rw [h1, h2, beltramiPullback, Pi.zero_apply, Pi.zero_apply, zero_mul]
  smul_mem' c v hv a ha g hg := by
    filter_upwards [Lp.coeFn_smul c v, beltramiPullback_congr_ae g (Lp.coeFn_smul c v),
      hv a ha g hg] with z h1 h2 h3
    rw [h1, h2, beltramiPullback, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3,
      beltramiPullback, mul_assoc]

/-- Equivalent deformations have the same invariant coefficients. -/
theorem coefficientSpace_congr (h : x ≈ x') : coefficientSpace x = coefficientSpace x' :=
  Submodule.ext fun _ => ⟨fun hv => IsInvariant.congr hv h,
    fun hv => IsInvariant.congr hv (Setoid.symm h)⟩

open Classical in
/-- The class of `x` deformed further by `v`; the class of `x` if `‖v‖ ≥ 1`. -/
def param (x : Deformation A) (v : coefficientSpace x) : Space A :=
  if h : ‖v‖ < 1 then
    Space.mk (exists_comp_solution x (norm_nonneg v) h (Lp.aestronglyMeasurable _)
      (ae_norm_coeFn_le _) v.2).choose
  else Space.mk x

/-- **The parametrised class is that of any solution.** -/
theorem param_eq (v : coefficientSpace x) (hv : ‖v‖ < 1) (hy : ∃ p : ℂ → ℂ, HasWeakWirtinger
      (x.map.symm.trans y.map) p fun z => (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * p z) :
    param x v = Space.mk y := by
  rw [param, dif_pos hv]
  obtain ⟨p, hp⟩ := hy
  obtain ⟨q, hq⟩ := (exists_comp_solution x (norm_nonneg v) hv (Lp.aestronglyMeasurable _)
    (ae_norm_coeFn_le _) v.2).choose_spec
  have h0 := x.map.symm_apply_eq.2 x.map_zero.symm
  have h1 := x.map.symm_apply_eq.2 x.map_one.symm
  have he := eq_of_coefficient (norm_nonneg v) hv (Lp.aestronglyMeasurable _)
    (ae_norm_coeFn_le _) (by simp [h0, Deformation.map_zero]) (by simp [h1, Deformation.map_one]) hq
    (ae_of_all _ fun _ => rfl) (by simp [h0, y.map_zero]) (by simp [h1, y.map_one]) hp
    (ae_of_all _ fun _ => rfl)
  refine Space.mk_eq_mk.2 fun u _ => ?_
  rw [show (exists_comp_solution x (norm_nonneg v) hv (Lp.aestronglyMeasurable _)
    (ae_norm_coeFn_le _) v.2).choose.map = y.map from Homeomorph.ext fun z => by
      simpa using DFunLike.congr_fun he (x.map z)]

/-- A parametrised class has a representative that solves the equation. -/
theorem exists_param_eq_mk (v : coefficientSpace x) (hv : ‖v‖ < 1) :
    ∃ y : Deformation A, param x v = Space.mk y ∧ ∃ p : ℂ → ℂ, HasWeakWirtinger
      (x.map.symm.trans y.map) p fun z => (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * p z := by
  obtain ⟨y, p, hp⟩ :=
    exists_comp_solution x (norm_nonneg v) hv (Lp.aestronglyMeasurable _) (ae_norm_coeFn_le _) v.2
  exact ⟨y, param_eq v hv ⟨p, hp⟩, p, hp⟩

/-- **The distance is at most `artanh` of the norm.** -/
theorem dist_param_le (v : coefficientSpace x) (hv : ‖v‖ < 1) :
    dist (param x v) (Space.mk x) ≤ Real.artanh ‖v‖ := by
  obtain ⟨y, hy, p, hp⟩ := exists_param_eq_mk v hv
  rw [hy, dist_comm]
  refine Space.dist_mk_le (Real.artanh_nonneg (norm_nonneg v)) ?_
  rw [Real.tanh_artanh ⟨by linarith [norm_nonneg v], hv⟩]
  exact ⟨by simp [x.map.symm_apply_eq.2 x.map_zero.symm, y.map_zero],
    by simp [x.map.symm_apply_eq.2 x.map_one.symm, y.map_one], _, p,
    Lp.aestronglyMeasurable _, ae_norm_coeFn_le _, hp⟩

/-- The zero coefficient gives the class itself. -/
theorem param_zero (x : Deformation A) : param x 0 = Space.mk x :=
  dist_le_zero.1 <| (dist_param_le 0 (by simp)).trans_eq (by simp)

/-- `tanh d ≤ d` for `d ≥ 0`. -/
theorem tanh_le_self {d : ℝ} (hd : 0 ≤ d) : Real.tanh d ≤ d := by
  have h := Real.sum_range_le_log_div (tanh_nonneg hd) (Real.tanh_lt_one d) 1
  rw [← Real.artanh_eq_half_log ⟨by linarith [tanh_nonneg hd], (Real.tanh_lt_one d).le⟩,
    Real.artanh_tanh] at h
  simpa using h

/-- **Every class is reached** by a coefficient of norm at most nearly the distance. -/
theorem exists_param_eq (x : Deformation A) (w : Space A) {η : ℝ} (hη : 0 < η) :
    ∃ v : coefficientSpace x, param x v = w ∧ ‖v‖ < 1 ∧
      ‖v‖ ≤ (1 + η) * dist w (Space.mk x) := by
  rcases eq_or_ne w (Space.mk x) with rfl | hne
  · exact ⟨0, param_zero x, by simp, by simp⟩
  have hpos := dist_pos.2 hne
  set d := (1 + η) * dist w (Space.mk x)
  have hd : 0 ≤ d := by positivity
  obtain ⟨y, rfl, hq⟩ := Space.exists_mk_of_dist_lt (x := x) (v := w) (d := d)
    (by rw [dist_comm]; simp only [d]; nlinarith)
  obtain ⟨μ, p, hμ, hb, hp⟩ := hq.exists_coefficient
  have hmem : MemLp μ ⊤ volume := memLp_top_of_bound hμ _ hb
  have hnorm : ‖hmem.toLp μ‖ ≤ Real.tanh d := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal (tanh_nonneg hd))
  have hv : hmem.toLp μ ∈ coefficientSpace x := fun a ha g hg => by
    filter_upwards [hmem.coeFn_toLp, beltramiPullback_congr_ae g hmem.coeFn_toLp,
      isInvariant_between x y hd hμ hb hp a ha g hg] with z h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨⟨_, hv⟩, param_eq _ (hnorm.trans_lt (Real.tanh_lt_one d)) ⟨p, ?_⟩,
    hnorm.trans_lt (Real.tanh_lt_one d), hnorm.trans (tanh_le_self hd)⟩
  exact hp.congr (ae_eq_refl _) (hmem.coeFn_toLp.mono fun z hz => by simp only [hz])

/-- A parametrised class depends only on the class of the deformation and the coefficient. -/
theorem param_congr (h : x ≈ x') (v : coefficientSpace x) (v' : coefficientSpace x')
    (hv : (v : Lp ℂ ⊤ (volume : Measure ℂ)) = v') (hn : ‖v‖ < 1) : param x v = param x' v' := by
  obtain ⟨y, hy, p, hp⟩ := exists_param_eq_mk v hn
  have hn' : ‖v'‖ < 1 := by rwa [← Submodule.norm_coe, ← hv, Submodule.norm_coe]
  obtain ⟨y', hy', p', hp'⟩ := exists_param_eq_mk v' hn'
  rw [hy, hy']
  refine Space.mk_eq_mk.2 fun u hu => ?_
  rw [← hv] at hp'
  have h0 := x.map.symm_apply_eq.2 x.map_zero.symm
  have h1 := x.map.symm_apply_eq.2 x.map_one.symm
  have h0' := x'.map.symm_apply_eq.2 x'.map_zero.symm
  have h1' := x'.map.symm_apply_eq.2 x'.map_one.symm
  have he := eq_of_coefficient (norm_nonneg v) hn (Lp.aestronglyMeasurable _)
    (ae_norm_coeFn_le _) (by simp [h0, y.map_zero]) (by simp [h1, y.map_one]) hp
    (ae_of_all _ fun _ => rfl) (by simp [h0', y'.map_zero]) (by simp [h1', y'.map_one]) hp'
    (ae_of_all _ fun _ => rfl)
  induction u using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hz := h hu
    rw [onePointCongr_coe, onePointCongr_coe, OnePoint.coe_eq_coe] at hz ⊢
    have hh : y.map (x.map.symm (x.map z)) = y'.map (x'.map.symm (x.map z)) :=
      DFunLike.congr_fun he (x.map z)
    rwa [x.map.symm_apply_apply, hz, x'.map.symm_apply_apply] at hh

namespace Space

/-- Near a class the parameters can be chosen of almost the distance. -/
theorem eventually_exists_param (w : Space A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 w, ∃ v : coefficientSpace w.rep, param w.rep v = u ∧
      ‖v‖ ≤ (1 + η) * dist u w :=
  Eventually.of_forall fun u => by
    obtain ⟨v, hv, -, hb⟩ := exists_param_eq w.rep u hη
    exact ⟨v, hv, by rwa [mk_rep] at hb⟩

end Space

end Kleinian.Teichmueller
