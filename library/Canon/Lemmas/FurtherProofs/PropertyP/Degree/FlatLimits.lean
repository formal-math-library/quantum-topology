/-
Moved sums of transports near the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.MovedSum
import Mathlib.Analysis.Complex.Convex

/-!
# Moved sums of transports near the ends

The translations and rotations preserve the norm of a sum of transports where the connection is
flat.  So the sum does not vanish near the ends if this holds for the flat limits of a connection.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.exists_le_norm_transportSum`,
  `FurtherProofs.PropertyP.IsPlaneMotion.exists_forall_transportSum_eq_zero`: connections which
  are flat near the ends.
* `FurtherProofs.PropertyP.IsPlaneMotion.exists_norm_transportSum_sub_lt`: connections with flat
  limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]} {x₀ : M}
  {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- Properties which hold near the ends hold for the points of a compact set which are moved far. -/
theorem exists_forall_move {K : Set M} (hK : IsCompact K) {P : M → Prop}
    (hP : ∀ᶠ x in cocompact M, P x) : ∃ R, ∀ z : ℂ, R < |z.re| → ∀ x ∈ K, P (μ z x) := by
  obtain ⟨L, hL, hLP⟩ := mem_cocompact.1 hP
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h.contMDiff_log_norm.continuous.continuousOn
  obtain ⟨D, hD⟩ := hL.exists_bound_of_continuousOn h.contMDiff_log_norm.continuous.continuousOn
  refine ⟨|C| + |D|, fun z hz x hx => hLP fun hxL => ?_⟩
  have h1 := (hC x hx).trans (le_abs_self C)
  have h2 := (hD _ hxL).trans (le_abs_self D)
  rw [h.log_norm_place, Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs] at h1
  have h3 := abs_sub_abs_le_abs_add (2 * Real.pi * z.re) (Real.log ‖ρ x‖)
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have h4 := Real.two_le_pi
  have h5 := abs_nonneg z.re
  nlinarith

/-- The paths to the points over one run in a compact set. -/
theorem exists_isCompact_paths [IsManifold I ∞ M] (hw : IsTransportWeight γ w) :
    ∃ K, IsCompact K ∧ x₀ ∈ K ∧ ∀ y, ρ y = 1 → ∀ k, y ∈ tsupport (w k) → ∀ s ∈ Icc (0 : ℝ) 1,
      (γ k).point (s, y) ∈ K := by
  refine ⟨{x₀} ∪ ⋃ k, (γ k).point '' (Icc (0 : ℝ) 1 ×ˢ ({y | ρ y = 1} ∩ tsupport (w k))),
    isCompact_singleton.union (isCompact_iUnion fun k => ?_), by simp, fun y hy k hk s hs => ?_⟩
  · exact (isCompact_Icc.prod (h.isCompact_place.inter_right
      (isClosed_tsupport (w k)))).image_of_continuousOn ((γ k).contMDiffOn_point.continuousOn.mono
        (prod_mono (subset_univ _) (inter_subset_right.trans (hw.tsupport_subset k))))
  · exact .inr (mem_iUnion.2 ⟨k, (s, y), ⟨hs, hy, hk⟩, rfl⟩)

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ E]
  (hw : IsTransportWeight γ w) (ht : IsTwist e q) (hA : IsConnection I q A)
  (he : IsLocalFrameOn I E ∞ e univ)
include hw ht hA he

/-- On flat connections the motions preserve the norm of the sum of transports. -/
theorem fderiv_norm_transportSum {z : ℂ} {y : M} (hflat : ∀ k, w k y ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ i j, curvature he A i j (μ z ((γ k).point (s, y))) = 0) :
    HasFDerivAt (fun z => ‖transportSum q γ w (fun i x => A i (μ z x)) y‖ ^ 2)
      (0 : ℂ →L[ℝ] ℝ) z := by
  let g : ℂ → ℍ[ℝ] := fun z => transportSum q γ w (fun i x => A i (μ z x)) y
  have hd : Differentiable ℝ g := ((h.contMDiff_transportSum hw hA).comp (contMDiff_id.prodMk
    contMDiff_const)).contDiff.differentiable (by simp)
  refine (hd z).hasFDerivAt.norm_sq.congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
  set A' : Fin 4 → M → ℍ[ℝ] := fun i x => A i (μ z x)
  have hA' : IsConnection I q A' := h.isConnection_comp hA z
  have h1 := h.hasDerivAt_transportSum he hw ht hA' c y
  rw [transportSumDeriv_moveForm (fun k hk s hs i j => (h.curvature_comp he hA _ i j _).trans
    (hflat k hk s hs i j)) c, zero_add] at h1
  simp only [A', ← h.add] at h1
  have h2 : HasDerivAt (fun r : ℝ => z + r * c) c 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_add z
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => z + r * c) 0
    (hd (z + (0 : ℝ) * c)).hasFDerivAt h2
  have h4 := h3.unique h1
  have h5 : ∀ S a : ℍ[ℝ], a.re = 0 → inner ℝ S (S * a) = 0 ∧ inner ℝ S (a * S) = 0 :=
    fun S a ha => by
      constructor <;> simp [Quaternion.inner_def, ha] <;> ring
  have h6 : ∀ x, (moveValue v A' c x).re = 0 := fun x => by
    rw [moveValue, ← realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [(hA' i).2.1]
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
  show (2 : ℕ) • inner ℝ (g z) (fderiv ℝ g z c) = 0
  rw [h4, inner_sub_right, (h5 _ _ (h6 _)).1, (h5 _ _ (h6 _)).2, sub_zero, smul_zero]

/-- Near the ends the norm of the sum of transports does not change, if the connection is flat
there. -/
theorem exists_norm_transportSum_eq
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0) :
    ∃ R, 0 ≤ R ∧ ∀ y, ρ y = 1 → ∀ z z' : ℂ, R < z.re ∧ R < z'.re ∨ z.re < -R ∧ z'.re < -R →
      ‖transportSum q γ w (fun i x => A i (μ z x)) y‖ =
        ‖transportSum q γ w (fun i x => A i (μ z' x)) y‖ := by
  obtain ⟨K, hK, -, hKγ⟩ := h.exists_isCompact_paths hw
  obtain ⟨R, hR⟩ := h.exists_forall_move hK hflat
  have hconst : ∀ (U : Set ℂ), IsOpen U → Convex ℝ U → (∀ z ∈ U, R < |z.re|) → ∀ y, ρ y = 1 →
      ∀ z ∈ U, ∀ z' ∈ U, ‖transportSum q γ w (fun i x => A i (μ z x)) y‖ =
        ‖transportSum q γ w (fun i x => A i (μ z' x)) y‖ := fun U hU hUc hUR y hy z hz z' hz' => by
    have h1 := fun z (hz : z ∈ U) => h.fderiv_norm_transportSum hw ht hA he (z := z) (y := y)
      fun k hk s hs => hR z (hUR z hz) _ (hKγ y hy k (subset_tsupport _ hk) s hs)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (hU.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hUc.isPreconnected
        (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (h1 z hz).fderiv) hz hz')
  refine ⟨|R|, abs_nonneg R, fun y hy z z' hz => ?_⟩
  rcases hz with hz | hz
  · exact hconst {z | |R| < z.re} (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt |R|)
      (fun z hz => (le_abs_self R).trans_lt (hz.trans_le (le_abs_self _))) y hy z hz.1 z' hz.2
  · exact hconst {z | z.re < -|R|} (isOpen_lt Complex.continuous_re continuous_const)
      (convex_halfSpace_re_lt (-|R|)) (fun z hz => (le_abs_self R).trans_lt
        ((lt_neg.1 hz).trans_le (neg_le_abs _))) y hy z hz.1 z' hz.2

/-- Sums of transports which vanish in the limits vanish near the ends, if the connection is flat
there. -/
theorem exists_forall_transportSum_eq_zero
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (h0 : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y = 0) :
    ∃ R, ∀ z : ℂ, R < |z.re| → ∀ y, ρ y = 1 →
      transportSum q γ w (fun i x => A i (μ z x)) y = 0 := by
  obtain ⟨R, -, hR⟩ := h.exists_norm_transportSum_eq hw ht hA he hflat
  refine ⟨R, fun z hz y hy => norm_eq_zero.1 ?_⟩
  rcases lt_abs.1 hz with h1 | h1
  · obtain ⟨t, ht1, ht2⟩ := (((h0 y hy).filter_mono atTop_le_cocompact).and
      (eventually_gt_atTop R)).exists
    rw [hR y hy z t (.inl ⟨h1, by simpa using ht2⟩), ht1, norm_zero]
  · obtain ⟨t, ht1, ht2⟩ := (((h0 y hy).filter_mono atBot_le_cocompact).and
      (eventually_lt_atBot (-R))).exists
    rw [hR y hy z t (.inr ⟨lt_neg.1 h1, by simpa using ht2⟩), ht1, norm_zero]

/-- **The limits of the moved sums of transports** do not come close to zero, if the connection is
flat near the ends. -/
theorem exists_le_norm_transportSum
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0) :
    ∃ c > 0, ∃ R, ∀ z : ℂ, R < |z.re| → ∀ y, ρ y = 1 →
      c ≤ ‖transportSum q γ w (fun i x => A i (μ z x)) y‖ := by
  obtain ⟨R, hR0, hR⟩ := h.exists_norm_transportSum_eq hw ht hA he hflat
  let g : ℂ → M → ℍ[ℝ] := fun z => transportSum q γ w fun i x => A i (μ z x)
  have hg : ∀ z, Continuous (g z) := fun z =>
    ((h.contMDiff_transportSum hw hA).comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have h1 : R < (((R + 1 : ℝ) : ℂ)).re := by simp
  have h2 : (((-(R + 1) : ℝ) : ℂ)).re < -R := by simp
  have hmin : ∀ y, ρ y = 1 → 0 < min ‖g (R + 1 : ℝ) y‖ ‖g (-(R + 1) : ℝ) y‖ := fun y hy => by
    refine lt_min ?_ ?_
    · obtain ⟨t, ht1, ht2⟩ := (((hne y hy).filter_mono atTop_le_cocompact).and
        (eventually_gt_atTop R)).exists
      exact (norm_pos_iff.2 ht1).trans_eq (hR y hy t _ (.inl ⟨by simpa using ht2, h1⟩))
    · obtain ⟨t, ht1, ht2⟩ := (((hne y hy).filter_mono atBot_le_cocompact).and
        (eventually_lt_atBot (-R))).exists
      exact (norm_pos_iff.2 ht1).trans_eq (hR y hy t _ (.inr ⟨by simpa using ht2, h2⟩))
  obtain ⟨c, hc, hcle⟩ := h.isCompact_place.exists_forall_le'
    ((hg (R + 1 : ℝ)).norm.min (hg (-(R + 1) : ℝ)).norm).continuousOn hmin
  refine ⟨c, hc, R, fun z hz y hy => ?_⟩
  rcases lt_abs.1 hz with h3 | h3
  · exact ((hcle y hy).trans (min_le_left _ _)).trans_eq (hR y hy _ z (.inl ⟨h1, h3⟩))
  · exact ((hcle y hy).trans (min_le_right _ _)).trans_eq (hR y hy _ z (.inr ⟨h2, lt_neg.1 h3⟩))

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] he in
/-- Near the ends the sums of transports of the translates are close to those of the limits. -/
theorem exists_norm_transportSum_sub_lt_const {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z : ℂ, R < |z.re| → ∀ y, ρ y = 1 → ‖transportSum q γ w (fun i x => B i (μ z x)) y -
      transportSum q γ w (fun i x => A i (μ z x)) y‖ < ε := by
  obtain ⟨K, hK, -, hKγ⟩ := h.exists_isCompact_paths hw
  obtain ⟨C, hC, hCle⟩ := hw.exists_norm_transportSum_sub_le (q := q) ht.norm_eq_one
    h.isCompact_place
  have hε' : 0 < ε / (C + 1) := by positivity
  obtain ⟨R, hR⟩ := h.exists_forall_move hK (P := fun x => ∀ i, ‖B i x - A i x‖ ≤ ε / (C + 1))
    (eventually_all.2 fun i => (hlim i).norm.eventually_le_const (by simpa using hε'))
  refine ⟨R, fun z hz y hy => (hCle _ _ (fun i => (h.isConnection_comp hB z i).1.continuous)
    (fun i => (h.isConnection_comp hB z i).2.1) (fun i => (h.isConnection_comp hA z i).1.continuous)
    (fun i => (h.isConnection_comp hA z i).2.1) _ hε'.le (fun k y hy s hs i =>
      hR z hz _ (hKγ y hy.1 k hy.2 s hs) i) y hy).trans_lt ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- Near the ends the moved sum of transports is close to that of the limits. -/
theorem exists_norm_transportSum_sub_lt {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0))
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0) :
    ∃ R, ∀ z : ℂ, R < |z.re| → ∀ y, ρ y = 1 →
      ‖transportSum q γ w (fun i x => B i (μ z x)) y -
        transportSum q γ w (fun i x => A i (μ z x)) y‖ <
          ‖transportSum q γ w (fun i x => A i (μ z x)) y‖ := by
  obtain ⟨c, hc, R, hR⟩ := h.exists_le_norm_transportSum hw ht hA he hflat hne
  obtain ⟨R', hR'⟩ := h.exists_norm_transportSum_sub_lt_const hw ht hA hB hlim hc
  exact ⟨max R R', fun z hz y hy => (hR' z ((le_max_right _ _).trans_lt hz) y hy).trans_le
    (hR z ((le_max_left _ _).trans_lt hz) y hy)⟩

end IsPlaneMotion

end FurtherProofs.PropertyP
