/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Derivatives
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The nearest point on a compact submanifold

Near a compact submanifold of an inner product space the nearest point on it depends continuously on
the point, and the difference is orthogonal to the tangent space.

## Main definitions

* `KTheory.SmoothMaps.IsNormal`: the normal vectors of a submanifold.

## Main results

* `KTheory.SmoothMaps.exists_nearestPoint`: the projection to the nearest point.
-/

open Filter Function Topology Metric Manifold Set
open scoped ContDiff RealInnerProductSpace

namespace KTheory.SmoothMaps

variable {m : ℕ} {X F : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {j : X → F}

/-- At a nearest point of a submanifold the difference is orthogonal to the tangent space. -/
theorem inner_mvfderiv_eq_zero {x : X} (hj : MDifferentiableAt (𝓡 m) 𝓘(ℝ, F) j x) {w : F}
    (h : ∀ y, ‖w - j x‖ ≤ ‖w - j y‖) (ξ : TangentSpace (𝓡 m) x) :
    ⟪mvfderiv (𝓡 m) j x ξ, w - j x⟫ = 0 := by
  have hd := (mdifferentiableAt_iff _ _).1 hj |>.2
  have hx : writtenInExtChartAt (𝓡 m) 𝓘(ℝ, F) x j (extChartAt (𝓡 m) x x) = j x := by
    simp [writtenInExtChartAt, chartAt_self_eq]
  have h0 (p) : ∃ y, writtenInExtChartAt (𝓡 m) 𝓘(ℝ, F) x j p = j y := ⟨_, rfl⟩
  rw [hj.mvfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, ← hx, real_inner_comm]
  rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  generalize writtenInExtChartAt (𝓡 m) 𝓘(ℝ, F) x j = g at *
  have h1 : IsLocalMin (fun p => ‖w - g p‖ ^ 2) (extChartAt (𝓡 m) x x) :=
    Eventually.of_forall fun p => by
      obtain ⟨y, hy⟩ := h0 p
      beta_reduce
      rw [hx, hy]
      gcongr
      exact h y
  have h2 : 2 • ⟪w - g (extChartAt (𝓡 m) x x), -fderiv ℝ g (extChartAt (𝓡 m) x x) ξ⟫ = 0 :=
    DFunLike.congr_fun
      (((hd.hasFDerivAt.const_sub w).norm_sq).fderiv.symm.trans h1.fderiv_eq_zero) ξ
  rw [inner_neg_right, smul_neg, neg_eq_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The differences of the values of an embedding of a compact manifold are up to an error of second
order values of the derivative. -/
theorem exists_forall_exists_mfderiv_sq [IsManifold (𝓡 m) ∞ X] [CompactSpace X]
    (hj : ContMDiff (𝓡 m) 𝓘(ℝ, F) 2 j)
    (hi : Injective j) (hd : ∀ x, Injective (mvfderiv (𝓡 m) j x)) :
    ∃ C > 0, ∀ p : X × X, ∃ ξ : TangentSpace (𝓡 m) p.2,
      ‖j p.1 - j p.2 - mvfderiv (𝓡 m) j p.2 ξ‖ ≤ C * ‖j p.1 - j p.2‖ ^ 2 := by
  have key := isCompact_univ.induction_on (s := (univ : Set (X × X)))
    (p := fun s => ∃ C > 0, ∀ p ∈ s, ∃ ξ : TangentSpace (𝓡 m) p.2,
      ‖j p.1 - j p.2 - mvfderiv (𝓡 m) j p.2 ξ‖ ≤ C * ‖j p.1 - j p.2‖ ^ 2)
    ⟨1, one_pos, fun p hp => hp.elim⟩
    (fun s t hst ⟨C, h0, hC⟩ => ⟨C, h0, fun p hp => hC p (hst hp)⟩)
    (fun s t ⟨C, h0, hC⟩ ⟨D, _, hD⟩ => ⟨max C D, lt_max_of_lt_left h0, fun p hp => hp.elim
      (fun hp => (hC p hp).imp fun ξ hξ => hξ.trans (by gcongr; exact le_max_left _ _))
      (fun hp => (hD p hp).imp fun ξ hξ => hξ.trans (by gcongr; exact le_max_right _ _))⟩)
    fun p _ => ?_
  · exact key.imp fun C hC => ⟨hC.1, fun p => hC.2 p trivial⟩
  rw [nhdsWithin_univ]
  obtain ⟨x, y⟩ := p
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨C, hC⟩ := exists_eventually_exists_mfderiv_sq (hj x) (hd x)
    refine ⟨_, hC, max C 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
    exact Exists.imp (fun ξ hξ => hξ.trans (by gcongr; exact le_max_left _ _)) hp
  · have h0 : 0 < ‖j x - j y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxy (hi h))
    have hc : Continuous fun p : X × X => ‖j p.1 - j p.2‖ :=
      ((hj.continuous.comp continuous_fst).sub (hj.continuous.comp continuous_snd)).norm
    refine ⟨_, hc.continuousAt.eventually (lt_mem_nhds (half_lt_self h0)), 2 / ‖j x - j y‖,
      by positivity, fun p hp => ⟨0, ?_⟩⟩
    have hp' : ‖j x - j y‖ / 2 < ‖j p.1 - j p.2‖ := hp
    rw [map_zero, sub_zero, div_mul_eq_mul_div, le_div_iff₀ h0]
    nlinarith [norm_nonneg (j p.1 - j p.2)]

variable (m j) in
/-- A vector is **normal** to a submanifold at a point when it is orthogonal to the tangent space.
-/
def IsNormal (x : X) (v : F) : Prop :=
  ∀ ξ : TangentSpace (𝓡 m) x, ⟪mvfderiv (𝓡 m) j x ξ, v⟫ = 0

/-- A vector is in at most one way the sum of a tangent vector and a normal vector. -/
theorem IsNormal.eq_of_add_eq {x : X} {v w : F} (hv : IsNormal m j x v) (hw : IsNormal m j x w)
    (hx : Injective (mvfderiv (𝓡 m) j x)) {ξ η : TangentSpace (𝓡 m) x}
    (h : mvfderiv (𝓡 m) j x ξ + v = mvfderiv (𝓡 m) j x η + w) : ξ = η ∧ v = w := by
  have h1 : mvfderiv (𝓡 m) j x (ξ - η) = w - v := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))
  have h2 : mvfderiv (𝓡 m) j x (ξ - η) = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    nth_rw 2 [h1]
    rw [inner_sub_right, hw, hv, sub_zero]
  have h3 : ξ = η := sub_eq_zero.1 (hx (h2.trans (map_zero _).symm))
  exact ⟨h3, add_left_cancel (h.trans (by rw [h3]))⟩

/-- The end points of short normal vectors to a compact submanifold determine their initial points.
-/
theorem exists_forall_eq_of_isNormal [IsManifold (𝓡 m) ∞ X] [CompactSpace X]
    (hj : ContMDiff (𝓡 m) 𝓘(ℝ, F) 2 j) (hi : Injective j)
    (hd : ∀ x, Injective (mvfderiv (𝓡 m) j x)) :
    ∃ ε > 0, ∀ x y v w, ‖v‖ < ε → ‖w‖ < ε → IsNormal m j x v → IsNormal m j y w →
      j x + v = j y + w → x = y := by
  obtain ⟨C, hC, h⟩ := exists_forall_exists_mfderiv_sq hj hi hd
  refine ⟨1 / (2 * C), by positivity, fun x y v w hv hw hxv hyw he => hi ?_⟩
  have key (x y : X) (w : F) (hyw : IsNormal m j y w) :
      |⟪j x - j y, w⟫| ≤ C * ‖j x - j y‖ ^ 2 * ‖w‖ := by
    obtain ⟨ξ, hξ⟩ := h (x, y)
    have h1 : ⟪j x - j y, w⟫ = ⟪j x - j y - mvfderiv (𝓡 m) j y ξ, w⟫ := by
      rw [inner_sub_left (j x - j y), hyw ξ, sub_zero]
    rw [h1]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)
  by_contra hne
  have h0 : 0 < ‖j x - j y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have h1 : ‖j x - j y‖ ^ 2 = ⟪j x - j y, w⟫ + ⟪j y - j x, v⟫ := by
    have h2 : j x - j y = w - v := by
      rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    rw [← real_inner_self_eq_norm_sq, ← neg_sub (j x) (j y), inner_neg_left, ← sub_eq_add_neg,
      ← inner_sub_right, ← h2]
  have h2 := (le_abs_self _).trans (key x y w hyw)
  have h3 := (le_abs_self _).trans (key y x v hxv)
  rw [norm_sub_rev (j y)] at h3
  have h4 : C * ‖j x - j y‖ ^ 2 * ‖w‖ < ‖j x - j y‖ ^ 2 / 2 := by
    calc _ < C * ‖j x - j y‖ ^ 2 * (1 / (2 * C)) := by gcongr
      _ = _ := by field_simp
  have h5 : C * ‖j x - j y‖ ^ 2 * ‖v‖ < ‖j x - j y‖ ^ 2 / 2 := by
    calc _ < C * ‖j x - j y‖ ^ 2 * (1 / (2 * C)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **The nearest point** on a compact submanifold. -/
theorem exists_nearestPoint [IsManifold (𝓡 m) ∞ X] [CompactSpace X] [Nonempty X]
    (hj : ContMDiff (𝓡 m) 𝓘(ℝ, F) 2 j) (hi : Injective j)
    (hd : ∀ x, Injective (mvfderiv (𝓡 m) j x)) :
    ∃ ε > 0, ∃ π : F → X, (∀ w, IsNormal m j (π w) (w - j (π w))) ∧
      (∀ x v, ‖v‖ < ε → IsNormal m j x v → π (j x + v) = x) ∧
      ContinuousOn π {w | ‖w - j (π w)‖ < ε} ∧ IsOpen {w | ‖w - j (π w)‖ < ε} := by
  obtain ⟨ε, hε, h⟩ := exists_forall_eq_of_isNormal hj hi hd
  have hmin (w : F) : ∃ x, ∀ y, ‖w - j x‖ ≤ ‖w - j y‖ := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X))
      (continuous_const.sub hj.continuous).norm.continuousOn (f := fun x => ‖w - j x‖)
    exact ⟨x, fun y => hx (mem_univ y)⟩
  choose π hπ using hmin
  have hn (w : F) : IsNormal m j (π w) (w - j (π w)) := fun ξ =>
    inner_mvfderiv_eq_zero (hj.mdifferentiableAt two_ne_zero) (hπ w) ξ
  have hu (x v) (hv : ‖v‖ < ε) (hx : IsNormal m j x v) : π (j x + v) = x := by
    refine (h _ _ (j x + v - j (π (j x + v))) v ((hπ _ x).trans_lt (by simpa using hv)) hv (hn _)
      hx (by abel))
  have hl (w w' : F) : ‖w' - j (π w')‖ ≤ ‖w - j (π w)‖ + ‖w' - w‖ :=
    (hπ w' (π w)).trans (by
      rw [add_comm]
      exact (congrArg norm (by abel)).trans_le (norm_add_le (w' - w) (w - j (π w))))
  refine ⟨ε, hε, π, hn, hu, fun w hw => ContinuousAt.continuousWithinAt ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hVU, hV, hwV⟩ := mem_nhds_iff.1 hU
    have hK : IsCompact Vᶜ := hV.isClosed_compl.isCompact
    rcases (Vᶜ).eq_empty_or_nonempty with h0 | h0
    · exact mem_of_superset univ_mem fun w' _ => hVU (not_not.1 (eq_empty_iff_forall_notMem.1 h0 _))
    obtain ⟨y, hy, hy'⟩ := hK.exists_isMinOn h0 (f := fun x => ‖w - j x‖)
      (continuous_const.sub hj.continuous).norm.continuousOn
    have hlt : ‖w - j (π w)‖ < ‖w - j y‖ := by
      refine (hπ w y).lt_of_ne fun he => hy ?_
      have h1 := hu y (w - j y) (he ▸ hw) fun ξ =>
        inner_mvfderiv_eq_zero (hj.mdifferentiableAt two_ne_zero) (fun z => he ▸ hπ w z) ξ
      rw [add_sub_cancel] at h1
      exact h1 ▸ hwV
    refine mem_map.2 (mem_of_superset (ball_mem_nhds w (half_pos (sub_pos.2 hlt)))
      fun w' hw' => hVU ?_)
    by_contra hc
    have h1 : ‖w - j y‖ ≤ ‖w - j (π w')‖ := hy' hc
    have h2 : ‖w - j (π w')‖ ≤ ‖w' - j (π w')‖ + ‖w' - w‖ := by
      rw [norm_sub_rev w' w, add_comm]
      exact (congrArg norm (by abel)).trans_le (norm_add_le (w - w') (w' - j (π w')))
    rw [mem_ball_iff_norm] at hw'
    linarith [hl w w']
  · refine Metric.isOpen_iff.2 fun w hw => ⟨ε - ‖w - j (π w)‖, sub_pos.2 hw, fun w' hw' => ?_⟩
    rw [mem_ball_iff_norm] at hw'
    exact (hl w w').trans_lt (by linarith)

end KTheory.SmoothMaps
