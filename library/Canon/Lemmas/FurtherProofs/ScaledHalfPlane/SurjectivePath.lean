/-
Paths of Fredholm operators that become onto after a change in a space of operators.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SurjectiveChange
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Changes that make a path of operators onto

The operators of index `m` that are not onto have the codimension `m + 1`.  So for a positive index
a path avoids them after a small change.  The change may be taken in a given space of operators if
for each element of a kernel the values of these operators are not contained in a proper closed
subspace that contains the range.

## Main definition

* `ScaledHalfPlane.IsOntoUpTo r D`: some `r` vectors and the range of `D` span the target.

## Main results

* `ScaledHalfPlane.exists_forall_surjective_add`: the change along a segment of operators.
* `ScaledHalfPlane.exists_common_add`: operators that are onto are joined by such operators.
-/

open Filter Topology Module
open ContinuousLinearMap (IsFredholm)
open scoped NNReal ENNReal

noncomputable section

namespace ScaledHalfPlane

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Some `r` vectors and the range of `D` span the target. -/
def IsOntoUpTo (r : ℕ) (D : E →L[ℝ] F) : Prop :=
  ∃ φ : (Fin r → ℝ) →L[ℝ] F, Function.Surjective (D.coprod φ)

theorem isOntoUpTo_zero {D : E →L[ℝ] F} (h : IsOntoUpTo 0 D) : Function.Surjective D := fun y => by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨⟨x, a⟩, hx⟩ := hφ y
  refine ⟨x, ?_⟩
  rw [← hx, Subsingleton.elim a 0, ContinuousLinearMap.coprod_apply, map_zero, add_zero]

/-- If a combination of the added vectors is in the range, one of them is not needed. -/
theorem IsOntoUpTo.of_eq_zero {r : ℕ} {D : E →L[ℝ] F} {φ : (Fin (r + 1) → ℝ) →L[ℝ] F}
    (h : Function.Surjective (D.coprod φ)) {x : E} {a : Fin (r + 1) → ℝ} (ha : a ≠ 0)
    (hx : D x + φ a = 0) : IsOntoUpTo r D := by
  obtain ⟨V, hV⟩ := (ℝ ∙ a).exists_isCompl
  have hd : finrank ℝ (Fin r → ℝ) = finrank ℝ V := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hV
    rw [finrank_span_singleton ha, finrank_fin_fun] at h1
    rw [finrank_fin_fun]
    omega
  let e : (Fin r → ℝ) ≃L[ℝ] V := .ofFinrankEq hd
  refine ⟨φ.comp (V.subtypeL.comp e.toContinuousLinearMap), fun y => ?_⟩
  obtain ⟨⟨x', a'⟩, hy⟩ := h y
  obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.1 (hV.sup_eq_top ▸ Submodule.mem_top (x := a'))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  refine ⟨(x' - c • x, e.symm ⟨v, hv⟩), ?_⟩
  have h2 : φ a = -D x := (neg_eq_of_add_eq_zero_right hx).symm
  rw [← hy]
  simp [h2, sub_eq_add_neg, add_assoc, add_comm]

variable [CompleteSpace E] [CompleteSpace F]

/-- Operators near one that is onto are onto, with a common bound. -/
theorem exists_eventually_exists_preimage {u : E →L[ℝ] F} (hu : Function.Surjective u) :
    ∃ C > 0, ∀ᶠ v : E →L[ℝ] F in 𝓝 u, ∀ y, ∃ x, v x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨s, hs⟩ := u.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 hu)
  have hs' : (0 : ℝ) < s.nnnorm := hs
  refine ⟨2 * s.nnnorm, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u (half_pos (inv_pos.2 hs'))] with v hv y
  rw [mem_ball_iff_norm] at hv
  have happ : ApproximatesLinearOn v u Set.univ ‖v - u‖₊ := fun x _ y _ => by
    rw [← map_sub, ← sub_apply]
    exact (v - u).le_opNorm _
  have hc : (s.nnnorm : ℝ)⁻¹ / 2 ≤ (s.nnnorm : ℝ)⁻¹ - ‖v - u‖ := by linarith
  have hc' : 0 < (s.nnnorm : ℝ)⁻¹ / 2 := half_pos (inv_pos.2 hs')
  obtain ⟨x, hx, hxy⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse s (b := 0)
    (ε := 2 * s.nnnorm * ‖y‖) (by positivity) (Set.subset_univ _) (a := y) (by
      rw [map_zero, mem_closedBall_zero_iff]
      calc ‖y‖ = (s.nnnorm : ℝ)⁻¹ / 2 * (2 * s.nnnorm * ‖y‖) := by field_simp
        _ ≤ _ := by gcongr; exact hc)
  exact ⟨x, hxy, by simpa using hx⟩

/-- Two operators near `D` that are not onto up to `r` dimensions, as `D` itself, and that differ by
a multiple of `M` and a combination of two operators `Q i` that are independent on the kernel of
`D`: the multiple bounds the combination. -/
theorem exists_norm_le_of_not_isOntoUpTo {r : ℕ} {D : E →L[ℝ] F}
    {φ : (Fin (r + 1) → ℝ) →L[ℝ] F} (hφ : Function.Surjective (D.coprod φ)) {Λ : F →L[ℝ] ℝ}
    (hΛ : ∀ x, Λ (D x) = 0) {k : Fin 2 → E} (hk : ∀ j, D (k j) = 0) {Q : Fin 2 → E →L[ℝ] F}
    (hQ : ∀ i j, Λ (Q i (k j)) = if i = j then 1 else 0) (M : E →L[ℝ] F) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ D' D'' : E →L[ℝ] F, ‖D' - D‖ < δ → ‖D'' - D‖ < δ →
      ¬ IsOntoUpTo r D' → ¬ IsOntoUpTo r D'' → ∀ (τ : ℝ) (w : Fin 2 → ℝ),
        D'' - D' = τ • M + ∑ i, w i • Q i → ‖w‖ ≤ C * |τ| := by
  obtain ⟨C, hC, h1⟩ := exists_eventually_exists_preimage hφ
  have hc : Continuous fun A : E →L[ℝ] F => A.coprod φ := by fun_prop
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto D).eventually h1)
  set K : ℝ := ‖k 0‖ + ‖k 1‖ + 1 with hK
  set q : ℝ := ‖Q 0‖ + ‖Q 1‖ + 1 with hq
  set L : ℝ := ‖Λ‖ + 1 with hL
  have hKp : 0 < K := by positivity
  have hqp : 0 < q := by positivity
  have hLp : 0 < L := by positivity
  have hkK (j) : ‖k j‖ ≤ K := by
    fin_cases j <;> simp [hK] <;> linarith [norm_nonneg (k 0), norm_nonneg (k 1)]
  have hQq (i) : ‖Q i‖ ≤ q := by
    fin_cases i <;> simp [hq] <;> linarith [norm_nonneg (Q 0), norm_nonneg (Q 1)]
  set ε : ℝ := min δ₁ (min C⁻¹ (12 * L * q * C * K)⁻¹) with hε
  have hεp : 0 < ε := by positivity
  have hεC : ε * C ≤ 1 := by
    calc ε * C ≤ C⁻¹ * C := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = 1 := inv_mul_cancel₀ hC.ne'
  have hε' : 3 * L * q * C * K * ε ≤ 1 / 4 := by
    calc 3 * L * q * C * K * ε ≤ 3 * L * q * C * K * (12 * L * q * C * K)⁻¹ := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 / 4 := by field_simp; norm_num
  refine ⟨ε, hεp, (2 * (4 * L * K * ‖M‖)).toNNReal, fun D' D'' hD' hD'' hb' hb'' τ w hw => ?_⟩
  have hΛL (y : F) : |Λ y| ≤ L * ‖y‖ := (Λ.le_opNorm y).trans (by gcongr; simp [hL])
  have hp' := h2 (mem_ball_iff_norm.2 (hD'.trans_le (min_le_left _ _)))
  have hp'' := h2 (mem_ball_iff_norm.2 (hD''.trans_le (min_le_left _ _)))
  -- elements of the kernel of the second operator
  have h3 (j) : ∃ x, D'' x = 0 ∧ ‖x - k j‖ ≤ ε * C * K := by
    obtain ⟨⟨u, a⟩, hu, hu'⟩ := hp'' (-D'' (k j))
    have h4 : D'' (k j + u) + φ a = 0 := by
      rw [map_add, add_assoc]
      exact (congrArg (D'' (k j) + ·) hu).trans (add_neg_cancel _)
    have h5 : a = 0 := by
      by_contra ha
      exact hb'' (.of_eq_zero (fun y => ⟨_, (hp'' y).choose_spec.1⟩) ha h4)
    refine ⟨k j + u, by simpa [h5] using h4, ?_⟩
    have h6 : -D'' (k j) = -(D'' - D) (k j) := by simp [hk]
    calc ‖k j + u - k j‖ ≤ ‖(u, a)‖ := by rw [add_sub_cancel_left]; exact norm_fst_le (u, a)
      _ ≤ C * ‖-D'' (k j)‖ := hu'
      _ ≤ C * (ε * K) := by
        rw [h6, norm_neg]
        gcongr
        exact ((D'' - D).le_opNorm _).trans (mul_le_mul hD''.le (hkK j) (norm_nonneg _) hεp.le)
      _ = ε * C * K := by ring
  choose x hx hxk using h3
  have hxK (j) : ‖x j‖ ≤ 2 * K := by
    calc ‖x j‖ = ‖(x j - k j) + k j‖ := by rw [sub_add_cancel]
      _ ≤ ε * C * K + K := (norm_add_le _ _).trans (add_le_add (hxk j) (hkK j))
      _ ≤ 1 * K + K := by gcongr
      _ = 2 * K := by ring
  -- the part outside of the range of the first operator
  have h4 (j) (A : E →L[ℝ] F) : ∃ v a, D' v + φ a = A (x j) ∧
      |Λ (φ a) - Λ (A (x j))| ≤ L * ε * C * (‖A‖ * (2 * K)) := by
    obtain ⟨⟨v, a⟩, hv, hv'⟩ := hp' (A (x j))
    refine ⟨v, a, hv, ?_⟩
    have h5 : Λ (φ a) - Λ (A (x j)) = -Λ ((D' - D) v) := by
      rw [← hv]
      simp [hΛ]
    rw [h5, abs_neg]
    calc |Λ ((D' - D) v)| ≤ L * (ε * (C * (‖A‖ * (2 * K)))) := by
          refine (hΛL _).trans (mul_le_mul_of_nonneg_left ?_ hLp.le)
          refine ((D' - D).le_opNorm _).trans (mul_le_mul hD'.le ?_ (norm_nonneg _) hεp.le)
          refine (norm_fst_le (v, a)).trans (hv'.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
          exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hxK j) (norm_nonneg _))
      _ = _ := by ring
  choose v a hva hΛa using h4
  have h5 (j) : τ * Λ (φ (a j M)) + ∑ i, w i * Λ (φ (a j (Q i))) = 0 := by
    have h6 : D' (x j + (τ • v j M + ∑ i, w i • v j (Q i))) +
        φ (τ • a j M + ∑ i, w i • a j (Q i)) = 0 := by
      have h7 : (D'' - D') (x j) = τ • M (x j) + ∑ i, w i • Q i (x j) := by
        rw [hw]
        simp
      rw [sub_apply, hx, zero_sub, Fin.sum_univ_two, ← hva j M, ← hva j (Q 0), ← hva j (Q 1)] at h7
      simp only [map_add, map_smul, Fin.sum_univ_two]
      rw [neg_eq_iff_eq_neg.1 h7]
      module
    have h8 : τ • a j M + ∑ i, w i • a j (Q i) = 0 := by
      by_contra ha
      exact hb' (.of_eq_zero (fun y => ⟨_, (hp' y).choose_spec.1⟩) ha h6)
    simpa using congrArg (fun b => Λ (φ b)) h8
  have h6 (j) : |Λ (φ (a j M))| ≤ 4 * L * K * ‖M‖ := by
    have h7 : |Λ (M (x j))| ≤ L * (‖M‖ * (2 * K)) := (hΛL _).trans
      (mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hxK j) (norm_nonneg _))) hLp.le)
    calc |Λ (φ (a j M))| ≤ |Λ (φ (a j M)) - Λ (M (x j))| + |Λ (M (x j))| := by
          simpa using abs_add_le (Λ (φ (a j M)) - Λ (M (x j))) (Λ (M (x j)))
      _ ≤ L * (ε * C) * (‖M‖ * (2 * K)) + L * (‖M‖ * (2 * K)) :=
        add_le_add ((hΛa j M).trans_eq (by ring)) h7
      _ ≤ L * 1 * (‖M‖ * (2 * K)) + L * (‖M‖ * (2 * K)) := by gcongr
      _ = 4 * L * K * ‖M‖ := by ring
  have h7 (i j) : |Λ (φ (a j (Q i))) - if i = j then 1 else 0| ≤ 1 / 4 := by
    have h8 : |Λ (Q i (x j)) - if i = j then 1 else 0| ≤ L * (q * (ε * C * K)) := by
      rw [← hQ, ← map_sub, ← map_sub]
      exact (hΛL _).trans (mul_le_mul_of_nonneg_left (((Q i).le_opNorm _).trans
        (mul_le_mul (hQq i) (hxk j) (norm_nonneg _) hqp.le)) hLp.le)
    calc _ ≤ |Λ (φ (a j (Q i))) - Λ (Q i (x j))| + |Λ (Q i (x j)) - if i = j then 1 else 0| :=
          abs_sub_le _ _ _
      _ ≤ L * ε * C * (q * (2 * K)) + L * (q * (ε * C * K)) :=
        add_le_add ((hΛa j (Q i)).trans (by gcongr; exact hQq i)) h8
      _ = 3 * L * q * C * K * ε := by ring
      _ ≤ 1 / 4 := hε'
  have h8 (j) : ‖w j‖ ≤ 4 * L * K * ‖M‖ * |τ| + ‖w‖ / 2 := by
    have h9 : w j = -(τ * Λ (φ (a j M))) -
        ∑ i, w i * (Λ (φ (a j (Q i))) - if i = j then 1 else 0) := by
      have := h5 j
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      linarith
    have h10 (i) : |w i * (Λ (φ (a j (Q i))) - if i = j then 1 else 0)| ≤ ‖w‖ / 4 := by
      rw [abs_mul]
      calc _ ≤ ‖w‖ * (1 / 4) := mul_le_mul (norm_le_pi_norm w i) (h7 i j) (abs_nonneg _)
            (norm_nonneg _)
        _ = ‖w‖ / 4 := by ring
    rw [h9, Fin.sum_univ_two, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h11 := abs_add_le (w 0 * (Λ (φ (a j (Q 0))) - if 0 = j then 1 else 0))
      (w 1 * (Λ (φ (a j (Q 1))) - if 1 = j then 1 else 0))
    have h12 := mul_le_mul_of_nonneg_left (h6 j) (abs_nonneg τ)
    linarith [h10 0, h10 1]
  have h9 : ‖w‖ ≤ 4 * L * K * ‖M‖ * |τ| + ‖w‖ / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 h8
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

omit [CompleteSpace E] [CompleteSpace F] in
/-- More vectors do no harm. -/
theorem IsOntoUpTo.mono {r r' : ℕ} {D : E →L[ℝ] F} (h : IsOntoUpTo r D) (hr : r ≤ r') :
    IsOntoUpTo r' D := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ, Function.Surjective p := by
    refine ⟨ContinuousLinearMap.pi fun i => .proj (Fin.castLE hr i), fun a =>
      ⟨fun i => if h : (i : ℕ) < r then a ⟨i, h⟩ else 0, funext fun i => ?_⟩⟩
    simp
  refine ⟨φ.comp p, fun y => ?_⟩
  obtain ⟨⟨x, a⟩, rfl⟩ := hφ y
  obtain ⟨b, rfl⟩ := hp a
  exact ⟨(x, b), rfl⟩

theorem isOpen_isOntoUpTo (r : ℕ) : IsOpen {D : E →L[ℝ] F | IsOntoUpTo r D} := by
  refine isOpen_iff_mem_nhds.2 fun D ⟨φ, hφ⟩ => ?_
  have hc : Continuous fun A : E →L[ℝ] F => A.coprod φ := by fun_prop
  filter_upwards [(hc.tendsto D).eventually (eventually_surjective hφ)] with A hA using ⟨φ, hA⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem exists_isOntoUpTo {D : E →L[ℝ] F} (hD : IsFredholm D) : ∃ r, IsOntoUpTo r D := by
  have hfin : FiniteDimensional ℝ (F ⧸ D.range) := hD.finite_coker
  obtain ⟨s, hs⟩ := D.range.mkQ.exists_rightInverse_of_surjective D.range.range_mkQ
  let e := (finBasis ℝ (F ⧸ D.range)).equivFun
  refine ⟨_, (s.comp e.symm.toLinearMap).toContinuousLinearMap, fun y => ?_⟩
  have h1 : D.range.mkQ (y - s (D.range.mkQ y)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs _).symm
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  refine ⟨(x, e (D.range.mkQ y)), ?_⟩
  have hx' : D x = y - s (D.range.mkQ y) := hx
  simp [hx']

omit [CompleteSpace E] [CompleteSpace F] in
/-- Operators of the given space that are independent on the kernel, up to the range. -/
theorem exists_dual_pair {D : E →L[ℝ] F} (hD : IsFredholm D) (hi : 1 ≤ D.toLinearMap.index)
    (hs : ¬ Function.Surjective D) (L : Submodule ℝ (E →L[ℝ] F))
    (h : ∀ k, D k = 0 → k ≠ 0 → ∀ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ (D x) = 0) →
      ∃ P ∈ L, ℓ (P k) ≠ 0) :
    ∃ (Λ : F →L[ℝ] ℝ) (k : Fin 2 → E) (Q : Fin 2 → E →L[ℝ] F), (∀ x, Λ (D x) = 0) ∧
      (∀ j, D (k j) = 0) ∧ (∀ i, Q i ∈ L) ∧ ∀ i j, Λ (Q i (k j)) = if i = j then 1 else 0 := by
  have : IsClosed (D.range : Set F) := hD.isClosed_range
  have := hD.finite_ker
  have hfin : FiniteDimensional ℝ (F ⧸ D.range) := hD.finite_coker
  have hnt : Nontrivial (F ⧸ D.range) :=
    Submodule.Quotient.nontrivial_iff.2 fun h0 => hs (LinearMap.range_eq_top.1 h0)
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : F ⧸ D.range →ₗ[ℝ] ℝ)
  set Λ : F →L[ℝ] ℝ := ℓ.toContinuousLinearMap.comp D.range.mkQL with hΛdef
  have hΛ (x : E) : Λ (D x) = 0 := by
    have h3 : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    exact (congrArg ℓ h3).trans (map_zero ℓ)
  have hΛ0 : Λ ≠ 0 := fun h0 => hℓ <| by
    refine LinearMap.ext fun x => ?_
    obtain ⟨f, rfl⟩ := D.range.mkQ_surjective x
    exact congrArg (fun ℓ => ℓ f) h0
  have h2 : 2 ≤ finrank ℝ D.ker := by
    have h3 : 0 < finrank ℝ (F ⧸ D.range) := finrank_pos
    rw [LinearMap.index_eq_finrank_sub] at hi
    have h4 : (1 : ℤ) ≤ finrank ℝ (F ⧸ D.range) := by exact_mod_cast h3
    have h5 : (2 : ℤ) ≤ finrank ℝ D.ker := by
      have : (1 : ℤ) ≤ finrank ℝ D.ker - finrank ℝ (F ⧸ D.range) := hi
      linarith
    exact_mod_cast h5
  obtain ⟨k, hk⟩ := exists_linearIndependent_of_le_finrank h2
  let G : L →ₗ[ℝ] Fin 2 → ℝ := LinearMap.pi fun j =>
    { toFun := fun P => Λ (P.1 (k j))
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp }
  have hG : Function.Surjective G := by
    by_contra hG
    obtain ⟨f, hf, hker⟩ := G.range.exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.2 fun h => hG (LinearMap.range_eq_top.1 h))
    set κ : D.ker := ∑ j, f (Pi.single j 1) • k j with hκ
    have h3 : κ ≠ 0 := fun h0 => hf <| by
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      exact Fintype.linearIndependent_iff.1 hk _ h0 j
    obtain ⟨P, hP, hPk⟩ := h κ κ.2 (fun h0 => h3 (Subtype.ext h0)) Λ hΛ0 hΛ
    refine hPk ?_
    have h4 : f (G ⟨P, hP⟩) = 0 := hker ⟨_, rfl⟩
    have h5 (i : Fin 2) : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 :=
      funext fun j => by simp [Pi.single_apply, eq_comm]
    rw [← h4, LinearMap.pi_apply_eq_sum_univ f]
    simp [G, hκ, h5, mul_comm]
  choose Q hQ using fun i : Fin 2 => hG (Pi.single i 1)
  refine ⟨Λ, fun j => k j, fun i => Q i, hΛ, fun j => (k j).2, fun i => (Q i).2, fun i j => ?_⟩
  rw [← show G (Q i) j = Λ ((Q i).1 (k j)) from rfl, hQ, Pi.single_apply]
  simp [eq_comm]

/-- Near an operator that is not onto, a small change makes a short segment of operators onto up to
one dimension less. -/
theorem exists_forall_isOntoUpTo {r : ℕ} {D M : E →L[ℝ] F} (h0 : IsOntoUpTo (r + 1) D)
    (hD : IsFredholm D) (hi : 1 ≤ D.toLinearMap.index) (L : Submodule ℝ (E →L[ℝ] F))
    (h : ∀ k, D k = 0 → k ≠ 0 → ∀ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ (D x) = 0) →
      ∃ P ∈ L, ℓ (P k) ≠ 0) :
    ∃ δ > 0, ∀ P₁ : E →L[ℝ] F, ‖P₁‖ < δ → ∀ η > 0, ∃ P₂ ∈ L, ‖P₂‖ < η ∧
      ∀ τ : ℝ, |τ| ≤ δ → IsOntoUpTo r (D + τ • M + P₁ + P₂) := by
  by_cases hr : IsOntoUpTo r D
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (isOpen_isOntoUpTo r) D hr
    have hM : 0 < ‖M‖ + 2 := by positivity
    refine ⟨δ / (‖M‖ + 2), by positivity, fun P₁ hP₁ η hη =>
      ⟨0, L.zero_mem, by simpa, fun τ hτ => ?_⟩⟩
    refine h1 (mem_ball_iff_norm.2 ?_)
    have h2 : D + τ • M + P₁ + 0 - D = τ • M + P₁ := by abel
    rw [h2]
    calc ‖τ • M + P₁‖ ≤ |τ| * ‖M‖ + ‖P₁‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ < δ / (‖M‖ + 2) * ‖M‖ + δ / (‖M‖ + 2) * 2 := by
        refine add_lt_add_of_le_of_lt (by gcongr) (hP₁.trans_le ?_)
        nlinarith [div_pos hδ hM]
      _ = δ := by field_simp
  obtain ⟨Λ, k, Q, hΛ, hk, hQL, hQ⟩ := exists_dual_pair hD hi (fun hs => hr ⟨0, fun y => by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(x, 0), by simp⟩⟩) L h
  obtain ⟨φ, hφ⟩ := h0
  obtain ⟨δ, hδ, C, h1⟩ := exists_norm_le_of_not_isOntoUpTo hφ hΛ hk hQ M
  set q : ℝ := ‖M‖ + ‖Q 0‖ + ‖Q 1‖ + 2 with hq
  have hqp : 0 < q := by positivity
  refine ⟨δ / q, by positivity, fun P₁ hP₁ η hη => ?_⟩
  have hnear {τ : ℝ} (hτ : |τ| ≤ δ / q) {w : Fin 2 → ℝ} (hw : ‖w‖ ≤ δ / q) :
      ‖D + τ • M + P₁ + ∑ i, w i • Q i - D‖ < δ := by
    have h2 : D + τ • M + P₁ + ∑ i, w i • Q i - D = τ • M + P₁ + (w 0 • Q 0 + w 1 • Q 1) := by
      rw [Fin.sum_univ_two]
      abel
    have h3 (i) : ‖w i • Q i‖ ≤ δ / q * ‖Q i‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm w i).trans hw) (norm_nonneg _)
    have h4 : ‖τ • M‖ ≤ δ / q * ‖M‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
    have h5 : δ / q * q = δ := by field_simp
    rw [h2]
    have h6 := norm_add_le (τ • M + P₁) (w 0 • Q 0 + w 1 • Q 1)
    have h7 := norm_add_le (τ • M) P₁
    have h8 := norm_add_le (w 0 • Q 0) (w 1 • Q 1)
    have h9 : δ / q * q = δ / q * ‖M‖ + δ / q * ‖Q 0‖ + δ / q * ‖Q 1‖ + δ / q * 2 := by
      rw [hq]
      ring
    have h10 : 0 < δ / q := by positivity
    linarith [h3 0, h3 1]
  -- the changes that leave an operator which is not onto up to `r` dimensions
  let bad (τ : ℝ) (w : Fin 2 → ℝ) : Prop :=
    |τ| ≤ δ / q ∧ ‖w‖ ≤ δ / q ∧ ¬ IsOntoUpTo r (D + τ • M + P₁ + ∑ i, w i • Q i)
  have hbad {τ τ' : ℝ} {w w' : Fin 2 → ℝ} (hw : bad τ w) (hw' : bad τ' w') :
      ‖w - w'‖ ≤ C * |τ - τ'| := by
    refine h1 _ _ (hnear hw'.1 hw'.2.1) (hnear hw.1 hw.2.1) hw'.2.2 hw.2.2 _ _ ?_
    simp only [Fin.sum_univ_two, Pi.sub_apply]
    module
  let T : Set ℝ := {τ | ∃ w, bad τ w}
  choose! f hf using fun τ (h : τ ∈ T) => h
  have hlip : LipschitzOnWith C f T := LipschitzOnWith.of_dist_le_mul fun τ hτ τ' hτ' => by
    rw [dist_eq_norm, Real.dist_eq]
    exact hbad (hf τ hτ) (hf τ' hτ')
  have hdim : dimH (f '' T) < finrank ℝ (Fin 2 → ℝ) := by
    refine (hlip.dimH_image_le.trans (dimH_mono (Set.subset_univ T))).trans_lt ?_
    rw [Real.dimH_univ, finrank_fin_fun]
    norm_num
  obtain ⟨w, hw, hw'⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_dist_lt (0 : Fin 2 → ℝ)
    (ε := min (δ / q) (η / q)) (by positivity)
  rw [dist_comm, dist_zero_right] at hw'
  refine ⟨∑ i, w i • Q i, L.sum_mem fun i _ => L.smul_mem _ (hQL i), ?_, fun τ hτ => ?_⟩
  · have h3 (i) : ‖w i • Q i‖ ≤ η / q * ‖Q i‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm w i).trans
        (hw'.le.trans (min_le_right _ _))) (norm_nonneg _)
    have h5 : η / q * q = η := by field_simp
    have h9 : η / q * q = η / q * ‖M‖ + η / q * ‖Q 0‖ + η / q * ‖Q 1‖ + η / q * 2 := by
      rw [hq]
      ring
    have h10 : 0 < η / q := by positivity
    have h11 : 0 ≤ η / q * ‖M‖ := by positivity
    rw [Fin.sum_univ_two]
    linarith [norm_add_le (w 0 • Q 0) (w 1 • Q 1), h3 0, h3 1]
  · by_contra hc
    have h3 : bad τ w := ⟨hτ, hw'.le.trans (min_le_left _ _), hc⟩
    refine hw ⟨τ, ⟨w, h3⟩, ?_⟩
    have h4 := hbad (hf τ ⟨w, h3⟩) h3
    rw [sub_self, abs_zero, mul_zero] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

/-- **A segment of operators of positive index becomes onto** after a small change in the given
space, the same one along the segment. -/
theorem exists_forall_surjective_add {D M : E →L[ℝ] F} (L : Submodule ℝ (E →L[ℝ] F))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ L, IsFredholm (D + t • M + P) ∧
      1 ≤ (D + t • M + P).toLinearMap.index)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ L, ∀ k, (D + t • M + P) k = 0 → k ≠ 0 →
      ∀ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ ((D + t • M + P) x) = 0) → ∃ Q ∈ L, ℓ (Q k) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ L, ‖P‖ < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (D + t • M + P) := by
  have hc : Continuous fun x : (E →L[ℝ] F) × ℝ => D + x.2 • M + x.1 := by fun_prop
  -- finitely many vectors suffice along the whole segment
  obtain ⟨r, hr⟩ : ∃ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsOntoUpTo r (D + t • M + 0) := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ r, ∀ t ∈ s, IsOntoUpTo r (D + t • M + 0))
      ⟨0, fun t ht => ht.elim⟩ (fun s s' hs ⟨r, hr⟩ => ⟨r, fun t ht => hr t (hs ht)⟩)
      (fun s s' ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨max r r', fun t ht => ht.elim
        (fun ht => (hr t ht).mono (le_max_left _ _)) fun ht => (hr' t ht).mono (le_max_right _ _)⟩)
      fun t ht => ?_
    obtain ⟨r, hr⟩ := exists_isOntoUpTo (hF t ht 0 L.zero_mem).1
    have h1 : Continuous fun t : ℝ => D + t • M + 0 := by fun_prop
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (h1.continuousAt.preimage_mem_nhds
      ((isOpen_isOntoUpTo r).mem_nhds hr)), r, fun t ht => ht⟩
  suffices key : ∀ r, ∀ P₀ ∈ L, (∀ t ∈ Set.Icc (0 : ℝ) 1, IsOntoUpTo r (D + t • M + P₀)) →
      ∀ ε > 0, ∃ P ∈ L, ‖P - P₀‖ < ε ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (D + t • M + P) by
    obtain ⟨P, hP, hPε, hs⟩ := key r 0 L.zero_mem hr ε hε
    exact ⟨P, hP, by simpa using hPε, hs⟩
  intro r
  induction r with
  | zero => exact fun P₀ hP₀ h1 ε hε => ⟨P₀, hP₀, by simpa, fun t ht => isOntoUpTo_zero (h1 t ht)⟩
  | succ r ih =>
    intro P₀ hP₀ h1 ε hε
    obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ P₁ ∈ L, ‖P₁ - P₀‖ < δ → ∀ η > 0, ∃ P₂ ∈ L, ‖P₂ - P₁‖ < η ∧
        ∀ᶠ A in 𝓝 P₂, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsOntoUpTo r (D + t • M + A) := by
      refine isCompact_Icc.induction_on (p := fun s => ∃ δ > 0, ∀ P₁ ∈ L, ‖P₁ - P₀‖ < δ →
        ∀ η > 0, ∃ P₂ ∈ L, ‖P₂ - P₁‖ < η ∧ ∀ᶠ A in 𝓝 P₂, ∀ t ∈ s, IsOntoUpTo r (D + t • M + A))
        ⟨1, one_pos, fun P₁ hP₁ _ η hη => ⟨P₁, hP₁, by simpa, .of_forall fun A t ht => ht.elim⟩⟩
        (fun s s' hs ⟨δ, hδ, h2⟩ => ⟨δ, hδ, fun P₁ hP₁ h3 η hη => ?_⟩) ?_ fun t₀ ht₀ => ?_
      · obtain ⟨P₂, hP₂, h4, h5⟩ := h2 P₁ hP₁ h3 η hη
        exact ⟨P₂, hP₂, h4, h5.mono fun A hA t ht => hA t (hs ht)⟩
      · rintro s s' ⟨δ, hδ, h2⟩ ⟨δ', hδ', h2'⟩
        refine ⟨min δ δ', lt_min hδ hδ', fun P₁ hP₁ h3 η hη => ?_⟩
        obtain ⟨P₂, hP₂, h4, h5⟩ := h2 P₁ hP₁ (h3.trans_le (min_le_left _ _))
          (min (η / 2) (min δ δ' - ‖P₁ - P₀‖)) (lt_min (half_pos hη) (sub_pos.2 h3))
        obtain ⟨θ, hθ, h6⟩ := Metric.eventually_nhds_iff.1 (eventually_eventually_nhds.2 h5)
        have h7 := norm_sub_le_norm_sub_add_norm_sub P₂ P₁ P₀
        have h8 := h4.trans_le (min_le_right _ _)
        obtain ⟨P₃, hP₃, h9, h10⟩ := h2' P₂ hP₂
          ((h7.trans_lt (by linarith)).trans_le (min_le_right δ δ')) (min (η / 2) θ)
          (lt_min (half_pos hη) hθ)
        refine ⟨P₃, hP₃, ?_, ?_⟩
        · have h11 := norm_sub_le_norm_sub_add_norm_sub P₃ P₂ P₁
          linarith [h4.trans_le (min_le_left _ _), h9.trans_le (min_le_left _ _)]
        · filter_upwards [h6 (mem_ball_iff_norm.2 (h9.trans_le (min_le_right _ _))), h10]
            with A hA hA' t ht
          exact ht.elim (hA t) (hA' t)
      · obtain ⟨hF₀, hi₀⟩ := hF t₀ ht₀ P₀ hP₀
        obtain ⟨δ, hδ, h2⟩ := exists_forall_isOntoUpTo (M := M) (h1 t₀ ht₀) hF₀ hi₀ L
          (h t₀ ht₀ P₀ hP₀)
        refine ⟨Metric.closedBall t₀ δ,
          mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ hδ), δ, hδ,
          fun P₁ hP₁ h3 η hη => ?_⟩
        obtain ⟨P₂, hP₂, h4, h5⟩ := h2 (P₁ - P₀) h3 η hη
        refine ⟨P₁ + P₂, L.add_mem hP₁ hP₂, by simpa, ?_⟩
        refine (isCompact_closedBall t₀ δ).eventually_forall_of_forall_eventually fun t ht => ?_
        refine (hc.tendsto _).eventually ((isOpen_isOntoUpTo r).mem_nhds ?_)
        have h6 : D + t₀ • M + P₀ + (t - t₀) • M + (P₁ - P₀) + P₂ = D + t • M + (P₁ + P₂) := by
          module
        exact h6 ▸ h5 (t - t₀) (by simpa [Real.dist_eq] using ht)
    obtain ⟨P₂, hP₂, h3, h4⟩ := h2 P₀ hP₀ (by simpa) (ε / 2) (half_pos hε)
    obtain ⟨P, hP, h5, h6⟩ := ih P₂ hP₂ h4.self_of_nhds (ε / 2) (half_pos hε)
    refine ⟨P, hP, ?_, h6⟩
    calc ‖P - P₀‖ ≤ ‖P - P₂‖ + ‖P₂ - P₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith

/-- **Two operators of positive index that are onto are joined by such operators**: one change in
the given space makes the segment between them onto, and it may be made step by step at the ends. -/
theorem exists_common_add {D M : E →L[ℝ] F} (L : Submodule ℝ (E →L[ℝ] F))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ L, IsFredholm (D + t • M + P) ∧
      1 ≤ (D + t • M + P).toLinearMap.index)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ L, ∀ k, (D + t • M + P) k = 0 → k ≠ 0 →
      ∀ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ ((D + t • M + P) x) = 0) → ∃ Q ∈ L, ℓ (Q k) ≠ 0)
    (h0 : Function.Surjective D) (h1 : Function.Surjective (D + M)) :
    ∃ P ∈ L, ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (D + t • M + P) ∧
      Function.Surjective (D + t • P) ∧ Function.Surjective (D + M + t • P) := by
  obtain ⟨ε₀, hε₀, hs₀⟩ := Metric.eventually_nhds_iff.1 (eventually_surjective h0)
  obtain ⟨ε₁, hε₁, hs₁⟩ := Metric.eventually_nhds_iff.1 (eventually_surjective h1)
  obtain ⟨P, hP, hPε, hs⟩ := exists_forall_surjective_add L hF h (lt_min hε₀ hε₁)
  have hsmall {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • P‖ < min ε₀ ε₁ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hPε
  exact ⟨P, hP, fun t ht => ⟨hs t ht,
    hs₀ (by simpa [dist_eq_norm] using (hsmall ht).trans_le (min_le_left _ _)),
    hs₁ (by simpa [dist_eq_norm] using (hsmall ht).trans_le (min_le_right _ _))⟩⟩

end ScaledHalfPlane

end
