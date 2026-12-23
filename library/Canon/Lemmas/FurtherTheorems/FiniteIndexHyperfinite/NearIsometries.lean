import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Unique

/-!
# Nearly orthogonal partial isometries

Operators `v a` of a finite von Neumann algebra whose products `star (v a) * v b` are near
`δ a b • f`, for a projection `f`, in the operator norm are near operators for which these products
are equal to `δ a b • f`.

## Main results

* `FurtherTheorems.FiniteIndex.norm_sub_le_norm_mul_self_sub`
* `FurtherTheorems.FiniteIndex.exists_partialIsometries_near`
-/

open VonNeumannAlgebra

universe u

namespace FurtherTheorems.FiniteIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A positive operator under a projection is as near to the projection as its square. -/
theorem norm_sub_le_norm_mul_self_sub {h f : H →L[ℂ] H} (hh : 0 ≤ h) (hf : IsStarProjection f)
    (hhf : h * f = h) : ‖h - f‖ ≤ ‖h * h - f‖ := by
  have hhs : star h = h := hh.isSelfAdjoint.star_eq
  have hfs : star f = f := hf.isSelfAdjoint.star_eq
  have hff : f * f = f := hf.isIdempotentElem.eq
  have hfh : f * h = h := by
    have h1 := congrArg star hhf
    rwa [star_mul, hhs, hfs] at h1
  have hks : star (h - f) = h - f := by rw [star_sub, hhs, hfs]
  have h1 : star (h * h - f) * (h * h - f) =
      (h - f) * (h - f) + (h - f) * (h * h + (h + h)) * (h - f) := by
    have hfh' : ∀ x, f * (h * x) = h * x := fun x => by rw [← mul_assoc, hfh]
    rw [star_sub, star_mul, hhs, hfs]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hhf, hfh, hff, hfh']
    abel
  have h2 : ‖h - f‖ * ‖h - f‖ ≤ ‖h * h - f‖ * ‖h * h - f‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
    refine CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _) ?_
    have h3 := star_left_conjugate_nonneg
      (add_nonneg (by simpa only [hhs] using star_mul_self_nonneg h : 0 ≤ h * h)
        (add_nonneg hh hh)) (h - f)
    rw [hks] at h3
    rw [h1, hks]
    exact le_add_of_nonneg_right h3
  exact le_of_sq_le_sq (by simpa [sq] using h2) (norm_nonneg _)

/-- An operator `w` with `star w * w` at distance less than `1` from a projection `f` with
`w * f = w` is near an operator with initial projection `f`, which inherits its left units. -/
theorem exists_partialIsometry_near (hΞ : M.IsTraceSeq Ξ) {w f : H →L[ℂ] H} (hw : w ∈ M)
    (hf : f ∈ M) (hff : IsStarProjection f) (hwf : w * f = w) (h : ‖star w * w - f‖ < 1) :
    ∃ u ∈ M, star u * u = f ∧ ‖u - w‖ ≤ ‖star w * w - f‖ ∧ ∀ y ∈ M, y * w = w → y * u = u := by
  have hfs : star f = f := hff.isSelfAdjoint.star_eq
  have hfi : f * f = f := hff.isIdempotentElem.eq
  have hfw : f * star w = star w := by rw [← hfs, ← star_mul, hwf]
  obtain ⟨u, hu, huh, huu, hwu, hul, hur⟩ := hΞ.exists_polar hw
  obtain ⟨a, ha⟩ : ∃ a, a = cfc Real.sqrt (star w * w) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ cfc_nonneg fun t _ => Real.sqrt_nonneg t
  have haa : a * a = star w * w := ha ▸ PolarAux.sqrt_mul_sqrt w
  have hwwf : star w * w * f = star w * w := by rw [mul_assoc, hwf]
  have hfww : f * (star w * w) = star w * w := by rw [← mul_assoc, hfw]
  have haf : a * f = a := by
    have h1 : star (a * f - a) * (a * f - a) = 0 := by
      rw [star_sub, star_mul, ha0.isSelfAdjoint.star_eq, hfs]
      calc (f * a - a) * (a * f - a) = f * (a * a) * f - f * (a * a) - (a * a * f - a * a) := by
            noncomm_ring
        _ = 0 := by rw [haa, hfww, hwwf, sub_self]
    exact sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 h1)
  have huf : u * f = u := hur f hf (hfww.trans hwwf.symm) hwf
  -- the initial projection
  have hg : star u * u = f := by
    have h1 : star u * u * f = star u * u := by rw [mul_assoc, huf]
    have h2 : IsStarProjection (f - star u * u) := isStarProjection_sub_of_mul_eq hff huu h1
    have h3 : w * (f - star u * u) = 0 := by rw [mul_sub, hwf, hwu, sub_self]
    have h4 : f * (f - star u * u) = f - star u * u := by
      have h5 := congrArg star h1
      rw [star_mul, hfs, huu.isSelfAdjoint.star_eq] at h5
      rw [mul_sub, hfi, h5]
    by_contra hne
    have h5 : (f - star w * w) * (f - star u * u) = f - star u * u := by
      rw [sub_mul, h4, mul_assoc, h3, mul_zero, sub_zero]
    have h6 : 0 < ‖f - star u * u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have h7 := norm_mul_le (f - star w * w) (f - star u * u)
    rw [h5, norm_sub_rev f (star w * w)] at h7
    nlinarith
  refine ⟨u, hu, hg, ?_, hul⟩
  have hu1 : ‖u‖ ≤ 1 := norm_le_one_of_star_mul_self hg hff
  calc ‖u - w‖ = ‖u * (f - a)‖ := by rw [mul_sub, huf, ha, huh]
    _ ≤ ‖a - f‖ := by
        rw [norm_sub_rev a]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu1)
    _ ≤ _ := haa ▸ norm_sub_le_norm_mul_self_sub ha0 hff haf

/-- **Nearly orthogonal partial isometries** with the same initial projection are near orthogonal
ones, in the operator norm. -/
theorem exists_partialIsometries_near (hΞ : M.IsTraceSeq Ξ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ M, IsStarProjection f → ∀ v : Fin d → H →L[ℂ] H, (∀ a, v a ∈ M) →
      (∀ a, v a * f = v a) → (∀ a b, ‖star (v a) * v b - if a = b then f else 0‖ ≤ δ) →
      ∃ V : Fin d → H →L[ℂ] H, (∀ a, V a ∈ M) ∧
        (∀ a b, star (V a) * V b = if a = b then f else 0) ∧ (∀ a, ‖V a - v a‖ ≤ ε) ∧
        ∀ p ∈ M, (∀ a, p * v a = v a) → ∀ a, p * V a = V a := by
  induction d generalizing ε with
  | zero => exact ⟨1, one_pos, fun f _ _ v _ _ _ => ⟨v, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun _ _ _ a => a.elim0⟩⟩
  | succ d ih =>
    set κ : ℝ := min (ε / 4) (1 / 4) with hκ
    have hκ0 : 0 < κ := lt_min (by linarith) (by norm_num)
    have hκ1 : κ ≤ ε / 4 := min_le_left _ _
    have hκ2 : κ ≤ 1 / 4 := min_le_right _ _
    obtain ⟨δ, hδ, hV⟩ := ih (ε := κ / (4 * (d + 1))) (by positivity)
    refine ⟨min δ (κ / (2 * (d + 1))), lt_min hδ (by positivity), fun f hf hff v hv hvf hvv => ?_⟩
    obtain ⟨V, hVM, hVo, hVn, hVl⟩ := hV f hf hff (fun a => v a.castSucc) (fun a => hv _)
      (fun a => hvf _) fun a b => by
        have h1 := hvv a.castSucc b.castSucc
        simp only [Fin.castSucc_inj] at h1
        exact h1.trans (min_le_left _ _)
    have hvδ : ∀ a b, ‖star (v a) * v b - if a = b then f else 0‖ ≤ κ / (2 * (d + 1)) := fun a b =>
      (hvv a b).trans (min_le_right _ _)
    have hδ' : κ / (2 * (d + 1)) ≤ κ :=
      div_le_self hκ0.le (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have hfs : star f = f := hff.isSelfAdjoint.star_eq
    have hfi : f * f = f := hff.isIdempotentElem.eq
    -- the last operator, without its part in the ranges of the others
    obtain ⟨x, hx⟩ : ∃ x, x = v (Fin.last d) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = ∑ a, V a * star (V a) := ⟨_, rfl⟩
    have hVf : ∀ a, V a * f = V a := fun a =>
      mul_eq_self_of_star_mul_self ((hVo a a).trans (if_pos rfl)) hff
    have hPV : ∀ a, P * V a = V a := fun a => by
      rw [hP, Finset.sum_mul, Finset.sum_eq_single a]
      · rw [mul_assoc, hVo, if_pos rfl, hVf]
      · exact fun b _ hb => by rw [mul_assoc, hVo, if_neg hb, mul_zero]
      · exact fun h => absurd (Finset.mem_univ a) h
    have hPs : star P = P := by
      rw [hP, star_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [star_mul, star_star]
    have hPP : P * P = P := by
      calc P * P = ∑ a, P * V a * star (V a) := by
            conv_lhs => rw [hP, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [← hP, mul_assoc]
        _ = P := by rw [hP]; exact Finset.sum_congr rfl fun a _ => by rw [← hP, hPV]
    have hPM : P ∈ M := hP ▸ sum_mem fun a _ => mul_mem (hVM a) (star_mem (hVM a))
    have hxM : x ∈ M := hx ▸ hv _
    have hxx : ‖star x * x - f‖ ≤ κ := by
      have h1 := hvδ (Fin.last d) (Fin.last d)
      rw [if_pos rfl, ← hx] at h1
      exact h1.trans hδ'
    have hx2 : ‖x‖ ≤ 2 := by
      have h1 : ‖x‖ * ‖x‖ ≤ 2 := by
        rw [← CStarRing.norm_star_mul_self]
        calc ‖star x * x‖ = ‖(star x * x - f) + f‖ := by rw [sub_add_cancel]
          _ ≤ κ + 1 := (norm_add_le _ _).trans (add_le_add hxx hff.norm_le)
          _ ≤ 2 := by linarith
      nlinarith [norm_nonneg x]
    have hPx : ‖P * x‖ ≤ κ := by
      have h1 : ∀ a, ‖V a * (star (V a) * x)‖ ≤ κ / (d + 1) := fun a => by
        have h2 : ‖V a‖ ≤ 1 := norm_le_one_of_star_mul_self ((hVo a a).trans (if_pos rfl)) hff
        have h3 : ‖star (v a.castSucc) * x‖ ≤ κ / (2 * (d + 1)) := by
          have h4 := hvδ a.castSucc (Fin.last d)
          rwa [if_neg (Fin.castSucc_lt_last a).ne, sub_zero, ← hx] at h4
        have h5 : ‖star (V a - v a.castSucc) * x‖ ≤ κ / (2 * (d + 1)) := by
          refine (norm_mul_le _ _).trans ?_
          rw [norm_star]
          calc ‖V a - v a.castSucc‖ * ‖x‖ ≤ κ / (4 * (d + 1)) * 2 :=
                mul_le_mul (hVn a) hx2 (norm_nonneg _) (by positivity)
            _ = κ / (2 * (d + 1)) := by field_simp; ring
        calc ‖V a * (star (V a) * x)‖ ≤ 1 * ‖star (V a) * x‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = ‖star (V a - v a.castSucc) * x + star (v a.castSucc) * x‖ := by
              rw [one_mul, star_sub, sub_mul, sub_add_cancel]
          _ ≤ κ / (2 * (d + 1)) + κ / (2 * (d + 1)) := (norm_add_le _ _).trans (add_le_add h5 h3)
          _ = κ / (d + 1) := by field_simp; ring
      calc ‖P * x‖ = ‖∑ a, V a * (star (V a) * x)‖ := by
            rw [hP, Finset.sum_mul]
            exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_assoc _ _ _)
        _ ≤ ∑ _a : Fin d, κ / (d + 1) := norm_sum_le_of_le _ fun a _ => h1 a
        _ = d / (d + 1) * κ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ κ := mul_le_of_le_one_left hκ0.le ((div_le_one (by positivity)).2 (by linarith))
    have hxf : x * f = x := hx ▸ hvf _
    have hw : star (x - P * x) * (x - P * x) = star x * x - star (P * x) * (P * x) := by
      rw [star_sub, star_mul, hPs]
      calc (star x - star x * P) * (x - P * x) =
            star x * x - star x * P * x - star x * P * x + star x * (P * P) * x := by noncomm_ring
        _ = star x * x - star x * P * (P * x) := by
            rw [hPP, ← mul_assoc, mul_assoc _ P P, hPP]
            abel
    have hwn : ‖star (x - P * x) * (x - P * x) - f‖ ≤ 2 * κ := by
      rw [hw, sub_right_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [CStarRing.norm_star_mul_self]
      nlinarith [norm_nonneg (P * x)]
    obtain ⟨u, hu, huu, hun, hul⟩ := exists_partialIsometry_near hΞ
      (sub_mem hxM (mul_mem hPM hxM)) hf hff (by rw [sub_mul, mul_assoc, hxf])
      (hwn.trans_lt (by linarith))
    have hPu : P * u = 0 := by
      have h1 := hul (1 - P) (sub_mem (one_mem M) hPM) (by
        rw [sub_mul, one_mul, mul_sub, ← mul_assoc, hPP, sub_self, sub_zero])
      rwa [sub_mul, one_mul, sub_eq_self] at h1
    have hVu : ∀ a, star (V a) * u = 0 := fun a => by
      rw [← hPV a, star_mul, hPs, mul_assoc, hPu, mul_zero]
    refine ⟨Fin.snoc (α := fun _ => H →L[ℂ] H) V u, fun a => ?_, fun a b => ?_, fun a => ?_,
      fun p hp hpv a => ?_⟩
    · induction a using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast a => rw [Fin.snoc_castSucc]; exact hVM a
    · induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rw [Fin.snoc_last, huu, if_pos rfl]
        | cast b =>
          rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last b).ne']
          have h1 := congrArg star (hVu b)
          rwa [star_mul, star_star, star_zero] at h1
      | cast a =>
        induction b using Fin.lastCases with
        | last => rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last a).ne, hVu]
        | cast b => simp only [Fin.snoc_castSucc, hVo, Fin.castSucc_inj]
    · induction a using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, ← hx]
        calc ‖u - x‖ = ‖(u - (x - P * x)) - P * x‖ := by rw [sub_sub, sub_add_cancel]
          _ ≤ 2 * κ + κ := (norm_sub_le _ _).trans (add_le_add (hun.trans hwn) hPx)
          _ ≤ ε := by linarith
      | cast a =>
        rw [Fin.snoc_castSucc]
        refine (hVn a).trans ((div_le_self hκ0.le ?_).trans (by linarith))
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have hpV := hVl p hp fun a => hpv _
      induction a using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        refine hul p hp ?_
        have h1 : p * P = P := by
          rw [hP, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, hpV]
        rw [mul_sub, ← mul_assoc, h1, hx, hpv]
      | cast a => rw [Fin.snoc_castSucc, hpV]

end FurtherTheorems.FiniteIndex
