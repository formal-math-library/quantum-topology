/-
Rational functions with fixed critical values do not move.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.MarkedMap

/-!
# Rational functions with fixed critical values

A rational function of degree `d` with `2 d - 2` different critical points has no deformation with
the same critical values, to the first order, other than those by Möbius transformations of the
domain: the derivative of such a deformation is a holomorphic vector field on the domain.

## Main results

* `GromovWitten.FixedMaps.StableMap.fderiv_eq_zero_of_critical`: if three of the first `2 d + 1`
  marked points do not move, none of them does.
-/

open Function Set Filter Topology StableMappingClass.Moduli OnePoint Polynomial

noncomputable section

namespace GromovWitten

/-- Two solutions of a linear equation in the plane are proportional. -/
theorem mul_eq_mul_of_linear {a b x y x' y' : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (h : a * x + b * y = 0)
    (h' : a * x' + b * y' = 0) : x' * y = x * y' := by
  rcases hab with ha | hb
  · refine mul_left_cancel₀ ha ?_
    linear_combination y * h' - y' * h
  · refine mul_left_cancel₀ hb ?_
    linear_combination x' * h - x * h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : E} {d : ℕ}

/-- The derivative of a family of polynomials of bounded degree is a polynomial. -/
theorem exists_eval_eq_fderiv {P : E → ℂ[X]} (hP : ∀ x, (P x).natDegree ≤ d)
    (h : ∀ z, DifferentiableAt ℂ (fun x : E × ℂ => (P x.1).eval x.2) (b, z)) (u : E) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧
      ∀ z, p.eval z = fderiv ℂ (fun x : E × ℂ => (P x.1).eval x.2) (b, z) (u, 0) := by
  let v (i : Fin (d + 1)) : ℂ := (i : ℕ)
  have hv : InjOn v (Finset.univ : Finset (Fin (d + 1))) :=
    (Nat.cast_injective.comp Fin.val_injective).injOn
  have hfix (z) : HasFDerivAt (fun x => (P x).eval z)
      (fderiv ℂ (fun x : E × ℂ => (P x.1).eval x.2) (b, z) ∘L .inl ℂ E ℂ) b :=
    (h z).hasFDerivAt.comp (f := fun x => (x, z)) b (hasFDerivAt_prodMk_left b z)
  let p := Lagrange.interpolate Finset.univ v fun i =>
    fderiv ℂ (fun x : E × ℂ => (P x.1).eval x.2) (b, v i) (u, 0)
  have hlt {q : ℂ[X]} : q.natDegree ≤ d ↔ q.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_fin, degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
    rfl
  refine ⟨p, hlt.2 (Lagrange.degree_interpolate_lt _ hv), fun z => ?_⟩
  have h1 (x) : (P x).eval z =
      ∑ i, (P x).eval (v i) * (Lagrange.basis Finset.univ v i).eval z := by
    conv_lhs => rw [Lagrange.eq_interpolate hv (hlt.1 (hP x)), Lagrange.interpolate_apply]
    simp [eval_finsetSum]
  have h2 := (hfix z).unique ((HasFDerivAt.fun_sum fun i _ => (hfix (v i)).mul_const
    ((Lagrange.basis Finset.univ v i).eval z)).congr_of_eventuallyEq (.of_forall h1))
  have h3 := DFunLike.congr_fun h2 u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h3
  rw [h3]
  simp [p, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

namespace FixedMaps.StableMap

variable {hd : 0 < d} {s : E → Fin (0 + 3 * d) → ℂ} {r : ℕ}

/-- **A rational function with `2 d - 2` different critical points is rigid**: if it moves so that
its critical values and three of the first `2 d + 1` marked points stay where they are, to the first
order, then these marked points all stay where they are. -/
theorem fderiv_eq_zero_of_critical (hs : ∀ k, AnalyticAt ℂ (fun x => s x k) b)
    (hsb : Injective (s b)) (hq : ∀ i j, markedMap hd (s b) (s b (place i j)) = standardTriple i)
    (hr : r + 2 = 2 * d) (A : GL (Fin 2) ℂ) {u : E} {w : Fin r → ℂ} (hw : Injective w)
    (h : ∀ j, ∃ H : E × ℂ → ℂ, DifferentiableAt ℂ H (b, w j) ∧
      (∀ᶠ x in 𝓝 (b, w j), A • markedMap hd (s x.1) (x.2 : ℂ) = (H x : OnePoint ℂ)) ∧
        fderiv ℂ H (b, w j) (u, 0) = 0 ∧ fderiv ℂ H (b, w j) (0, 1) = 0)
    {k : Fin 3 → Fin (0 + 3 * d)} (hk : Injective k) (hkd : ∀ i, (k i : ℕ) < 2 * d + 1)
    (hku : ∀ i, fderiv ℂ (fun x => s x (k i)) b u = 0) {l : Fin (0 + 3 * d)}
    (hl : (l : ℕ) < 2 * d + 1) : fderiv ℂ (fun x => s x l) b u = 0 := by
  have hdeg (i k : Fin 3) (x) : (fibrePolynomial hd (s x) i k).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (by simp)
  have hP (i k z) := (analyticAt_fibrePolynomial (hd := hd) hs i k z).differentiableAt
  have hinj := eventually_injective (fun k => (hs k).continuousAt) hsb
  obtain ⟨n, hn, hn'⟩ := exists_eval_eq_fderiv (hdeg 1 0) (hP 1 0) u
  obtain ⟨m, hm, hm'⟩ := exists_eval_eq_fderiv (hdeg 0 1) (hP 0 1) u
  have hz (i k z) : fderiv ℂ (fun x : E × ℂ => (fibrePolynomial hd (s x.1) i k).eval x.2) (b, z)
      (0, 1) = (derivative (fibrePolynomial hd (s b) i k)).eval z :=
    ((hP i k z).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z b).prodMk
      (hasDerivAt_id z))).unique ((fibrePolynomial hd (s b) i k).hasDerivAt z)
  set N := fibrePolynomial hd (s b) 1 0
  set D := fibrePolynomial hd (s b) 0 1
  have hF : IsFraction d N D := isFraction_markedMap hsb
  let W := derivative N * D - N * derivative D
  let G := n * D - N * m
  have hW (j) : W.eval (w j) = 0 ∧ G.eval (w j) = 0 := by
    obtain ⟨H, hH, hHe, hHu, hH1⟩ := h j
    have h1 : ∀ᶠ x in 𝓝 (b, w j), (A 0 0 * (fibrePolynomial hd (s x.1) 1 0).eval x.2 +
        A 0 1 * (fibrePolynomial hd (s x.1) 0 1).eval x.2) - H x *
          (A 1 0 * (fibrePolynomial hd (s x.1) 1 0).eval x.2 +
            A 1 1 * (fibrePolynomial hd (s x.1) 0 1).eval x.2) = 0 := by
      filter_upwards [hHe, continuousAt_fst.eventually hinj] with x hx hx'
      rw [markedMap, rationalMap_coe,
        smul_ratio A ((isFraction_markedMap hx').eval_ne_zero x.2)] at hx
      by_cases h0 : A 1 0 * (fibrePolynomial hd (s x.1) 1 0).eval x.2 +
          A 1 1 * (fibrePolynomial hd (s x.1) 0 1).eval x.2 = 0
      · exact absurd ((if_pos h0).symm.trans hx) (infty_ne_coe _)
      · rw [ratio_of_ne h0, coe_eq_coe] at hx
        rw [← hx, div_mul_cancel₀ _ h0, sub_self]
    have h2 := h1.self_of_nhds
    have h3 {v : E × ℂ} (hv : fderiv ℂ H (b, w j) v = 0) := DFunLike.congr_fun
      ((((((hP 1 0 _).hasFDerivAt.const_mul (A 0 0)).fun_add ((hP 0 1 _).hasFDerivAt.const_mul
        (A 0 1))).fun_sub (hH.hasFDerivAt.fun_mul (((hP 1 0 _).hasFDerivAt.const_mul
          (A 1 0)).fun_add ((hP 0 1 _).hasFDerivAt.const_mul (A 1 1))))).congr_of_eventuallyEq
            (h1.mono fun _ h => h.symm)).unique (hasFDerivAt_const 0 (b, w j))) v
    have h4 := h3 hHu
    have h5 := h3 hH1
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, hHu, hH1, hz, ← hn',
      ← hm', mul_zero, add_zero] at h4 h5
    have h6 : A 0 0 - H (b, w j) * A 1 0 ≠ 0 ∨ A 0 1 - H (b, w j) * A 1 1 ≠ 0 := by
      by_contra! h0
      refine A.det.ne_zero ?_
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      linear_combination A 1 1 * h0.1 - A 1 0 * h0.2
    have h7 : (A 0 0 - H (b, w j) * A 1 0) * N.eval (w j) +
        (A 0 1 - H (b, w j) * A 1 1) * D.eval (w j) = 0 := by linear_combination h2
    simp only [W, G, eval_sub, eval_mul, sub_eq_zero]
    exact ⟨mul_eq_mul_of_linear h6 h7 (by linear_combination h5),
      mul_eq_mul_of_linear h6 h7 (by linear_combination h4)⟩
  have hG (l : Fin (0 + 3 * d)) (hl : (l : ℕ) < 2 * d + 1) : W.eval (s b l) ≠ 0 ∧
      G.eval (s b l) + W.eval (s b l) * fderiv ℂ (fun x => s x l) b u = 0 := by
    obtain ⟨i, j, rfl⟩ := exists_place_eq l
    obtain ⟨x, y, hxy, hi⟩ := exists_ratio_eq (standardTriple i)
    have h1 : ∀ᶠ v in 𝓝 b, y * (fibrePolynomial hd (s v) 1 0).eval (s v (place i j)) -
        x * (fibrePolynomial hd (s v) 0 1).eval (s v (place i j)) = 0 := by
      filter_upwards [hinj] with v hv
      have h2 := ((isFraction_markedMap (hd := hd) hv).apply_coe_eq_iff hxy _).1
        ((markedMap_apply hv hl).trans hi.symm)
      simpa using h2
    have h2 := h1.self_of_nhds
    have h3 (i' k') : HasFDerivAt (fun v => (fibrePolynomial hd (s v) i' k').eval (s v (place i j)))
        _ b := (hP i' k' (s b (place i j))).hasFDerivAt.comp (f := fun v => (v, s v (place i j))) b
          ((hasFDerivAt_id b).prodMk (hs (place i j)).differentiableAt.hasFDerivAt)
    have h4 := DFunLike.congr_fun (((((h3 1 0).const_mul y).fun_sub
      ((h3 0 1).const_mul x)).congr_of_eventuallyEq (h1.mono fun _ h => h.symm)).unique
        (hasFDerivAt_const 0 b)) u
    set σ := fderiv ℂ (fun x => s x (place i j)) b u
    have h5 (L : E × ℂ →L[ℂ] ℂ) : L (u, σ) = L (u, 0) + σ * L (0, 1) := by
      rw [← smul_eq_mul, ← L.map_smul, ← L.map_add]
      simp
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_apply, zero_apply, smul_eq_mul] at h4
    rw [h5, h5, hz, hz, ← hn', ← hm'] at h4
    have h6 := hF.eval_derivative_ne_zero hd (t := fun j => s b (place i j))
      (fun j k hjk => (place_injective (hsb hjk)).2) hxy (fun j => (hq i j).trans hi.symm) j
    rw [derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_C_mul, eval_C_mul] at h6
    simp only [W, G, eval_sub, eval_mul]
    refine ⟨fun h0 => h6 ?_, ?_⟩
    · rcases hF.eval_ne_zero (s b (place i j)) with h7 | h7
      · refine mul_left_cancel₀ h7 ?_
        linear_combination (derivative N).eval (s b (place i j)) * h2 + x * h0
      · refine mul_left_cancel₀ h7 ?_
        linear_combination (derivative D).eval (s b (place i j)) * h2 + y * h0
    · have h7 := mul_eq_mul_of_linear (a := y) (b := -x) (x := N.eval (s b (place i j)))
        (y := D.eval (s b (place i j))) (by rwa [neg_ne_zero, or_comm]) (by linear_combination h2)
        (x' := n.eval _ + σ * (derivative N).eval _) (y' := m.eval _ + σ * (derivative D).eval _)
        (by linear_combination h4)
      linear_combination h7
  have hG0 : G = 0 := by
    have h1 (i : Fin r ⊕ Fin 3) : G.eval (Sum.elim w (fun i => s b (k i)) i) = 0 := by
      rcases i with j | i
      · exact (hW j).2
      · have h1 := (hG _ (hkd i)).2
        rwa [hku, mul_zero, add_zero] at h1
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero G (f := Sum.elim w fun i => s b (k i))
      (hw.sumElim (hsb.comp hk) fun j i hji => (hG _ (hkd i)).1 (hji ▸ (hW j).1)) h1 ?_
    have h2 := natDegree_sub_le_of_le (natDegree_mul_le_of_le hn (hdeg 0 1 b))
      (natDegree_mul_le_of_le (hdeg 1 0 b) hm)
    rw [max_self] at h2
    refine lt_of_le_of_lt h2 ?_
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have h1 := (hG l hl).2
  rw [hG0, eval_zero, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left (hG l hl).1

end FixedMaps.StableMap

end GromovWitten
