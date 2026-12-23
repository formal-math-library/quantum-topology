/-
The relative sign of operators which are intertwined by injective operators.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# Signs of intertwined operators

If an injective operator `v` with a dense range intertwines `1 + K'` with `1 + K`, then the
determinants of both have the same sign.  Hence the relative sign of two invertible operators does
not change under conjugation with weights.

## Main results

* `FurtherProofs.PropertyP.isCompactOperator_of_mem_approximable`: limits of operators of finite
  rank are compact.
* `FurtherProofs.PropertyP.signOneAdd_eq_of_intertwined`: operators `1 + K`.
* `FurtherProofs.PropertyP.relSign_eq_of_intertwined`: the relative sign.
-/

open Function Set

namespace FurtherProofs.PropertyP

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Limits of operators of finite rank are compact. -/
theorem isCompactOperator_of_mem_approximable [CompleteSpace F] {T : E →L[ℝ] F}
    (h : T ∈ approximable E F) : IsCompactOperator T := by
  refine closure_minimal (fun A hA => ?_) isClosed_setOfPred_isCompactOperator h
  have := mem_finiteRank_iff.1 hA
  have : ProperSpace A.range := FiniteDimensional.proper_real _
  exact (isCompactOperator_of_locallyCompactSpace_dom (A.codRestrict A.range fun x =>
    ⟨x, rfl⟩)).clm_comp A.range.subtypeL

/-- Operators of finite rank into the range of an operator with a dense range. -/
theorem exists_comp_mem_ball_of_denseRange {v : E →L[ℝ] F} (hv : DenseRange v) {A : X →L[ℝ] F}
    (hA : A ∈ approximable X F) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z ∈ finiteRank X E, v ∘L Z ∈ Metric.ball A ε := by
  set N : Submodule ℝ (X →L[ℝ] F) :=
    ((finiteRank X E).map (ContinuousLinearMap.postcomp X v).toLinearMap).topologicalClosure
  have h1 : ∀ (φ : X →L[ℝ] ℝ) (y : F), φ.smulRight y ∈ N := fun φ y =>
    map_mem_closure (f := fun y : F => φ.smulRight y) (by fun_prop) (hv y) fun _ hy => by
      obtain ⟨z, rfl⟩ := hy
      exact ⟨φ.smulRight z, smulRight_mem_finiteRank φ z, by ext; simp⟩
  have h2 : finiteRank X F ≤ N := fun B hB => by
    have := mem_finiteRank_iff.1 hB
    let b := Module.finBasis ℝ B.range
    have h3 : B = ∑ i, ((b.coord i).toContinuousLinearMap ∘L
        B.codRestrict B.range fun x => ⟨x, rfl⟩).smulRight (b i : F) := by
      ext x
      have h4 := congrArg Subtype.val (b.sum_repr (B.codRestrict B.range (fun x => ⟨x, rfl⟩) x))
      refine h4.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, FunLike.coe_sum, Finset.sum_apply]
      rfl
    rw [h3]
    exact sum_mem fun i _ => h1 _ _
  have h3 : A ∈ N := closure_minimal h2 (Submodule.isClosed_topologicalClosure _) hA
  obtain ⟨_, ⟨Z, hZ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 h3 ε hε
  exact ⟨Z, hZ, by rwa [Metric.mem_ball, dist_comm]⟩

/-- The identity plus a limit of operators of finite rank is invertible if it is injective. -/
theorem isInvertible_id_add_of_injective [CompleteSpace E] {K : E →L[ℝ] E}
    (hK : K ∈ approximable E E) (h : ∀ x, x + K x = 0 → x = 0) :
    (.id ℝ E + K : E →L[ℝ] E).IsInvertible := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_add_compact
    (FloerAnalysis.isFredholm_equiv (.refl ℝ E)) (isCompactOperator_of_mem_approximable hK)
  have h3 : Injective (.id ℝ E + K : E →L[ℝ] E) := (injective_iff_map_eq_zero _).2 h
  have h4 : (.id ℝ E + K : E →L[ℝ] E).toLinearMap.index = 0 :=
    h2.trans LinearMap.index_id
  have : FiniteDimensional ℝ (E ⧸ (.id ℝ E + K : E →L[ℝ] E).toLinearMap.range) := h1.finite_coker
  rw [LinearMap.index_of_injective h3, neg_eq_zero, Nat.cast_eq_zero,
    Module.finrank_eq_zero_iff_of_free] at h4
  have h5 := Submodule.Quotient.subsingleton_iff.1 h4
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h3) h5, ContinuousLinearEquiv.coe_ofBijective ..⟩

/-- **The sign of the determinant of `1 + K`** does not change if it is intertwined with another
operator. -/
theorem signOneAdd_eq_of_intertwined [CompleteSpace E] [CompleteSpace F] {v : E →L[ℝ] F}
    (hv : Injective v) (hd : DenseRange v) {K : F →L[ℝ] F} {K' : E →L[ℝ] E}
    (hK : K ∈ approximable F F) (hK' : K' ∈ approximable E E) (h : ∀ x, K (v x) = v (K' x))
    (hi : (.id ℝ F + K : F →L[ℝ] F).IsInvertible) : signOneAdd K' = signOneAdd K := by
  obtain ⟨c, hc, hcK⟩ := exists_pos_le_norm hi
  obtain ⟨Z, hZ, hZK⟩ := exists_comp_mem_ball_of_denseRange hd hK hc
  have hZ' := finiteRank_le_approximable hZ
  have hvZ := comp_mem_approximable v hZ'
  have hZv := mem_approximable_comp hZ' v
  -- the segments consist of invertible operators
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x + (K + t • (v ∘L Z - K)) x = 0 → x = 0 :=
    fun t ht x hx => by
      by_contra hx0
      have h1 : x + K x = -(t • (v ∘L Z - K) x) := by
        rw [eq_neg_iff_add_eq_zero, ← hx, add_apply, smul_apply]
        abel
      have h2 := (hcK x).trans_eq (congrArg norm h1)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h2
      have h3 := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((v ∘L Z - K).le_opNorm x)
      exact (h2.trans h3).not_gt
        (mul_lt_mul_of_pos_right (mem_ball_iff_norm.1 hZK) (norm_pos_iff.2 hx0))
  have key' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x + (K' + t • (Z ∘L v - K')) x = 0 → x = 0 :=
    fun t ht x hx => by
      refine (injective_iff_map_eq_zero v).1 hv x (key t ht (v x) ?_)
      have h1 := congrArg v hx
      simp only [map_add, map_zero, add_apply, smul_apply, sub_apply, map_smul, map_sub,
        ContinuousLinearMap.comp_apply, ← h] at h1 ⊢
      exact h1
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (.id ℝ E + (K' + t • (Z ∘L v - K'))).IsInvertible := fun t ht =>
    isInvertible_id_add_of_injective
      (add_mem hK' (Submodule.smul_mem _ t (sub_mem hZv hK'))) (key' t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 := relSign_eq_one_of_path (T := fun t => .id ℝ E + (K' + t • (Z ∘L v - K')))
    (by fun_prop) h1 fun t _ => by
      simpa using Submodule.smul_mem _ t (sub_mem hZv hK')
  have h3 : ∀ L : E →L[ℝ] E, relSign (.id ℝ E) (.id ℝ E + L) = signOneAdd L := fun L => by
    rw [relSign, add_sub_cancel_left, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp]
  have h4 := h1 0 h0
  have h5 := h1 1 h1'
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h2 h4 h5
  have h6 : (.id ℝ F + v ∘L Z).IsInvertible := isInvertible_id_add_of_injective hvZ fun x hx =>
    key 1 h1' x (by rwa [one_smul, add_sub_cancel])
  rw [← signOneAdd_eq_of_mem_ball hK hvZ hcK hZK, ← signOneAdd_comp_comm hZ' h5 h6, ← h3, ← h3,
    ← relSign_mul_relSign (S := .id ℝ E) ⟨.refl ℝ E, rfl⟩ h4 h5 (by simpa)
      (by simpa using sub_mem hZv hK'), h2, mul_one]

/-- **The relative sign** of two operators is that of two operators which are intertwined with
them. -/
theorem relSign_eq_of_intertwined [CompleteSpace E] [CompleteSpace X] {v : X →L[ℝ] E}
    {u : Y →L[ℝ] F} (hv : Injective v) (hd : DenseRange v) {S S' : E →L[ℝ] F} {T T' : X →L[ℝ] Y}
    (h : ∀ x, S (v x) = u (T x)) (h' : ∀ x, S' (v x) = u (T' x)) (hS : S.IsInvertible)
    (hS' : S'.IsInvertible) (hT : T.IsInvertible) (hSS : S' - S ∈ approximable E F)
    (hTT : T' - T ∈ approximable X Y) : relSign T T' = relSign S S' := by
  refine signOneAdd_eq_of_intertwined hv hd (comp_mem_approximable _ hSS)
    (comp_mem_approximable _ hTT) (fun x => ?_) (isInvertible_id_add hS hS')
  have h1 : ∀ y, S.inverse (u y) = v (T.inverse y) := fun y => by
    rw [hS.inverse_apply_eq, h, hT.self_apply_inverse]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply, sub_apply, h, h',
    ← map_sub, h1]

end FurtherProofs.PropertyP
