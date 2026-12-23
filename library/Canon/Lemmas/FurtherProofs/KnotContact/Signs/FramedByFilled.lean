/-
Regular problems are framed when the problems with inserted operators are.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarFraming

/-!
# Framings and inserted operators

A problem with punctures is framed by equations when the problems with operators inserted at the
punctures are, at all small scales and with one bound.

## Main results

* `KnotContact.DiscProblem.IsFramedBy.exists_isPiece_filled`: the bound for framed problems.
* `KnotContact.DiscProblem.IsFramedBy.of_filled`: the converse for regular problems.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.DiscProblem.IsFramedBy

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ}

/-- **Framed problems** remain so when operators are inserted, with one bound. -/
theorem exists_isPiece_filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : P.IsFramedBy Q) : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ (N : ℕ) (A M : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), let F := P.filled top Q (fun i => (C i).toProblem) ε
        F.IsOver top ∧ (∀ j, F.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
          F.IsFramed P.radial ∧ F.IsPiece N A M δ := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_isPiece_of_isStar hP hends hQ hX
  obtain ⟨δ₂, hδ₂, h2⟩ := htop.exists_isFramed_iff
  choose δ₃ hδ₃ h3 using fun i => (hC i).exists_isFramed_iff
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ, δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ δ ∈ Ioo (0 : ℝ) δ₁ ∧
      δ ∈ Ioo (0 : ℝ) δ₂ ∧ ∀ i, δ ∈ Ioo (0 : ℝ) (δ₃ i) := by
    have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ∈ Ioo (0 : ℝ) (δ₃ i) :=
      eventually_all.2 fun i => Ioo_mem_nhdsGT (hδ₃ i)
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [Ioo_mem_nhdsGT one_half_pos, Ioo_mem_nhdsGT hδ₁, Ioo_mem_nhdsGT hδ₂, h4]
      with δ h5 h6 h7 h8 using ⟨h5, h6, h7, h8⟩
  have hover (i) : (C i).toProblem.IsOver (C i) := ⟨(hC i).isFramed.1, (hC i).isFramed.2.1,
    (hC i).isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  choose N A M hp using fun i => (h3 i δ (hδ3 i) (C i).toProblem (hover i) (fun j => j.elim0)
    ⟨0, fun j => j.elim0⟩ (hC i).isFramed.2.2.2.2.1).1 (hC i).isFramed.2.2.2
  obtain ⟨N', hN⟩ := Finite.exists_le N
  obtain ⟨A', hA⟩ := Finite.exists_le A
  obtain ⟨M', hM⟩ := Finite.exists_le M
  obtain ⟨Λ, η, N₁, A₁, M₁, hη, h4⟩ := h1 δ hδ1 N' A' M'
  obtain ⟨ε₀, hε₀, h5⟩ := exists_isStar_filled hP hends htop.isFramed (fun i => (hC i).isFramed) hX
    Q 0 Λ hη
  refine ⟨δ, hδ, N₁, A₁, M₁, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  obtain ⟨h6, h7, eU, eQ, h8⟩ := h5 ε hε (fun i => (C i).toProblem) fun i =>
    ⟨hover i, fun j => j.elim0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h9 := h4 _ _ _ _ _ eU eQ (fun i => ⟨hover i, (hp i).mono (hN i) (hA i) (hM i)⟩) h6 h7 h8
  exact ⟨h6, h7, (h2 δ hδ2 _ h6 h7 h9.exists_image_far h9.form_mem).2 ⟨N₁, A₁, M₁, h9⟩, h9⟩

private theorem sum_sub_smul (p q : ℂ →₀ (Vec →L[ℝ] ℝ)) (a : ℝ) (ξ : ℂ → Vec) :
    ((p - a • q).sum fun z ℓ => ℓ (ξ z)) =
      (p.sum fun z ℓ => ℓ (ξ z)) - a * q.sum fun z ℓ => ℓ (ξ z) := by
  rw [Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_smul_index' fun _ => rfl]
  exact congrArg _ (Finset.mul_sum _ _ _).symm

/-- **A regular problem is framed when it is so with inserted operators**, at all small scales and
with one bound. -/
theorem of_filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hreg : P.IsRegular)
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) {N : ℕ} {A M δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (h : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let F := P.filled top (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) (fun i => (C i).toProblem) ε
      F.IsFramed P.radial ∧ F.IsPiece N A M δ) :
    P.IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  have hf' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let F := P.filled top (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) (fun i => (C i).toProblem) ε
      F.IsFramed P.radial ∧ F.IsPiece N A M δ := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using h ε hε
  obtain ⟨Φ, T, m, hΦ, -⟩ := hP.2.2
  have hB := hΦ.contDiffOn_potential.continuousOn
  have hforms (i l) : (C i).forms l ∈ discForms (Fin.elim0 : Fin 0 → ℝ) :=
    (hC i).isFramed.2.2.2.2.1 l
  obtain ⟨n', g, hg, hgP⟩ := hP.exists_isFramedBy hreg subset_rfl fun ξ hξ v hv h0 => by
    have h1 : ξ = 0 := funext fun z => by
      by_cases hz : z ∈ puncturedHalf P.puncture
      exacts [h0 z hz, hξ.1 z hz]
    obtain ⟨ε, hF, hF'⟩ := hf'.exists
    have h2 := (hF.eq_zero (v := 0) (discSectionSpace _ _ _).zero_mem (p := Fin.append v 0) ?_
      fun i => (isLinearMap_discForm (hF'.form_mem i)).map_zero).2
    · refine ⟨h1, funext fun j => ?_⟩
      rw [← Fin.append_left v 0 j, h2]
      rfl
    · rw [h1, operator, dbarOperator_zero, zero_add] at hv
      rw [dbarOperator_zero, zero_add]
      refine (Fin.sum_univ_add (a := P.unknowns) _).trans ?_
      simp only [Fin.append_left, Fin.append_right, filled_image_left, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero, hv]
  have hgk := hP.eq_of_isFramedBy hgP
  have hn : (n : ℤ) = k := by
    obtain ⟨δ', -, N', A', M', hg'⟩ := hgP.exists_isPiece_filled hP htop hC hends
    obtain ⟨ε, ⟨hF, -⟩, h1, h2, h3, -⟩ := (hf'.and hg').exists
    obtain ⟨k', hk', -⟩ := htop.exists_hasIndex h1 h2
    have h4 := (hk'.eq_of_isFramedBy hF).trans (hk'.eq_of_isFramedBy h3).symm
    rw [← hgk]
    simpa [filled] using h4
  subst hn
  refine hP.isFramedBy hf fun v hv p hp h0 => ?_
  refine ((isFramedBy_iff_forall hP.2.1 hg).1 hgP).2 v hv p hp ?_
  by_contra! he
  set e : Fin n' → ℝ := fun j => (g j).sum fun z ℓ => ℓ (v z) with he'
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 fun h => he.elim fun j hj => hj (congrFun h j)
  obtain ⟨δ', hδ', N', A', M', hg'⟩ := hgP.exists_isPiece_filled hP htop hC hends
  obtain ⟨X, hX⟩ := (hg'.mono fun ε hε => exists_isFilledSolution hε.2.2.1 e).choice
  -- the values of the equations at these solutions tend to zero
  have hlim (i : Fin n) : Tendsto (fun ε => (f i).sum fun z ℓ => ℓ (X ε z)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨L₀, hL₀⟩ := exists_abs_sum_le hB hforms hg hδ' (hg'.mono fun ε hε => hε.2.2) (hf i)
    refine (isCompact_closedBall (0 : ℝ) (L₀ * ‖e‖)).tendsto_nhds_of_unique_mapClusterPt ?_
      fun c _ hc => ?_
    · filter_upwards [hX, hL₀] with ε h1 h2
      have h3 := h2 _ h1.1
      rw [funext h1.2] at h3
      exact mem_closedBall_zero_iff.2 h3
    by_contra hc0
    let g' (j : Fin n') : ℂ →₀ (Vec →L[ℝ] ℝ) := g j - (e j / c) • f i
    have hg's (j) : ∀ z ∈ (g' j).support, z ∈ puncturedHalf P.puncture := fun z hz => by
      classical
      obtain hz | hz := Finset.mem_union.1 (Finsupp.support_sub hz)
      exacts [hg j z hz, hf i z (Finsupp.support_smul hz)]
    have hg'P : P.IsFramedBy fun j ξ => (g' j).sum fun z ℓ => ℓ (ξ z) := by
      refine (hgk ▸ hP : P.HasIndex n').isFramedBy hg's fun v₁ hv₁ p₁ hp₁ h1 => ?_
      set s := ((f i).sum fun z ℓ => ℓ (v₁ z)) / c with hs
      have h2 := ((isFramedBy_iff_forall hP.2.1 hg).1 hgP).2 (v₁ - s • v)
        ((discSectionSpace _ _ _).sub_mem hv₁ ((discSectionSpace _ _ _).smul_mem s hv)) (p₁ - s • p)
        ?_ fun j => ?_
      · have h3 := sub_eq_zero.1 h2.1
        have h4 : s = 0 := by
          rw [hs, h3, (isLinearMap_discForm (sum_mem_discForms (hf i))).map_smul, h0, smul_zero,
            zero_div]
        rw [h3, sub_eq_zero.1 h2.2, h4, zero_smul, zero_smul]
        exact ⟨rfl, rfl⟩
      · rw [operator, dbarOperator_sub (η := s • v) hv₁.2.1 (hv.2.1.const_smul s),
          dbarOperator_smul hv.2.1]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
          Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [sub_add_sub_comm, ← smul_add]
        exact (congrArg₂ (· - ·) hp₁ ((congrArg (s • ·) hp).trans (smul_zero s))).trans (sub_zero 0)
      · have h2 := isLinearMap_discForm (sum_mem_discForms (hg j))
        have h3 := (h2.mk' _).map_sub v₁ (s • v)
        rw [map_smul] at h3
        refine h3.trans (Eq.trans ?_ (h1 j))
        rw [sum_sub_smul]
        change ((g j).sum fun z ℓ => ℓ (v₁ z)) - s * e j = _
        rw [hs]
        ring
    obtain ⟨δ₁, hδ₁, N₁, A₁, M₁, h1⟩ := hg'P.exists_isPiece_filled hP htop hC hends
    choose L hL using fun j => exists_abs_sum_le hB hforms hg's hδ₁
      (h1.mono fun ε hε => hε.2.2) (hg j)
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        1 ≤ (∑ j, |L j|) * |1 - ((f i).sum fun z ℓ => ℓ (X ε z)) / c| := by
      filter_upwards [hX, eventually_all.2 hL] with ε h3 h4
      set t := (f i).sum fun z ℓ => ℓ (X ε z)
      have h5 : (fun j => (g' j).sum fun z ℓ => ℓ (X ε z)) = (1 - t / c) • e := funext fun j => by
        rw [sum_sub_smul, h3.2, Pi.smul_apply, smul_eq_mul]
        ring
      refine le_of_mul_le_mul_right ?_ he0
      rw [one_mul, mul_assoc, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have h6 := h4 j _ h3.1
      rw [h3.2, h5, norm_smul, Real.norm_eq_abs] at h6
      exact h6.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |L j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
        (by positivity))
    have h3 : ∀ᶠ t in 𝓝 c, (∑ j, |L j|) * |1 - t / c| < 1 :=
      ((by fun_prop : Continuous fun t : ℝ => (∑ j, |L j|) * |1 - t / c|).tendsto' c 0
        (by simp [hc0])).eventually_lt_const one_pos
    obtain ⟨ε, h4, h5⟩ := ((hc.frequently h3).and_eventually h2).exists
    exact h4.not_ge h5
  obtain ⟨j, hj⟩ := he
  obtain ⟨L, hL⟩ := exists_abs_sum_le hB hforms hf hδ hf' (hg j)
  have h1 := ((tendsto_pi_nhds.2 hlim).norm.const_mul L)
  rw [show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, norm_zero, mul_zero] at h1
  refine hj (abs_nonpos_iff.1 (ge_of_tendsto h1 ?_))
  filter_upwards [hX, hL] with ε h2 h3
  have h4 := h3 _ h2.1
  rwa [h2.2] at h4

end KnotContact.DiscProblem.IsFramedBy

end
