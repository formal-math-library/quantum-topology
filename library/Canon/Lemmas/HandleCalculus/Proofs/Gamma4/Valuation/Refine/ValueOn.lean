/-
Values of balls at valid levels exist and are unique.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Straighten
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Unique

/-!
# Values at valid levels

A ball with valid levels is straightened by diffeomorphisms keeping all heights, so it has a
value at these levels. Along a path of balls with valid levels joining straight balls the path
straightened in one width is steady, so values at one set of levels agree.

## Main results

* `HandleCalculus.Gamma4.IsValue.transport_of_isValid`
* `HandleCalculus.Gamma4.IsValueOn.of_straightening`, `HandleCalculus.Gamma4.exists_isValueOn`
* `HandleCalculus.Gamma4.IsValueOn.markingEquiv_self`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Valid levels are admissible. -/
theorem IsValid.isAdmissible (h : IsValid A B) : IsAdmissible A B :=
  ⟨h.1, fun x hx hA => Or.inl (h.2 x hx hA)⟩

/-- **Values along paths with valid levels** between straight balls. -/
theorem IsValue.transport_of_isValid {P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hP : IsDiffeoPath P)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, IsValid A (P t '' unitBall))
    (h0 : IsStraight A (P 0 '' unitBall)) (h1 : IsStraight A (P 1 '' unitBall))
    (h : IsValue A (P 0 '' unitBall) (P 0)) : IsValue A (P 1 '' unitBall) (P 1) := by
  obtain ⟨L, hL, hLi, hL0, hLz, -, ⟨r, hr, hrB⟩, hLk⟩ :=
    exists_straight_family hP fun t ht => (hv t ht).1
  -- the path of balls straightened by any amount
  have hcurve : ∀ {u s : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ s →
      IsDiffeoPath fun t => (P (u t)).trans (L (u t) (s t)) := fun {u s} hu hs =>
    (hP.reparam hu).trans
      ⟨hL.comp ((hu.comp contDiff_fst).prodMk ((hs.comp contDiff_fst).prodMk contDiff_snd)),
        hLi.comp ((hu.comp contDiff_fst).prodMk ((hs.comp contDiff_fst).prodMk contDiff_snd))⟩
  have hadm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, IsAdmissible A ((P t).trans (L t s) '' unitBall) :=
    fun t ht s => by
      rw [image_trans]
      exact ((hv t ht).image (hLz t s)).isAdmissible
  have h0' : IsValue A ((P 0).trans (L 0 0) '' unitBall) ((P 0).trans (L 0 0)) := by
    have e : (P 0).trans (L 0 0) = P 0 := Diffeomorph.ext fun p => hL0 _ _
    rwa [e]
  -- straighten the first ball, follow the path, undo at the last
  obtain ⟨w₀, hw₀, hwB₀⟩ := h0
  obtain ⟨w₀', hw₀', hk₀⟩ := hLk 0 (left_mem_Icc.2 zero_le_one) w₀ hw₀ hwB₀
  have st0 := IsValue.transport
    (hcurve (u := fun _ => 0) (s := fun t => t) contDiff_const contDiff_id)
    ⟨fun t _ => hadm 0 (left_mem_Icc.2 zero_le_one) t, w₀', hw₀', fun t ht => by
      rw [image_trans]; exact hk₀ t ht⟩ h0'
  have st1 := IsValue.transport
    (hcurve (u := fun t => t) (s := fun _ => 1) contDiff_id contDiff_const)
    ⟨fun t ht => hadm t ht 1, r, hr, fun t ht => by rw [image_trans]; exact hrB t ht⟩ st0
  obtain ⟨w₁, hw₁, hwB₁⟩ := h1
  obtain ⟨w₁', hw₁', hk₁⟩ := hLk 1 (right_mem_Icc.2 zero_le_one) w₁ hw₁ hwB₁
  have st2 := IsValue.transport (Φ := fun t => (P 1).trans (L 1 (1 - t)))
    (hcurve (u := fun _ => 1) (s := fun t => 1 - t) contDiff_const (contDiff_const.sub contDiff_id))
    ⟨fun t _ => hadm 1 (right_mem_Icc.2 zero_le_one) _, w₁', hw₁', fun t ht => by
      rw [image_trans]; exact hk₁ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    (by simp only [sub_zero]; exact st1)
  have e : (P 1).trans (L 1 (1 - 1)) = P 1 := Diffeomorph.ext fun p => by
    show L 1 (1 - 1) (P 1 p) = P 1 p
    rw [sub_self, hL0]
  rwa [e] at st2

/-- A value of the straightened ball, carried back, is a value at the valid levels. -/
theorem IsValueOn.of_straightening {L : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : IsDiffeoPath L)
    (hL0 : ∀ p, L 0 p = p) (hLz : ∀ s p, (L s p).2 = p.2) (hv : IsValid A B)
    (hst : IsStraight A (L 1 '' B)) (hval : IsValue A (L 1 '' B) φ) :
    IsValueOn A B (φ.trans (L 1).symm) := by
  have hφB : φ '' unitBall = L 1 '' B := by
    obtain ⟨n, hn⟩ := isValue_iff.1 hval
    exact hn.image_eq
  have himg : ∀ t, ((φ.trans (L 1).symm).trans (L t)) '' unitBall = L t '' B := fun t => by
    rw [image_trans, image_trans, hφB, symm_image_image]
  have e : (φ.trans (L 1).symm).trans (L 1) = φ :=
    Diffeomorph.ext fun p => (L 1).apply_symm_apply (φ p)
  refine ⟨_, hL.const_trans (φ.trans (L 1).symm), fun t _ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [himg]
    exact hv.image (hLz t)
  · rw [himg]
    exact hst
  · rw [e, hφB]
    exact hval
  · rw [image_trans, hφB, symm_image_image]
  · exact .of_eqOn fun p _ => hL0 _

/-- **Values at valid levels exist.** -/
theorem exists_isValueOn (hB : IsBall B) (hv : IsValid A B) :
    ∃ φ, IsPositive φ ∧ IsValueOn A B φ := by
  obtain ⟨φ₀, hφ₀, rfl⟩ := id hB
  obtain ⟨L, hL, hLi, hL0, hLz, -, ⟨r, hr, hrB⟩, -⟩ :=
    exists_straight_family (IsDiffeoPath.const φ₀) fun _ _ => hv.1
  have hLpath : IsDiffeoPath (L 0) :=
    ⟨hL.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)),
      hLi.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))⟩
  have hpos : IsPositive (L 0 1) := isPositive_of_path_refl hLpath (hL0 0) 1
  have hst : IsStraight A (L 0 1 '' (φ₀ '' unitBall)) :=
    ⟨r, hr, hrB 0 (left_mem_Icc.2 zero_le_one)⟩
  obtain ⟨ψ, hψ, hval⟩ := exists_isValue
    ⟨φ₀.trans (L 0 1), hφ₀.trans hpos, image_trans _ _ _⟩ hst (hv.image (hLz 0 1)).isAdmissible
  exact ⟨_, hψ.trans hpos.symm, .of_straightening hLpath (hL0 0) (hLz 0) hv hst hval⟩

/-- **Values at one set of valid levels agree.** -/
theorem IsValueOn.markingEquiv_self (h : IsValueOn A B φ) (h' : IsValueOn A B φ') :
    MarkingEquiv φ φ' := by
  obtain ⟨Φ, hΦ, hΦv, hst, hval, himg, h0⟩ := h
  obtain ⟨Φ', hΦ', hΦ'v, hst', hval', himg', h0'⟩ := h'
  have e0 : Φ 0 '' unitBall = B := h0.image_eq.trans himg
  have e0' : Φ' 0 '' unitBall = B := h0'.image_eq.trans himg'
  set s₁ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set s₂ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hs₁ : ContDiff ℝ ∞ s₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hs₂ : ContDiff ℝ ∞ s₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    ((Φ (1 - s₁ t)).trans (Φ' 0).symm).trans (Φ' (s₂ t))
  have hP : IsDiffeoPath P :=
    ((hΦ.reparam (contDiff_const.sub hs₁)).trans_const _).trans (hΦ'.reparam hs₂)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, IsValid A (P t '' unitBall) := fun t _ => by
    rcases le_total t (1 / 2) with h2 | h2
    · have e : s₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [image_trans, image_trans, e, ← image_trans (Φ' 0).symm, Diffeomorph.symm_trans_self,
        Diffeomorph.coe_refl, image_id]
      exact hΦv _ ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    · have e : s₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [image_trans, image_trans, e, sub_self, e0, ← e0', symm_image_image]
      exact hΦ'v _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have p0 : P 0 = Φ 1 := Diffeomorph.ext fun p => by
    show Φ' (s₂ 0) ((Φ' 0).symm (Φ (1 - s₁ 0) p)) = Φ 1 p
    simp [s₁, s₂, Real.smoothTransition.zero_of_nonpos]
  have p1 : P 1 = ((Φ 0).trans (Φ' 0).symm).trans (Φ' 1) := Diffeomorph.ext fun p => by
    show Φ' (s₂ 1) ((Φ' 0).symm (Φ (1 - s₁ 1) p)) = Φ' 1 ((Φ' 0).symm (Φ 0 p))
    norm_num [s₁, s₂, Real.smoothTransition.one_of_one_le]
  have hend : P 1 '' unitBall = Φ' 1 '' unitBall := by
    rw [p1, image_trans, image_trans, e0, ← e0', symm_image_image]
  have key : IsValue A (P 1 '' unitBall) (P 1) :=
    IsValue.transport_of_isValid hP hv (p0.symm ▸ hst) (hend ▸ hst') (p0.symm ▸ hval)
  rw [hend, p1] at key
  have hm := (key.markingEquiv hst' (hΦ'v 1 (right_mem_Icc.2 zero_le_one)).isAdmissible
    hval').comp_left ((Φ' 1).symm.trans (Φ' 0))
  refine h0.symm.trans ((MarkingEquiv.of_eqOn fun p _ => ?_).trans (hm.trans
    ((MarkingEquiv.of_eqOn fun p _ => ?_).trans h0')))
  · show Φ 0 p = Φ' 0 ((Φ' 1).symm (Φ' 1 ((Φ' 0).symm (Φ 0 p))))
    simp
  · show Φ' 0 ((Φ' 1).symm (Φ' 1 p)) = Φ' 0 p
    simp

end HandleCalculus.Gamma4

end
