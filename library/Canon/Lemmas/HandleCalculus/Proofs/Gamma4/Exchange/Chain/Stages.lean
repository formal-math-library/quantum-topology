/-
The balls met while a capped ball goes through the exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Capped
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Independence

/-!
# Stages of the exchange

A capped ball changed strictly inside the slab, at levels changed inside the slab, stays
admissible and straight in one width, if the pieces in which it varies keep clear of the levels
and the signs agree on the sheets in the slab. When the first saddle has gone below the loop's
cap the sheet of the cap misses that of the second saddle, the loop being isolated.

## Main results

* `HandleCalculus.Gamma4.IsValue.change_levels`
* `HandleCalculus.Gamma4.SaddlePair.good_of_sign`
* `HandleCalculus.Gamma4.SaddlePair.IsCappedBall.notMem_sheet_cap`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The marking of a value at levels is one at other levels, through levels containing both. -/
theorem IsValue.change_levels {A A' A'' : Finset ℝ} {B : Set (ℂ × ℝ)} (hB : IsBall B)
    (hA : A ⊆ A'') (hA' : A' ⊆ A'') (hs : IsStraight A'' B) (ha : IsAdmissible A B)
    (ha' : IsAdmissible A' B) (ha'' : IsAdmissible A'' B) {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsValue A B φ) : IsValue A' B φ := by
  obtain ⟨ψ, -, hψ⟩ := exists_isValue hB hs ha''
  obtain ⟨ξ, -, hξ⟩ := exists_isValue hB (hs.mono hA') ha'
  exact hξ.congr ((hξ.markingEquiv_of_subset hA' hs ha' ha'' hψ).trans
    (h.markingEquiv_of_subset hA hs ha ha'' hψ).symm)

/-- A composite translates where both factors do. -/
theorem eventually_trans_translate {M G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {q v v' : ℂ × ℝ}
    (hM : ∀ᶠ p in 𝓝 q, M p = p + v) (hG : ∀ᶠ p in 𝓝 (q + v), G p = p + v') :
    ∀ᶠ p in 𝓝 q, M.trans G p = p + (v + v') := by
  filter_upwards [hM, ((continuous_id.add continuous_const).tendsto' q (q + v) rfl).eventually hG]
    with p hp hp'
  show G (M p) = _
  rw [hp, show G (p + v) = p + v + v' from hp', add_assoc]

/-- Two numbers of the sign of a third have a positive product. -/
theorem mul_pos_of_mul_pos {s τ τ' : ℝ} (h : 0 < s * τ) (h' : 0 < s * τ') : 0 < τ * τ' :=
  (mul_pos_iff_of_pos_left (mul_self_pos.2 (left_ne_zero_of_mul h.ne'))).1
    (by nlinarith [mul_pos h h'])

namespace SaddlePair

variable {X : SaddlePair}

/-- Heights in relative units. -/
theorem mem_uIcc_of_relHeight {p p' : ℂ × ℝ} {k : ℝ} (h : X.relHeight p ≤ k)
    (h' : k ≤ X.relHeight p') : X.level + X.unit * k ∈ uIcc p.2 p'.2 := by
  have e : ∀ p : ℂ × ℝ, p.2 = X.level + X.unit * X.relHeight p := fun p => by
    rw [relHeight, mul_div_cancel₀ _ X.unit_ne_zero]
    ring
  rw [e p, e p']
  rcases X.unit_ne_zero.lt_or_gt with hu | hu
  · exact mem_uIcc.2 (.inr ⟨by linarith [mul_le_mul_of_nonpos_left h' hu.le],
      by linarith [mul_le_mul_of_nonpos_left h hu.le]⟩)
  · exact mem_uIcc.2 (.inl ⟨by linarith [mul_le_mul_of_nonneg_left h hu.le],
      by linarith [mul_le_mul_of_nonneg_left h' hu.le]⟩)

/-- Vertical maps keep the order of relative heights. -/
theorem relHeight_le_of_isVertical {M : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hM : IsVertical M) {v : ℂ}
    {z z' : ℝ} (h : X.relHeight (v, z) ≤ X.relHeight (v, z')) :
    X.relHeight (M (v, z)) ≤ X.relHeight (M (v, z')) := by
  simp only [relHeight] at h ⊢
  rcases X.unit_ne_zero.lt_or_gt with hu | hu
  · rw [div_le_div_right_of_neg hu, sub_le_sub_iff_right] at h ⊢
    exact hM.le_iff.2 h
  · rw [div_le_div_iff_of_pos_right hu, sub_le_sub_iff_right] at h ⊢
    exact hM.le_iff.2 h

/-- The sides of the slab are levels. -/
theorem sides_mem {A : Finset ℝ} (hA : X.levels ⊆ A) :
    X.level - 3 * |X.unit| ∈ A ∧ X.level + 3 * |X.unit| ∈ A := by
  have h1 : X.level - 3 * X.unit ∈ A := hA (by simp [levels])
  have h2 : X.level + 3 * X.unit ∈ A := hA (by simp [levels])
  rcases abs_choice X.unit with h | h <;> rw [h]
  · exact ⟨h1, h2⟩
  · rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    exact ⟨h2, h1⟩

variable {A A' : Finset ℝ} {B : Set (ℂ × ℝ)} {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {σ r : ℝ}

/-- **A ball changed in the slab** is admissible and straight in the width of the first. -/
theorem good_of_sign (hlev : X.levels ⊆ A) (hadm : IsAdmissible A B) (hσ : σ ∈ Ioc 0 1)
    (hr0 : 0 < r) (hr : r ≤ σ / 8 * |X.unit|)
    (hB : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B))
    (hL : ∀ p, 3 - σ / 8 ≤ |X.relHeight p| → L p = p) {R : Set (ℂ × ℝ)} (hR : IsClosed R)
    (hc : IsConstantOn (L '' B) (X.band \ R))
    (hA : ∀ z, 3 * |X.unit| ≤ |z - X.level| → (z ∈ A' ↔ z ∈ A))
    (hmargin : ∀ a ∈ A', |X.relHeight (0, a)| < 3 → ∀ p ∈ R,
      σ / 4 ≤ |X.relHeight p - X.relHeight (0, a)|)
    (hsign : ∀ y τ y' τ', y ∈ R → y' ∈ R → IsTangency (L '' B) y τ → IsTangency (L '' B) y' τ' →
      |X.relHeight y| < 3 → |X.relHeight y'| < 3 → y' ∈ sheet A' (L '' B) y → 0 < τ * τ') :
    IsAdmissible A' (L '' B) ∧ ∀ a ∈ A', ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier (L '' B) ↔ (x, a) ∈ frontier (L '' B)) := by
  have hu : 0 < |X.unit| := abs_pos.2 X.unit_ne_zero
  have hL' : ∀ p : ℂ × ℝ, (3 - σ / 8) * |X.unit| ≤ |p.2 - X.level| → L p = p := fun p hp =>
    hL p (X.le_abs_sub_level_iff.1 hp)
  have hlt : ∀ a : ℂ × ℝ, |a.2 - X.level| < 3 * |X.unit| ↔ |X.relHeight a| < 3 := fun a => by
    rw [← not_le, ← not_le, not_iff_not]
    exact X.le_abs_sub_level_iff
  have hO : IsOpen (X.band \ R) := X.isOpen_band.sdiff hR
  have hwidth := width_of_band (h := (3 - σ / 8) * |X.unit|) (by linarith) hB hL' hA hO hc
    fun a ha hab x z hz => by
      have hab' : |X.relHeight (0, a)| < 3 := (hlt (0, a)).1 hab
      have hd : |X.relHeight (x, z) - X.relHeight (0, a)| ≤ σ / 8 := by
        have e : X.relHeight (x, z) - X.relHeight (0, a) = (z - a) / X.unit := by
          simp only [relHeight]
          ring
        rw [e, abs_div, div_le_iff₀ hu]
        linarith
      refine ⟨?_, fun hp => ?_⟩
      · show |X.relHeight (x, z)| < 7 / 2
        linarith [abs_sub_abs_le_abs_sub (X.relHeight (x, z)) (X.relHeight (0, a)), hσ.1, hσ.2]
      · linarith [hmargin a ha hab' _ hp, hσ.1]
  obtain ⟨hlo, hhi⟩ := X.sides_mem hlev
  refine ⟨hadm.of_band (h := (3 - σ / 8) * |X.unit|) (by nlinarith [hσ.1]) hL' hlo hhi hA
    (fun a ha _ => IsStraight.isRegularLevel ⟨r, hr0, hwidth⟩ ha)
    fun y τ y' τ' hy hy' hyw hyw' hs => ?_, hwidth⟩
  have hmem : ∀ {p : ℂ × ℝ} {υ : ℝ}, IsTangency (L '' B) p υ → |p.2 - X.level| < 3 * |X.unit| →
      p ∈ R := fun {p υ} hp hpw => by_contra fun hpR => by
    refine hc.not_isTangency hO ⟨?_, hpR⟩ hp
    show |X.relHeight p| < 7 / 2
    linarith [(hlt p).1 hpw]
  exact hsign y τ y' τ' (hmem hy hyw) (hmem hy' hyw') hy hy' ((hlt y).1 hyw) ((hlt y').1 hyw') hs

/-- **The sheet of the cap misses the box of the second saddle** once the first saddle is below
the lower end of the band. -/
theorem IsCappedBall.notMem_sheet_cap {c : Cut} {P : Set (ℂ × ℝ)}
    (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P) (hL : X.IsLoop c.chart)
    {W : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hW : IsVertical W)
    (hfix : ∀ p, 3 ≤ |X.relHeight p| → W p = p)
    (hx : ∀ q ∈ X.piece (X.chart 0 '' closedBall 0 1) 1 2, W q = q + (0, X.unit * -3))
    (hlev : X.levels ⊆ A) (hA : ∀ z, 3 * |X.unit| ≤ |z - X.level| → (z ∈ A' ↔ z ∈ A))
    (hmid : X.level ∈ A' ∨ X.level + X.unit * (-1 / 2) ∈ A') {y y' : ℂ × ℝ}
    (hy : y.1 ∈ c.chart '' closedBall 0 1) (hy' : y'.1 ∈ X.chart 1 '' closedBall 0 1)
    (hy'1 : 0 ≤ X.relHeight y') (hy'2 : X.relHeight y' < 3) : y ∉ sheet A' (W '' P) y' := by
  intro hs
  obtain ⟨N, hNo, hdN, hN1, hN⟩ := hL.exists_collar
  set S := sheet A' (W '' P) y'
  have hy'S : y' ∈ S := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hs⟩)
  have hcl : IsClosed (c.chart '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image c.chart.continuous).isClosed
  have htop : X.level + X.unit * 3 ∈ A' := (hA _ (by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm])).2
    (hlev (by simp [levels, mul_comm]))
  have hrange : ∀ p ∈ S, -1 / 2 < X.relHeight p ∧ X.relHeight p < 3 := fun p hp => by
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · rcases hmid with hm | hm
      · refine notMem_uIcc_of_mem_sheet hp ?_ hm
        have := mem_uIcc_of_relHeight (X := X) (p := p) (p' := y') (k := 0) (by linarith) hy'1
        rwa [mul_zero, add_zero, uIcc_comm] at this
      · refine notMem_uIcc_of_mem_sheet hp ?_ hm
        rw [uIcc_comm]
        exact mem_uIcc_of_relHeight h (by linarith)
    · exact notMem_uIcc_of_mem_sheet hp (mem_uIcc_of_relHeight hy'2.le h) htop
  have hcov : S ⊆ Prod.fst ⁻¹' N ∪ Prod.fst ⁻¹' (c.chart '' closedBall 0 1)ᶜ := fun p _ =>
    (em (p.1 ∈ c.chart '' closedBall 0 1)).imp (fun h => hdN h) id
  obtain ⟨p, hp, hpN, hpd⟩ := isPreconnected_connectedComponentIn (Prod.fst ⁻¹' N)
    (Prod.fst ⁻¹' (c.chart '' closedBall 0 1)ᶜ) (hNo.preimage continuous_fst)
    (hcl.isOpen_compl.preimage continuous_fst) hcov ⟨y, hs, hdN hy⟩
    ⟨y', hy'S, disjoint_right.1 hL.disjoint_box hy'⟩
  obtain ⟨h1, h2⟩ := hrange p hp
  obtain ⟨q, rfl⟩ : ∃ q, W q = p := ⟨W.symm p, W.apply_symm_apply p⟩
  obtain ⟨v, z⟩ := q
  simp only [mem_preimage, hW.1] at hpN hpd
  have hfr : ((v, z) : ℂ × ℝ) ∈ frontier P := by
    have h := (connectedComponentIn_subset _ _ hp).1
    rw [show frontier (W '' P) = W '' frontier P from (W.toHomeomorph.image_frontier P).symm] at h
    exact (EquivLike.injective W).mem_set_image.1 h
  have hband : ((v, z) : ℂ × ℝ) ∈ X.band := by
    rw [← X.mem_band_iff (by norm_num) hfix]
    show |X.relHeight (W (v, z))| < 7 / 2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine hP.notMem_frontier hband hpd (disjoint_left.1 hN1 hpN) ?_ (hN v hpN hpd) hfr
  refine (em (v ∈ X.chart 0 '' closedBall 0 1)).symm.imp id fun hv => not_le.1 fun h => ?_
  have hz : X.relHeight (v, X.level + X.unit * 2) = 2 := by
    simp [relHeight, X.unit_ne_zero]
  have h3 := X.relHeight_le_of_isVertical hW (h.trans_eq hz.symm)
  rw [hx _ ⟨hv, by rw [hz]; norm_num, hz.le⟩, X.relHeight_add, hz] at h3
  linarith

end SaddlePair

end HandleCalculus.Gamma4

end
