/-
Ribbon graphs without gaps.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Gaps.Pairing
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Basic

/-!
# Ribbon graphs without gaps

In a ribbon graph without gaps every disc has at most one corner on the rims, or two next to a
boundary.  So no disc touches two rims.

## Main definitions

* `FurtherNotions.CircleCap.IsThin`: these ribbon graphs.

## Main results

* `FurtherNotions.CircleCap.IsRims.isThin`: ribbon graphs without gaps are thin.
* `FurtherNotions.CircleCap.IsThin.cut`: they stay thin when a disc is cut.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm MulAction
open scoped Pointwise

variable {ι : Type*} {σ τ σ' τ' : Perm ℕ} {s : ι → ℕ} {p q b c x y e w : ℕ} {R : Set ℕ} {i j : ι}

/-- Every disc has at most one corner in the set `R`, or two next to a boundary. -/
def IsThin (σ τ : Perm ℕ) (R : Set ℕ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, σ.SameCycle x y → x = y ∨ σ x = y ∧ τ x = x ∨ σ y = x ∧ τ y = y

/-- There are no gaps. -/
theorem IsThin.not_isGap (h : IsThin σ τ R) : ¬ IsGap σ τ R e b := fun hb => by
  rcases h e hb.mem b hb.isFirst.prop hb.isFirst.sameCycle with h | h | h
  · exact hb.ne h.symm
  · exact hb.next_notMem (h.1 ▸ hb.isFirst.prop)
  · exact hb.opposite_ne h.1 h.2

/-- **No disc touches two circles.** -/
theorem IsThin.sameCycle (h : IsThin σ τ (rimCorners σ τ s)) (hx : x ∈ rim σ τ (s i))
    (hy : y ∈ rim σ τ (s j)) (hxy : σ.SameCycle x y) : (σ * τ).SameCycle (s i) (s j) := by
  refine SameCycle.trans hx (SameCycle.trans ?_ hy.symm)
  rcases h x ⟨i, hx⟩ y ⟨j, hy⟩ hxy with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .refl _ _
  · exact ⟨1, by rw [zpow_one, Perm.mul_apply, h₂, h₁]⟩
  · exact SameCycle.symm ⟨1, by rw [zpow_one, Perm.mul_apply, h₂, h₁]⟩

/-- A disc with a corner in a set and another one that is not leaves the set. -/
theorem exists_leave (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (hx : x ∈ R) (hw : w ∉ R)
    (h : σ.SameCycle x w) : ∃ e ∈ R, σ.SameCycle x e ∧ σ e ∉ R := by
  obtain ⟨f, n, rfl, h₁, h₂⟩ := exists_isFirst (P := fun x => x ∉ R) (hσ x) h hw
  refine ⟨(σ ^ n) x, ?_, ⟨n, by rw [zpow_natCast]⟩, by rwa [pow_succ', Perm.mul_apply] at h₁⟩
  cases n with
  | zero => exact hx
  | succ n => exact not_not.1 (h₂ n n.lt_succ_self)

/-- Where there is no gap, the disc has one corner in the set, or two next to a boundary. -/
theorem eq_or_of_not_isGap (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (he : e ∈ R) (he' : σ e ∉ R)
    (h : ∀ b, ¬ IsGap σ τ R e b) (hy : y ∈ R) (hey : σ.SameCycle e y) :
    y = e ∨ σ y = e ∧ τ y = y := by
  obtain ⟨b, hb⟩ := exists_isFirst (P := fun x => x ∈ R) (hσ e) (.refl σ e) he
  by_cases hbe : b = e
  · exact Or.inl ((hbe ▸ hb).eq_of_self hey hy)
  by_cases hb' : σ b = e ∧ τ b = b
  · rcases hb.eq_or_eq hb'.1 hey hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hb'
  · exact absurd ⟨he, he', hb, hbe, fun h₁ h₂ => hb' ⟨h₁, h₂⟩⟩ (h b)

/-- **Ribbon graphs without gaps are thin.** -/
theorem IsRims.isThin (h : IsRims σ τ (Set.range s)) (hτ : ∀ x, τ (τ x) = x)
    (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (hR : ∀ e b, ¬ IsGap σ τ (rimCorners σ τ s) e b) :
    IsThin σ τ (rimCorners σ τ s) := by
  intro x hx y hy hxy
  -- no disc has all corners on the rims
  obtain ⟨w, hw, hxw⟩ : ∃ w ∉ rimCorners σ τ s, σ.SameCycle x w := by
    by_contra! hn
    let S : Set ℕ := {z | ∀ w, σ.SameCycle z w → w ∈ rimCorners σ τ s}
    have hS {z : ℕ} (hz : z ∈ S) : τ z ∈ S := by
      by_contra hz'
      simp only [S, Set.mem_ofPred_eq, not_forall] at hz'
      obtain ⟨w, hzw, hw⟩ := hz'
      have h₁ : τ z ∈ rimCorners σ τ s :=
        (hz (σ z) (sameCycle_apply_right.2 (.refl σ z))).imp fun i => (opposite_mem_rim_iff hτ).2
      have h₂ : σ (τ z) ∈ rimCorners σ τ s := (hz z (.refl σ z)).imp fun i => next_mem_rim_iff.2
      obtain ⟨e, he, hze, he'⟩ := exists_leave hσ h₁ hw hzw
      rcases eq_or_of_not_isGap hσ he he' (hR e) h₁ hze.symm with h₃ | ⟨-, h₃⟩
      · exact he' (h₃ ▸ h₂)
      · rw [hτ] at h₃
        exact hw (hz w (h₃ ▸ hzw))
    have hxS : x ∈ S := fun w hw => by_contra fun hw' => hn w hw' hw
    obtain ⟨z, hz, hz'⟩ := h.exists_notMem ⟨x, hxS⟩
      (mem_stabilizer_set.2 fun z => by simp [S, Perm.smul_def, sameCycle_apply_left])
      (mem_stabilizer_set.2 fun z => ⟨fun h => hτ z ▸ hS h, hS⟩)
    obtain ⟨i, hi⟩ := hz z (.refl σ z)
    exact hz' _ ⟨i, rfl⟩ hi
  obtain ⟨e, he, hxe, he'⟩ := exists_leave hσ hx hw hxw
  have key {y : ℕ} (hy : y ∈ rimCorners σ τ s) (h : σ.SameCycle e y) : y = e ∨ σ y = e ∧ τ y = y :=
    eq_or_of_not_isGap hσ he he' (hR e) hy h
  rcases key hx hxe.symm with rfl | h₁ <;> rcases key hy (hxe.symm.trans hxy) with rfl | h₂
  · exact .inl rfl
  · exact .inr (.inr h₂)
  · exact .inr (.inl h₁)
  · exact .inl (σ.injective (h₁.1.trans h₂.1.symm))

/-- **Cutting a disc** keeps a ribbon graph thin. -/
theorem IsThin.cut (hR : IsThin σ τ (rimCorners σ τ s)) (h : IsChord σ τ σ' τ' p q b c)
    (hs : ∀ i, s i ≠ p ∧ s i ≠ q) : IsThin σ' τ' (rimCorners σ' τ' s) := by
  -- an end of the chord on the circles comes after a boundary
  have key {p q b c y : ℕ} (h : IsChord σ τ σ' τ' p q b c) (hs : ∀ i, s i ≠ p ∧ s i ≠ q)
      (hp : p ∈ rimCorners σ' τ' s) (hy : y ∈ rimCorners σ' τ' s) (hyp : y ≠ p) (hyq : y ≠ q)
      (hpy : σ'.SameCycle p y) : σ' y = p ∧ τ' y = y := by
    obtain ⟨-, h₁, h₂, h₃, h₄, -⟩ := h.ne'
    have hby : ¬ σ'.SameCycle b y := fun e =>
      h.separate (hpy.trans (e.symm.trans h.sameCycle_q.symm))
    rcases hR b ((h.p_mem_rimCorners_iff hs).1 hp) y ((h.mem_rimCorners_iff hs hyp hyq).1 hy)
      (h.same.trans (h.sameCycle_old h₂.symm h₄.symm hyp hyq (h.sameCycle_p.symm.trans hpy))) with
      rfl | ⟨rfl, -⟩ | ⟨h₅, h₆⟩
    · exact absurd (.refl _ _) hby
    · rcases h.next_cases h₁.symm h₃.symm with ⟨h₅, -⟩ | ⟨-, h₅⟩ | ⟨-, -, h₅⟩
      · exact absurd (h₅.symm ▸ .refl _ _) hby
      · exact absurd h₅ h.next_b_ne
      · exact absurd ⟨1, by rw [zpow_one, h₅]⟩ hby
    · exact ⟨h.next_eq_p h₅, (h.opposite_of_ne hyp hyq).trans h₆⟩
  have old {x y : ℕ} (hxp : x ≠ p) (hxq : x ≠ q) (hxy : σ'.SameCycle x y)
      (h' : σ x = y ∧ τ x = x) : σ' x = y ∧ τ' x = x := by
    obtain ⟨rfl, h₁⟩ := h'
    refine ⟨?_, (h.opposite_of_ne hxp hxq).trans h₁⟩
    rcases h.next_cases hxp hxq with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨-, -, h₃⟩
    · rw [← sameCycle_apply_left, h₂, h₃] at hxy
      exact absurd (hxy.trans h.sameCycle_q.symm) h.separate
    · rw [← sameCycle_apply_left, h₂, h₃] at hxy
      exact absurd (h.sameCycle_p.trans hxy.symm) h.separate
    · exact h₃
  have hs' (i : ι) : s i ≠ q ∧ s i ≠ p := (hs i).symm
  intro x hx y hy hxy
  by_cases hxp : x = p
  · subst hxp
    by_cases hyp : y = x
    · exact .inl hyp.symm
    · exact .inr (.inr (key h hs hx hy hyp (fun e => h.separate (e ▸ hxy)) hxy))
  by_cases hxq : x = q
  · subst hxq
    by_cases hyq : y = x
    · exact .inl hyq.symm
    · exact .inr (.inr (key h.symm hs' hx hy hyq (fun e => h.separate (e ▸ hxy.symm)) hxy))
  by_cases hyp : y = p
  · subst hyp
    exact .inr (.inl (key h hs hy hx hxp hxq hxy.symm))
  by_cases hyq : y = q
  · subst hyq
    exact .inr (.inl (key h.symm hs' hy hx hxq hxp hxy.symm))
  exact (hR x ((h.mem_rimCorners_iff hs hxp hxq).1 hx) y ((h.mem_rimCorners_iff hs hyp hyq).1 hy)
    (h.sameCycle_old hxp hxq hyp hyq hxy)).imp_right
      (.imp (old hxp hxq hxy) (old hyp hyq hxy.symm))

end FurtherNotions.CircleCap
