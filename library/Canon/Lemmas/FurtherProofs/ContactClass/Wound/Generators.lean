/-
Lemmas only: the generators of the lower circles and the wound family of a winding frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump

/-!
# The generators of the wound family

Over each generator of the lower circles and the cores of a winding frame, and for each `k < n`,
the longitude that winds `n` times forth and back has two generators: the falling and the
returning longitude are at the angle of the meridian's point once after `k` full turns.  All other
generators of the lower circles and the wound family are generators of the lower circles and the
longitude, off the band of the meridian.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.turnsAt`: the turns of the longitude at these crossings.
* `FloerAnalysis.Surgery.WindingFrame.fallTuple`, `returnTuple`: the two generators.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isCrossingTuple_wound_iff`: the generators.
* `FloerAnalysis.Surgery.WindingFrame.fallTuple_inj`, `returnTuple_inj`,
  `fallTuple_ne_returnTuple`: they are different.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The turns after which a longitude falling from `s₀` is at the angle of `u`, with `k` of them
full. -/
def turnsAt (u : Circle) (k : ℕ) : ℝ :=
  (F.s₀ - coreLevel F.s₀ u) / (2 * π) + k

/-- The generator over `σ` on the falling longitude after `k` full turns. -/
def fallTuple (n : ℕ) (σ : Fin d → Circle) (k : ℕ) : Fin d → Circle :=
  update σ F.μ (Circle.exp (fallHeight n (F.turnsAt (σ F.μ) k)))

/-- The generator over `σ` on the returning longitude with `k` full turns left. -/
def returnTuple (n : ℕ) (σ : Fin d → Circle) (k : ℕ) : Fin d → Circle :=
  update σ F.μ (Circle.exp (returnHeight n (F.turnsAt (σ F.μ) k)))

/-- The angle after these turns. -/
theorem sub_turnsAt (u : Circle) (k : ℕ) :
    F.s₀ - 2 * π * F.turnsAt u k = coreLevel F.s₀ u - k * (2 * π) := by
  rw [turnsAt, mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  ring

/-- It is the angle of `u`. -/
theorem exp_turnsAt (u : Circle) (k : ℕ) :
    Circle.exp (F.s₀ - 2 * π * F.turnsAt u k) = u := by
  rw [sub_turnsAt]
  exact (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩).trans (exp_coreLevel _ _)

/-- A point of the meridian's core on a lower circle, at an angle in the period below `s₀`. -/
theorem core_self_mem_iff {i : Fin d} {u : Circle} :
    F.core F.μ u ∈ range (F.lower i) ↔ coreLevel F.s₀ u ∈ F.level F.μ i := by
  conv_lhs => rw [← exp_coreLevel F.s₀ u, F.core_exp]
  exact (F.isRadial F.μ).mem_iff i (_, 0) (by simp)

/-- The levels in a period translated by periods. -/
theorem level_add_mul {j i : Fin d} {q : ℝ} (k : ℤ) :
    q + k * (2 * π) ∈ F.level j i ↔ q ∈ F.level j i := by
  rw [← (F.isRadial j).mem_iff i (q + k * (2 * π), 0) (by simp),
    ← (F.isRadial j).mem_iff i (q, 0) (by simp), (F.isBand j).periodic_int]

/-- The turns at a crossing are not whole. -/
theorem turnsAt_mem {i : Fin d} {u : Circle} (h : F.core F.μ u ∈ range (F.lower i)) (k : ℕ) :
    F.turnsAt u k ∈ Ioo (k : ℝ) (k + 1) := by
  have hπ := Real.two_pi_pos
  obtain ⟨h1, h2⟩ := coreLevel_mem F.s₀ u
  have hne := F.level_ne i (F.core_self_mem_iff.1 h) (-2)
  have h3 : F.s₀ - 2 * π < coreLevel F.s₀ u :=
    lt_of_le_of_ne h1 fun e => hne (by rw [← e]; push_cast; ring)
  have h4 : 0 < (F.s₀ - coreLevel F.s₀ u) / (2 * π) := div_pos (by linarith) hπ
  have h5 : (F.s₀ - coreLevel F.s₀ u) / (2 * π) < 1 := (div_lt_one hπ).2 (by linarith)
  exact ⟨by rw [turnsAt]; linarith, by rw [turnsAt]; linarith⟩

/-- So both heights exist when `k < n`. -/
theorem turnsAt_mem_Ioo {i : Fin d} {u : Circle} (h : F.core F.μ u ∈ range (F.lower i)) {n k : ℕ}
    (hk : k < n) : F.turnsAt u k ∈ Ioo (0 : ℝ) n := by
  obtain ⟨h1, h2⟩ := F.turnsAt_mem h k
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  push_cast at h3
  exact ⟨(Nat.cast_nonneg k).trans_lt h1, h2.trans_le h3⟩

/-- The translates cross the lower circles where the cores do. -/
theorem wound_mem_iff (f : ℝ → ℝ) {j i : Fin d} (hj : j ≠ F.μ) {u : Circle} :
    F.wound f j u ∈ range (F.lower i) ↔ F.core j u ∈ range (F.lower i) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hsm := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  rw [F.wound_exp f hj, F.core_exp, (F.isRadial j).mem_iff i _ hsm,
    (F.isRadial j).mem_iff i (s, 0) (by simp)]

/-- **The generators of the wound family**: two over each generator of the cores and each `k < n`,
and those of the longitude off the band. -/
theorem isCrossingTuple_wound_iff {n : ℕ} {τ : Fin d → Circle} :
    IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift n)) τ ↔
      (∃ σ k, IsCrossingTuple (range ∘ F.lower) F.core σ ∧ k < n ∧
        (τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k)) ∨
      IsCrossingTuple (range ∘ F.lower) F.longFamily τ := by
  have hf := isShift_bumpShift n
  have hπ := Real.two_pi_pos
  have hlong : ∀ j, j ≠ F.μ → F.longFamily j = F.wound (bumpShift n) j := fun j hj => by
    rw [longFamily, wound, update_of_ne hj, update_of_ne hj]
  constructor
  · rintro ⟨p, hp⟩
    have hμ := hp F.μ
    rcases F.wound_cases hf F.μ (τ F.μ) with ⟨h, -⟩ | ⟨-, t, ht, hτ, hw⟩ | ⟨-, -, hw⟩
    · exact absurd rfl h
    · rw [hw] at hμ
      have hL : F.s₀ + bumpShift n t ∈ F.level F.μ (p F.μ) := ((F.isRadial F.μ).mem_iff _ _ ht).1 hμ
      set u := Circle.exp (F.s₀ + bumpShift n t) with hu
      obtain ⟨k, hk⟩ : ∃ k : ℤ, F.s₀ + bumpShift n t = coreLevel F.s₀ u + k * (2 * π) :=
        Circle.exp_eq_exp.1 (exp_coreLevel F.s₀ u).symm
      have hcore : F.core F.μ u ∈ range (F.lower (p F.μ)) :=
        F.core_self_mem_iff.2 ((F.level_add_mul k).1 (hk ▸ hL))
      have hfrac := F.turnsAt_mem hcore 0
      have hv : bumpTurns n t = (F.s₀ - coreLevel F.s₀ u) / (2 * π) - k := by
        rw [bumpShift] at hk
        field_simp
        linarith
      rw [turnsAt, Nat.cast_zero, add_zero] at hfrac
      obtain ⟨h0, hn⟩ := bumpTurns_mem n t
      have hk0 : k ≤ 0 := by
        by_contra hc
        have : (1 : ℝ) ≤ k := by exact_mod_cast not_le.1 hc
        linarith [hfrac.2]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk0) |>.imp fun m hm =>
        (neg_eq_iff_eq_neg.1 hm)
      have hv' : bumpTurns n t = F.turnsAt u m := by
        rw [hv, turnsAt]
        push_cast
        ring
      have hmn : m < n := by
        have h := (F.turnsAt_mem hcore m).1
        rw [← hv'] at h
        exact_mod_cast h.trans_le hn
      refine Or.inl ⟨update τ F.μ u, m, ⟨p, fun j => ?_⟩, hmn, ?_⟩
      · rcases eq_or_ne j F.μ with rfl | hj
        · rw [update_self]
          exact hcore
        · rw [update_of_ne hj]
          exact (F.wound_mem_iff _ hj).1 (hp j)
      · rw [fallTuple, returnTuple, update_self, update_idem, update_idem]
        refine ((bumpTurns_eq_iff (F.turnsAt_mem_Ioo hcore hmn)).1 hv').imp ?_ ?_ <;>
        · intro h
          rw [← h, ← hτ, update_eq_self]
    · refine Or.inr ⟨p, fun j => ?_⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [hw] at hμ
        rwa [longFamily, update_self]
      · rw [hlong j hj]
        exact hp j
  · rintro (⟨σ, k, ⟨p, hp⟩, hk, h⟩ | ⟨p, hp⟩)
    · obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
      obtain ⟨h3, h4⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
      have key : ∀ t : ℝ, |t| < 1 → bumpTurns n t = F.turnsAt (σ F.μ) k →
          IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift n))
            (update σ F.μ (Circle.exp t)) := by
        intro t ht he
        refine ⟨p, fun j => ?_⟩
        rcases eq_or_ne j F.μ with rfl | hj
        · rw [update_self, F.wound_self_exp _ ht, bumpShift, he, ← sub_eq_add_neg, sub_turnsAt]
          refine ((F.isRadial F.μ).mem_iff (p F.μ) (_, t) ht).2 ?_
          have := (F.level_add_mul (-k)).2 (F.core_self_mem_iff.1 (hp F.μ))
          push_cast at this
          simpa [sub_eq_add_neg] using this
        · rw [update_of_ne hj]
          exact (F.wound_mem_iff _ hj).2 (hp j)
      rcases h with rfl | rfl
      · exact key _ (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2
      · exact key _ (abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) h4
    · refine ⟨p, fun j => ?_⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · have hμ := hp F.μ
        rw [longFamily, update_self] at hμ
        rwa [F.wound_self_eq_long hf fun t ht he => ?_]
        rw [he, F.isRadius.apply_exp t (ht.trans hf.lt_one)] at hμ
        exact F.level_ne _ (((F.isRadial F.μ).mem_iff _ _ (ht.trans hf.lt_one)).1 hμ) 0 (by simp)
      · rw [← hlong j hj]
        exact hp j

section Distinct

variable {n : ℕ} {σ σ' : Fin d → Circle} {k k' : ℕ}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
  (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ') (hk : k < n) (hk' : k' < n)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Tuples with the meridian's point at two heights of the band are equal only at one height. -/
theorem update_exp_inj {μ : Fin d} {t t' : ℝ} (ht : t ∈ Ioo 0 (7 / 8)) (ht' : t' ∈ Ioo 0 (7 / 8))
    (h : update σ μ (Circle.exp t) = update σ' μ (Circle.exp t')) :
    t = t' ∧ ∀ j, j ≠ μ → σ j = σ' j := by
  refine ⟨?_, fun j hj => by simpa [hj] using congrFun h j⟩
  have h1 := congrFun h μ
  rw [update_self, update_self] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hπ := Real.pi_gt_three
  have h2 : (m : ℝ) < 1 := by nlinarith [ht.2, ht'.1]
  have h3 : (-1 : ℝ) < m := by nlinarith [ht.1, ht'.2]
  have h4 : m < 1 := by exact_mod_cast h2
  have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
  rw [hm, show m = 0 by omega, Int.cast_zero, zero_mul, add_zero]

include hσ hσ' in
/-- The turns determine the angle and the number of full ones. -/
theorem turnsAt_inj (h : F.turnsAt (σ F.μ) k = F.turnsAt (σ' F.μ) k') :
    σ F.μ = σ' F.μ ∧ k = k' := by
  obtain ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ := hσ, hσ'
  refine ⟨by rw [← F.exp_turnsAt (σ F.μ) k, h, F.exp_turnsAt], ?_⟩
  have h1 := F.turnsAt_mem (hp F.μ) k
  have h2 := F.turnsAt_mem (hp' F.μ) k'
  rw [h] at h1
  have h3 : (k : ℝ) < k' + 1 := h1.1.trans h2.2
  have h4 : (k' : ℝ) < k + 1 := h2.1.trans h1.2
  have h5 : k < k' + 1 := by exact_mod_cast h3
  have h6 : k' < k + 1 := by exact_mod_cast h4
  omega

include hσ hσ' hk hk'

/-- **Different generators on the falling longitude.** -/
theorem fallTuple_inj (h : F.fallTuple n σ k = F.fallTuple n σ' k') : σ = σ' ∧ k = k' := by
  obtain ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ := hσ, hσ'
  obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  obtain ⟨h3, h4⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp' F.μ) hk')
  obtain ⟨h5, h6⟩ := update_exp_inj (Ioo_subset_Ioo_right (by norm_num) h1)
    (Ioo_subset_Ioo_right (by norm_num) h3) h
  obtain ⟨h7, rfl⟩ := F.turnsAt_inj ⟨p, hp⟩ ⟨p', hp'⟩ (h2.symm.trans ((congrArg _ h5).trans h4))
  exact ⟨funext fun j => (eq_or_ne j F.μ).elim (fun e => e ▸ h7) (h6 j), rfl⟩

/-- **Different generators on the returning longitude.** -/
theorem returnTuple_inj (h : F.returnTuple n σ k = F.returnTuple n σ' k') : σ = σ' ∧ k = k' := by
  obtain ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ := hσ, hσ'
  obtain ⟨h1, h2⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  obtain ⟨h3, h4⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp' F.μ) hk')
  obtain ⟨h5, h6⟩ := update_exp_inj (Ioo_subset_Ioo_left (by norm_num) h1)
    (Ioo_subset_Ioo_left (by norm_num) h3) h
  obtain ⟨h7, rfl⟩ := F.turnsAt_inj ⟨p, hp⟩ ⟨p', hp'⟩ (h2.symm.trans ((congrArg _ h5).trans h4))
  exact ⟨funext fun j => (eq_or_ne j F.μ).elim (fun e => e ▸ h7) (h6 j), rfl⟩

/-- The falling and the returning longitude have no common generator. -/
theorem fallTuple_ne_returnTuple : F.fallTuple n σ k ≠ F.returnTuple n σ' k' := by
  obtain ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ := hσ, hσ'
  intro h
  obtain ⟨h1, -⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  obtain ⟨h3, -⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp' F.μ) hk')
  obtain ⟨h5, -⟩ := update_exp_inj (Ioo_subset_Ioo_right (by norm_num) h1)
    (Ioo_subset_Ioo_left (by norm_num) h3) h
  linarith [h1.2, h3.1]

end Distinct

end FloerAnalysis.Surgery.WindingFrame

end
