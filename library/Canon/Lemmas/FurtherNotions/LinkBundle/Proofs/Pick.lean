import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.FamilyMaps
import Canon.Lemmas.FurtherNotions.LinkBundle.Slots

/-!
# Maps of vectors put side by side

Maps of `ℝ^R` side by side, multiplied by numbers, are collar maps, and their maps of vectors are
the maps of vectors side by side.

## Main definitions

* `FurtherNotions.LinkBundle.pick R R' σ`: the map of vectors that picks coordinates.

## Main results

* `FurtherNotions.LinkBundle.vectorMap_spread`: the maps of vectors side by side.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing HigherBord

open scoped ContDiff

noncomputable section

namespace FurtherNotions.LinkBundle

variable {R R' k : ℕ}

/-- The linear map whose coordinate `c` is the coordinate `σ c`, or zero when there is none. -/
def pick (R R' : ℕ) (σ : ℕ → Option ℕ) : (Fin R → ℝ) →L[ℝ] (Fin R' → ℝ) :=
  ContinuousLinearMap.pi fun c => (σ c).elim 0 fun d =>
    if h : d < R then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) ⟨d, h⟩ else 0

/-- The coordinates of a picked vector. -/
theorem pick_apply (σ : ℕ → Option ℕ) (y : Fin R → ℝ) (c : Fin R') :
    pick R R' σ y c = (σ c).elim 0 (extendZero R y) := by
  rw [pick, ContinuousLinearMap.pi_apply]
  cases σ c with
  | none => rfl
  | some d =>
    simp only [Option.elim_some, extendZero]
    split_ifs <;> rfl

/-- The map of vectors of a linear map. -/
theorem vectorMap_linear (L : (Fin R → ℝ) →L[ℝ] (Fin R' → ℝ)) (y : PointVector) :
    vectorMap L y = (extendZero R' (L fun c => y.1 c), extendZero R' (L fun c => y.2 c)) := by
  simp only [vectorMap, ContinuousLinearMap.fderiv]

/-- Which radial coordinate a coordinate is. -/
def radialPick (k c : ℕ) : Option ℕ := if c < k then some c else none

/-- Which body coordinate a coordinate copies, if it lies in the copy `m`. -/
def spreadPick (k m c : ℕ) : Option ℕ :=
  if c < k then none else
    if (slot.symm (c - k)).1 = m then some (k + (slot.symm (c - k)).2) else none

/-- The position in the copy `m` of a body coordinate. -/
def gatherPick (k m c : ℕ) : Option ℕ := if c < k then none else some (k + slot (m, c - k))

/-- The maps `ψ m`, for `m` in the finite set `s`, side by side. -/
def spread (k R' : ℕ) (s : Finset ℕ) (r : ℕ → ℝ) (ψ : ℕ → (Fin R → ℝ) → Fin R → ℝ)
    (y : Fin R' → ℝ) : Fin R' → ℝ :=
  pick R' R' (radialPick k) y +
    ∑ m ∈ s, r m • pick R R' (spreadPick k m) (ψ m (padTo R' R y))

/-- Sequences side by side are vectors side by side. -/
theorem extendZero_spread {s : Finset ℕ} {r : ℕ → ℝ} (hr : ∀ m ∉ s, r m = 0) (hk : k ≤ R')
    (hs : ∀ m ∈ s, ∀ b, k + b < R → k + slot (m, b) < R') (a : ℕ → ℝ) (z : ℕ → Fin R → ℝ) :
    extendZero R' (pick R' R' (radialPick k) (fun c => a c) +
      ∑ m ∈ s, r m • pick R R' (spreadPick k m) (z m)) =
        sideBySide k a r fun m => extendZero R (z m) := by
  funext c
  rcases eq_or_exists_slot k c with hc | ⟨m, b, rfl⟩
  · have hc' : c < R' := hc.trans_le hk
    simp [extendZero, hc', pick_apply, radialPick, spreadPick, hc, sideBySide_of_lt]
  · rw [sideBySide_slot]
    have hkm : ¬ k + slot (m, b) < k := Nat.not_lt.2 (Nat.le_add_right _ _)
    by_cases hc : k + slot (m, b) < R'
    · simp only [extendZero, dif_pos hc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, pick_apply,
        radialPick, spreadPick, if_neg hkm, Nat.add_sub_cancel_left, slot.symm_apply_apply,
        Option.elim_none, zero_add, smul_eq_mul]
      by_cases hm : m ∈ s
      · rw [Finset.sum_eq_single_of_mem m hm fun m' _ hne => by simp [hne.symm]]
        simp [extendZero]
      · rw [hr m hm, zero_mul]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m ≠ m' := fun h => hm (h ▸ hm')
        simp [hne]
    · simp only [extendZero, dif_neg hc]
      by_cases hm : m ∈ s
      · rw [dif_neg fun h => hc (hs m hm b h), mul_zero]
      · rw [hr m hm, zero_mul]

/-- **The maps of vectors side by side.** -/
theorem vectorMap_spread {s : Finset ℕ} {r : ℕ → ℝ} (hr : ∀ m ∉ s, r m = 0) (hk : k ≤ R)
    (hR : R ≤ R') (hs : ∀ m ∈ s, ∀ b, k + b < R → k + slot (m, b) < R')
    {ψ : ℕ → (Fin R → ℝ) → Fin R → ℝ} (hψ : ∀ m ∈ s, Differentiable ℝ (ψ m)) (y : PointVector) :
    vectorMap (spread k R' s r ψ) y =
      (sideBySide k y.1 r fun m => (vectorMap (ψ m) y).1,
        sideBySide k y.2 r fun m => (vectorMap (ψ m) y).2) := by
  have hcut : ∀ e : ℕ → ℝ, padTo R' R (fun c : Fin R' => e c) = fun c : Fin R => e c := fun e =>
    funext fun c => by simp [padTo_apply, extendZero, c.isLt.trans_le hR]
  have hd : fderiv ℝ (spread k R' s r ψ) (fun c : Fin R' => y.1 c) = _ :=
    ((pick R' R' (radialPick k)).hasFDerivAt.add (HasFDerivAt.fun_sum fun m hm =>
      ((pick R R' (spreadPick k m)).hasFDerivAt.comp _ ((hψ m hm _).hasFDerivAt.comp _
        (padTo R' R).hasFDerivAt)).const_smul (r m))).fderiv
  refine Prod.ext ?_ ?_
  · show extendZero R' (spread k R' s r ψ fun c => y.1 c) = _
    simp only [spread, hcut]
    exact extendZero_spread hr (hk.trans hR) hs y.1 fun m => ψ m fun c => y.1 c
  · show extendZero R' (fderiv ℝ (spread k R' s r ψ) (fun c => y.1 c) fun c => y.2 c) = _
    rw [hd]
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, hcut]
    exact extendZero_spread hr (hk.trans hR) hs y.2 fun m =>
      fderiv ℝ (ψ m) (fun c => y.1 c) fun c => y.2 c

/-- Collar maps side by side are a collar map. -/
theorem IsCollarMap.spread {s : Finset ℕ} {r : ℕ → ℝ} {ε : ℝ} (hR : R ≤ R')
    {ψ : ℕ → (Fin R → ℝ) → Fin R → ℝ} (hψ : ∀ m ∈ s, IsCollarMap k ε (ψ m)) :
    IsCollarMap k ε (spread k R' s r ψ) := by
  refine ⟨fun p c hc => ?_, fun p p' hp c hc => ?_⟩
  · simp [LinkBundle.spread, pick_apply, radialPick, spreadPick, hc, extendZero]
  · have hsum : ∀ m ∈ s, pick R R' (spreadPick k m) (ψ m (padTo R' R p)) c =
        pick R R' (spreadPick k m) (ψ m (padTo R' R p')) c := by
      intro m hm
      simp only [pick_apply, spreadPick, if_neg hc.not_gt]
      split_ifs
      · simp only [Option.elim_some, extendZero]
        split_ifs with hb
        · refine (hψ m hm).const _ _ (fun d hd => ?_) _ (Nat.le_add_right _ _)
          have hcut : ∀ p : Fin R' → ℝ, padTo R' R p d = p ⟨d, d.isLt.trans_le hR⟩ := fun p => by
            simp [padTo_apply, extendZero, d.isLt.trans_le hR]
          rw [hcut, hcut] at hd ⊢
          exact hp _ hd
        · rfl
      · rfl
    simp only [LinkBundle.spread, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, pick_apply,
      radialPick, if_neg hc.not_gt, Option.elim_none] at hsum ⊢
    exact congrArg (0 + ·) (Finset.sum_congr rfl fun m hm => congrArg (r m • ·) (hsum m hm))

/-- Smooth families side by side are a smooth family. -/
theorem isSmoothFamily_spread {A : Type} [TopologicalSpace A] {U : Set A} {s : Finset ℕ}
    {r : ℕ → A → ℝ} (hr : ∀ m ∈ s, ContinuousOn (r m) U) {ψ : ℕ → A → (Fin R → ℝ) → Fin R → ℝ}
    (hψ : ∀ m ∈ s, IsSmoothFamily U (ψ m)) :
    IsSmoothFamily U fun a => spread k R' s (fun m => r m a) fun m => ψ m a := by
  have hsum : ∀ t ⊆ s, IsSmoothFamily U fun a (y : Fin R' → ℝ) =>
      ∑ m ∈ t, r m a • pick R R' (spreadPick k m) (ψ m a (padTo R' R y)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => IsSmoothFamily.of_contDiff (f := fun _ => 0) contDiff_const
    | insert m t hm ih =>
      intro ht
      simp only [Finset.sum_insert hm]
      have hms := ht (Finset.mem_insert_self m t)
      exact ((((hψ m hms).comp (IsSmoothFamily.of_contDiff (padTo R' R).contDiff)).comp_left
        (pick R R' (spreadPick k m))).smul (hr m hms)).add
          (ih ((Finset.subset_insert m t).trans ht))
  exact (IsSmoothFamily.of_contDiff (pick R' R' (radialPick k)).contDiff).add
    (hsum s Finset.Subset.rfl)

/-- The copy `m` of vectors side by side, multiplied by the number `t`. -/
def gather (k R m : ℕ) (t : ℝ) : (Fin R → ℝ) →L[ℝ] (Fin R → ℝ) :=
  pick R R (radialPick k) + t • pick R R (gatherPick k m)

/-- Sequences side by side have back the sequence of a copy. -/
theorem extendZero_gather {m : ℕ} {a r : ℕ → ℝ} {y : ℕ → ℕ → ℝ} (hm : r m ≠ 0) (hR : R ≤ R')
    (hs : ∀ b, k + b < R → k + slot (m, b) < R') (ha : ∀ c < k, a c = y m c)
    (hy : ∀ c, R ≤ c → y m c = 0) :
    extendZero R' (gather k R' m (r m)⁻¹ fun c => sideBySide k a r y c) = y m := by
  funext c
  by_cases hc : c < R'
  · simp only [extendZero, dif_pos hc, gather, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
      pick_apply, radialPick, gatherPick]
    by_cases hck : c < k
    · simp [hck, extendZero, hc, sideBySide_of_lt, ha c hck]
    · simp only [if_neg hck, Option.elim_none, Option.elim_some, zero_add, smul_eq_mul, extendZero]
      split_ifs with h
      · rw [sideBySide_slot, inv_mul_cancel_left₀ hm, Nat.add_sub_cancel' (not_lt.1 hck)]
      · rw [mul_zero]
        refine (hy c (not_lt.1 fun hcR => h (hs _ ?_))).symm
        rwa [Nat.add_sub_cancel' (not_lt.1 hck)]
  · simp only [extendZero, dif_neg hc]
    exact (hy c (hR.trans (not_lt.1 hc))).symm

/-- Taking back a copy is a collar map. -/
theorem isCollarMap_gather (k R m : ℕ) (t ε : ℝ) : IsCollarMap k ε (gather k R m t) := by
  refine ⟨fun p c hc => ?_, fun p p' hp c hc => ?_⟩
  · simp [gather, pick_apply, radialPick, gatherPick, hc, extendZero]
  · have h : ∀ d, k ≤ d → extendZero R p d = extendZero R p' d := fun d hd => by
      simp only [extendZero]
      split_ifs with hdR
      · by_contra hne
        exact (hp ⟨d, hdR⟩ hne).1.not_ge hd
      · rfl
    simp [gather, pick_apply, radialPick, gatherPick, hc.not_gt, h _ (Nat.le_add_right _ _)]

/-- Taking back a copy, multiplied by a continuous function, is a smooth family. -/
theorem isSmoothFamily_gather {A : Type} [TopologicalSpace A] {U : Set A} (k R m : ℕ) {t : A → ℝ}
    (ht : ContinuousOn t U) : IsSmoothFamily U fun a => gather k R m (t a) :=
  (IsSmoothFamily.of_contDiff (pick R R (radialPick k)).contDiff).add
    ((IsSmoothFamily.of_contDiff (pick R R (gatherPick k m)).contDiff).smul ht)

end FurtherNotions.LinkBundle
