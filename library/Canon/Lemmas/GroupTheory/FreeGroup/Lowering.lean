import Canon.Lemmas.GroupTheory.FreeGroup.PeakReduction
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finite.Sum
import Mathlib.Data.List.Induction

/-!
# Lowering a path of Whitehead generators

By peak reduction a path of outer automorphisms can be changed, a few steps at a time and without
changing its value, until no weight on it exceeds those of both ends; the pieces exchanged on the
way never rise above the highest weight of the path.

## Main results

* `FreeGroup.exists_lowered`
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

instance [Fintype α] : Finite (WhiteheadMove α) :=
  Finite.of_injective (fun m => (m.set, m.letter)) fun m n h => by
    rcases m with ⟨A, a, _, _⟩
    rcases n with ⟨B, b, _, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl

instance [Fintype α] : Finite (WhiteheadGen α) :=
  Finite.of_surjective
    (fun s : WhiteheadMove α ⊕ letterPerms α => s.elim WhiteheadGen.move WhiteheadGen.perm)
    fun t => match t with
      | .move m => ⟨.inl m, rfl⟩
      | .perm π => ⟨.inr π, rfl⟩

/-- All weights met by a path from `φ` are at most `b`. -/
def Within (V : List (FreeGroup α)) (b : ℕ) : OuterAut α → List (WhiteheadGen α) → Prop
  | φ, [] => weight V φ ≤ b
  | φ, t :: L => weight V φ ≤ b ∧ Within V b (t.outer * φ) L

/-- One exchange of at most six generators for as many of the same value, with all weights of the
two pieces at most `b`. -/
def Swap (V : List (FreeGroup α)) (b : ℕ) (φ : OuterAut α) (L L' : List (WhiteheadGen α)) : Prop :=
  ∃ P A B Q, L = P ++ A ++ Q ∧ L' = P ++ B ++ Q ∧ A.length ≤ 6 ∧ B.length ≤ 6 ∧
    pathOuter A = pathOuter B ∧ Within V b (pathOuter P * φ) A ∧ Within V b (pathOuter P * φ) B

variable {V : List (FreeGroup α)} {b c : ℕ} {φ : OuterAut α}
  {L M P : List (WhiteheadGen α)}

/-- The start of a bounded path is within the bound. -/
theorem Within.head (h : Within V b φ L) : weight V φ ≤ b := by
  cases L with
  | nil => exact h
  | cons t L => exact h.1

/-- A bounded path stays bounded by any larger bound. -/
theorem Within.mono (h : Within V b φ L) (hbc : b ≤ c) : Within V c φ L := by
  induction L generalizing φ with
  | nil => exact le_trans h hbc
  | cons t L ih => exact ⟨h.1.trans hbc, ih h.2⟩

/-- A concatenation is bounded exactly when both parts are. -/
theorem within_append :
    Within V b φ (L ++ M) ↔ Within V b φ L ∧ Within V b (pathOuter L * φ) M := by
  induction L generalizing φ with
  | nil => simpa [Within, pathOuter] using fun h : Within V b φ M => h.head
  | cons t L ih => simp [Within, pathOuter, mul_assoc, ih, and_assoc]

/-- The end of a bounded path is within the bound. -/
theorem Within.last (h : Within V b φ L) : weight V (pathOuter L * φ) ≤ b :=
  (within_append.1 (show Within V b φ (L ++ []) by simpa using h)).2

/-- Every path has some bound. -/
theorem exists_within_bound (V : List (FreeGroup α)) (φ : OuterAut α)
    (L : List (WhiteheadGen α)) : ∃ b, Within V b φ L := by
  induction L generalizing φ with
  | nil => exact ⟨_, le_refl _⟩
  | cons t L ih =>
    obtain ⟨b, hb⟩ := ih (t.outer * φ)
    exact ⟨max b (weight V φ), le_max_right _ _, hb.mono (le_max_left _ _)⟩

/-- An exchange stays one after a common first step. -/
theorem Swap.cons (t : WhiteheadGen α) (h : Swap V b (t.outer * φ) L M) :
    Swap V b φ (t :: L) (t :: M) := by
  obtain ⟨P, A, B, Q, rfl, rfl, hA, hB, he, hWA, hWB⟩ := h
  exact ⟨t :: P, A, B, Q, by simp, by simp, hA, hB, he,
    by simpa [pathOuter, mul_assoc] using hWA, by simpa [pathOuter, mul_assoc] using hWB⟩

/-- Chains of exchanges stay such after a common initial path. -/
theorem swaps_append_left (P : List (WhiteheadGen α))
    (h : Relation.EqvGen (Swap V b (pathOuter P * φ)) L M) :
    Relation.EqvGen (Swap V b φ) (P ++ L) (P ++ M) := by
  induction P generalizing φ with
  | nil => simpa [pathOuter] using h
  | cons t P ih =>
    have h' := ih (φ := t.outer * φ) (by simpa [pathOuter, mul_assoc] using h)
    simp only [List.cons_append]
    generalize P ++ L = L' at h' ⊢
    generalize P ++ M = M' at h' ⊢
    clear ih h
    induction h' with
    | rel _ _ h => exact .rel _ _ (h.cons t)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- An exchange keeps the value of a path. -/
theorem Swap.pathOuter_eq (h : Swap V b φ L M) : pathOuter L = pathOuter M := by
  obtain ⟨P, A, B, Q, rfl, rfl, -, -, he, -, -⟩ := h
  simp [pathOuter_append, he]

/-- Chains of exchanges keep the value of a path. -/
theorem pathOuter_eq_of_swaps (h : Relation.EqvGen (Swap V b φ) L M) :
    pathOuter L = pathOuter M := by
  induction h with
  | rel _ _ h => exact h.pathOuter_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A path linked from one end with intermediate weights below `c + 1` stays within `c`. -/
theorem within_of_below {V : List (FreeGroup α)} {θ : MulAut (FreeGroup α)} {ρ : OuterAut α}
    {L : List (WhiteheadGen α)} (hL : Below (V.map θ) (c + 1) ρ L)
    (h0 : weight V (ρ * toOuter θ) ≤ c)
    (h1 : weight V (pathOuter L * (ρ * toOuter θ)) ≤ c) :
    Within V c (ρ * toOuter θ) L := by
  induction L generalizing ρ with
  | nil => exact h0
  | cons t L ih =>
    rw [pathOuter, mul_assoc, ← mul_assoc t.outer] at h1
    refine ⟨h0, ?_⟩
    rw [← mul_assoc]
    refine ih hL.2 ?_ h1
    by_cases hne : L = []
    · subst hne; simpa [pathOuter] using h1
    · have := hL.1 hne
      rw [weight_map] at this
      omega

/-- The first part of a path below a bound is below it, and so is the weight at the junction of two
non-empty parts. -/
theorem below_append_left {L M : List (WhiteheadGen α)} {b : ℕ} {φ : OuterAut α}
    (h : Below V b φ (L ++ M)) : Below V b φ L ∧
      (L ≠ [] → M ≠ [] → weight V (pathOuter L * φ) < b) := by
  induction L generalizing φ with
  | nil => exact ⟨trivial, fun h => absurd rfl h⟩
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨⟨fun hne => h.1 (by simp [hne]), h1⟩, fun _ hM => ?_⟩
    by_cases hne : L = []
    · subst hne; simpa [pathOuter] using h.1 (by simpa using hM)
    · simpa [pathOuter, mul_assoc] using h2 hne hM

variable [Fintype α]

/-- One round of lowering: a path within `c + 1` with both ends within `c`. -/
theorem exists_lowered_step (L : List (WhiteheadGen α)) (φ : OuterAut α)
    (h : Within V (c + 1) φ L) (hφ : weight V φ ≤ c)
    (hend : weight V (pathOuter L * φ) ≤ c) :
    ∃ L', Within V c φ L' ∧ Relation.EqvGen (Swap V (c + 1) φ) L L' := by
  induction hn : L.length using Nat.strong_induction_on generalizing L φ with | h n ih => ?_
  subst hn
  rcases L with - | ⟨t, L⟩
  · exact ⟨[], hφ, .refl _⟩
  have hv : pathOuter (t :: L) * φ = pathOuter L * (t.outer * φ) := by
    simp [pathOuter, mul_assoc]
  rw [hv] at hend
  by_cases ht : weight V (t.outer * φ) ≤ c
  · obtain ⟨L', hL', hs⟩ := ih L.length (by simp) L _ h.2 ht hend rfl
    exact ⟨t :: L', ⟨hφ, hL'⟩, swaps_append_left [t] (by simpa [pathOuter] using hs)⟩
  rcases L with - | ⟨s, L⟩
  · exact absurd (by simpa [pathOuter] using hend) ht
  -- a peak at the second point
  obtain ⟨θ, hθ⟩ := QuotientGroup.mk'_surjective _ (t.outer * φ)
  have hc1 : weight V (t.outer * φ) = c + 1 := le_antisymm h.2.1 (by omega)
  have e1 : t.symm.outer * toOuter θ = φ := by
    rw [hθ, WhiteheadGen.outer_symm, inv_mul_cancel_left]
  have e2 : s.outer * toOuter θ = s.outer * (t.outer * φ) := by rw [hθ]
  have hw1 : weight (V.map θ) 1 = c + 1 := by rw [weight_map, one_mul, hθ, hc1]
  have hs' : weight V (s.outer * (t.outer * φ)) ≤ c + 1 := h.2.2.head
  obtain ⟨ρ, hρ6, hρe, hρb⟩ := WhiteheadGen.linked_of_le (V := V.map θ) t.symm s
    (by rw [weight_map, e1, hw1]; omega) (by rw [weight_map, e2, hw1]; exact hs')
    (by rw [weight_map, weight_map, e1, e2, hw1]; omega)
  rw [hw1] at hρb
  have hρv : pathOuter ρ * φ = s.outer * (t.outer * φ) := by
    rw [← e1, ← mul_assoc, hρe, e2, e1]
  have hρv' : pathOuter ρ = pathOuter [t, s] := by
    simpa [pathOuter, ← mul_assoc] using congrArg (· * φ⁻¹) hρv
  have hpair : Within V (c + 1) φ [t, s] :=
    ⟨by omega, hc1.le, by simpa [Within] using hs'⟩
  have hL2 : Within V (c + 1) (s.outer * (t.outer * φ)) L := h.2.2
  have hendL : weight V (pathOuter L * (s.outer * (t.outer * φ))) ≤ c := by
    simpa [pathOuter, mul_assoc] using hend
  rcases ρ.eq_nil_or_concat' with rfl | ⟨ρ', r, rfl⟩
  · obtain ⟨L', hL', hs⟩ := ih L.length (by simp) L φ (by
      rwa [show s.outer * (t.outer * φ) = φ by simpa [pathOuter] using hρv.symm] at hL2) hφ
      (by rwa [show s.outer * (t.outer * φ) = φ by simpa [pathOuter] using hρv.symm] at hendL) rfl
    refine ⟨L', hL', .trans _ L _ (.rel _ _ ⟨[], [t, s], [], L, by simp, by simp, by simp,
      by simp, hρv'.symm, by simpa [pathOuter] using hpair,
      by simpa [pathOuter, Within] using (show weight V φ ≤ c + 1 by omega)⟩) hs⟩
  obtain ⟨hb', hmid⟩ := below_append_left hρb
  have hmid' : weight V (pathOuter ρ' * φ) ≤ c := by
    by_cases hne : ρ' = []
    · subst hne; simpa [pathOuter] using hφ
    · have := hmid hne (by simp)
      rw [weight_map, mul_assoc, e1] at this
      omega
  have hρ' : Within V c φ ρ' := by
    rw [← e1] at hmid' ⊢
    exact within_of_below hb' (by rwa [e1]) hmid'
  have hr : r.outer * (pathOuter ρ' * φ) = s.outer * (t.outer * φ) := by
    simpa [pathOuter_append, pathOuter, mul_assoc] using hρv
  have hrest : Within V (c + 1) (pathOuter ρ' * φ) (r :: L) :=
    ⟨by omega, by rw [hr]; exact hL2⟩
  obtain ⟨L', hL', hs⟩ := ih (r :: L).length (by simp) (r :: L) _ hrest hmid'
    (by rw [show pathOuter (r :: L) = pathOuter L * r.outer from rfl, mul_assoc, hr]
        exact hendL) rfl
  refine ⟨ρ' ++ L', within_append.2 ⟨hρ', hL'⟩, .trans _ (ρ' ++ r :: L) _ (.rel _ _
    ⟨[], [t, s], ρ' ++ [r], L, by simp, by simp, by simp, hρ6, hρv'.symm,
      by simpa [pathOuter] using hpair, ?_⟩) (swaps_append_left ρ' hs)⟩
  rw [pathOuter, one_mul]
  exact within_append.2 ⟨hρ'.mono (by omega), ⟨by omega, by
    simpa [Within, hr] using hs'⟩⟩

omit [Fintype α] in
/-- An exchange under a bound is one under any larger bound. -/
theorem Swap.mono (h : Swap V b φ L M) (hbc : b ≤ c) : Swap V c φ L M :=
  let ⟨P, A, B, Q, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨P, A, B, Q, h1, h2, h3, h4, h5, h6.mono hbc, h7.mono hbc⟩

/-- A path is changed by exchanges within its own bound into one within any bound of both its
ends. -/
theorem exists_lowered (L : List (WhiteheadGen α)) (h : Within V b φ L) (hφ : weight V φ ≤ c)
    (hend : weight V (pathOuter L * φ) ≤ c) :
    ∃ L', Within V c φ L' ∧ Relation.EqvGen (Swap V b φ) L L' := by
  induction b generalizing L with
  | zero => exact ⟨L, h.mono (Nat.zero_le _), .refl _⟩
  | succ d ih =>
    by_cases hcd : d + 1 ≤ c
    · exact ⟨L, h.mono hcd, .refl _⟩
    obtain ⟨L₁, h₁, hs₁⟩ := exists_lowered_step L φ h (by omega) (by omega)
    rw [pathOuter_eq_of_swaps hs₁] at hend
    obtain ⟨L', hL', hs⟩ := ih L₁ h₁ hend
    exact ⟨L', hL', hs₁.trans _ _ _
      (Relation.EqvGen.mono (fun _ _ h' => Swap.mono h' d.le_succ) _ _ hs)⟩

end FreeGroup
