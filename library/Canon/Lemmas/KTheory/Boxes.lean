/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.Compact

/-!
# Groups attached to the closed boxes of a finite dimensional real space

Suppose that every closed box carries a sequence of groups, with restrictions to smaller boxes,
such that classes on the two halves of a box that agree on the common face come from the box, a
class that dies on both halves vanishes when the next group of a half maps onto that of the face,
and a class that dies at a point dies near it.  If near every point there are subgroups that
restrict bijectively to all points, then every restriction to a point is bijective.

## Main results

* `KTheory.box_induction`: a property of boxes holds when it holds for the small boxes and is
  inherited from the two halves.
* `KTheory.IsBoxSystem.bijective_res`: restriction to a point is bijective.
-/

open Function Set
open scoped Topology

namespace KTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A box with short sides lies in the ball round a corner. -/
theorem Icc_subset_ball {a b : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ i, b i - a i < δ) :
    Icc a b ⊆ Metric.ball a δ := fun x hx => by
  refine (dist_pi_lt_iff hδ).2 fun i => ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hx.1 i))]
  linarith [hx.2 i, h i]

/-- **A property of the boxes in a given box holds for all of them when it holds for the small
ones and passes from two halves to their union.** -/
theorem box_induction {a₀ b₀ : ι → ℝ} {P : (ι → ℝ) → (ι → ℝ) → Prop}
    (small : ∀ q ∈ Icc a₀ b₀, ∃ W ∈ 𝓝 q, ∀ a b, a₀ ≤ a → a ≤ b → b ≤ b₀ → Icc a b ⊆ W → P a b)
    (union : ∀ a b i c, a₀ ≤ a → a ≤ b → b ≤ b₀ → a i < c → c < b i →
      P a (update b i c) → P (update a i c) b → P a b)
    {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀) : P a b := by
  choose! W hW hPW using small
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc : IsCompact (Icc a₀ b₀))
    (c := fun q : Icc a₀ b₀ => interior (W q)) (fun _ => isOpen_interior)
    (fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, mem_interior_iff_mem_nhds.2 (hW q hq)⟩)
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  suffices H : ∀ m : ℕ, ∀ a b : ι → ℝ, a₀ ≤ a → a ≤ b → b ≤ b₀ →
      ∑ i, ⌊(b i - a i) / r⌋₊ = m → P a b from H _ a b h₁ h₂ h₃ rfl
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro a b ha hab hb hm
  by_cases hs : ∀ i, b i - a i < δ
  · obtain ⟨⟨q, hq⟩, hqW⟩ := hball a ⟨ha, hab.trans hb⟩
    exact hPW q hq a b ha hab hb ((Icc_subset_ball hδ hs).trans (hqW.trans interior_subset))
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  have hri : a i < a i + r := lt_add_of_pos_right _ hr
  have hir : a i + r < b i := by linarith [show r + r = δ from add_halves δ]
  have hb' : update b i (a i + r) ≤ b := update_le_self_iff.2 hir.le
  have ha' : a ≤ update a i (a i + r) := le_update_self_iff.2 hri.le
  have hfl : ∀ x y : ℝ, y ≤ b i - a i → x = b i - a i - y → r ≤ y →
      ⌊x / r⌋₊ < ⌊(b i - a i) / r⌋₊ := fun x y hy hx hry => by
    have h : 2 ≤ (b i - a i) / r := by
      rw [le_div_iff₀ hr]
      linarith [show r + r = δ from add_halves δ]
    calc ⌊x / r⌋₊ ≤ ⌊(b i - a i) / r - (1 : ℕ)⌋₊ := Nat.floor_mono (by
          rw [Nat.cast_one, le_sub_iff_add_le, div_add_one hr.ne']
          exact div_le_div_of_nonneg_right (by linarith) hr.le)
      _ = ⌊(b i - a i) / r⌋₊ - 1 := Nat.floor_sub_natCast _ _
      _ < ⌊(b i - a i) / r⌋₊ := Nat.sub_lt (Nat.floor_pos.2 (by linarith)) one_pos
  have hlt : ∀ a' b' : ι → ℝ, (∀ k ≠ i, a' k = a k ∧ b' k = b k) →
      ⌊(b' i - a' i) / r⌋₊ < ⌊(b i - a i) / r⌋₊ →
        ∑ k, ⌊(b' k - a' k) / r⌋₊ < m := fun a' b' h h' => hm ▸ by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, h'⟩
    rcases eq_or_ne k i with rfl | hk
    · exact h'.le
    · rw [(h k hk).1, (h k hk).2]
  refine union a b i (a i + r) ha hab hb hri hir
    (ih _ (hlt a (update b i (a i + r)) (fun k hk => ⟨rfl, update_of_ne hk _ _⟩) ?_) a _ ha
      (le_update_iff.2 ⟨hri.le, fun k _ => hab k⟩) (hb'.trans hb) rfl)
    (ih _ (hlt (update a i (a i + r)) b (fun k hk => ⟨update_of_ne hk _ _, rfl⟩) ?_) _ b
      (ha.trans ha') (update_le_iff.2 ⟨hir.le, fun k _ => hab k⟩) hb rfl)
  · exact hfl _ (b i - a i - r) (by linarith) (by rw [update_self]; ring)
      (by linarith [show r + r = δ from add_halves δ])
  · exact hfl _ r (by linarith) (by rw [update_self]; ring) le_rfl

variable {K : ℕ → (ι → ℝ) → (ι → ℝ) → Type*} [∀ j a b, AddCommGroup (K j a b)]

variable (K) in
/-- Restriction maps of groups of boxes, compatible with composition. -/
structure BoxRestriction where
  /-- The restriction to a smaller box. -/
  res : ∀ {j : ℕ} {a b a' b' : ι → ℝ}, a ≤ a' → b' ≤ b → K j a b →+ K j a' b'
  /-- Restriction to the same box is the identity. -/
  res_self : ∀ {j : ℕ} {a b : ι → ℝ} (x : K j a b), res le_rfl le_rfl x = x
  /-- Restrictions compose. -/
  res_res : ∀ {j : ℕ} {a b a' b' a'' b'' : ι → ℝ} (h₁ : a ≤ a') (h₂ : b' ≤ b) (h₁' : a' ≤ a'')
    (h₂' : b'' ≤ b') (x : K j a b), res h₁' h₂' (res h₁ h₂ x) =
      res (h₁.trans h₁') (h₂'.trans h₂) x

/-- Restrictions of groups of boxes inside a given box satisfy the gluing, the vanishing and the
continuity that a cohomology theory of closed boxes has. -/
structure IsBoxSystem (R : BoxRestriction K) (a₀ b₀ : ι → ℝ) : Prop where
  /-- Classes on the halves that agree on the face come from the box. -/
  exists_glue : ∀ {j} {a b : ι → ℝ} {i : ι} {c : ℝ}, a₀ ≤ a → a ≤ b → b ≤ b₀ →
    ∀ (hl : a i ≤ c) (hu : c ≤ b i) (x₁ : K j a (update b i c)) (x₂ : K j (update a i c) b),
      R.res (a' := update a i c) (b' := update b i c) (le_update_self_iff.2 hl) le_rfl x₁ =
        R.res (a' := update a i c) (b' := update b i c) le_rfl (update_le_self_iff.2 hu) x₂ →
      ∃ x, R.res le_rfl (update_le_self_iff.2 hu) x = x₁ ∧
        R.res (le_update_self_iff.2 hl) le_rfl x = x₂
  /-- A class that dies on both halves vanishes, when a half maps onto the face one degree up. -/
  eq_zero : ∀ {j} {a b : ι → ℝ} {i : ι} {c : ℝ}, a₀ ≤ a → a ≤ b → b ≤ b₀ →
    ∀ (hl : a i ≤ c) (hu : c ≤ b i) (x : K j a b),
      Surjective (R.res (j := j + 1) (a := a) (b := update b i c) (a' := update a i c)
        (b' := update b i c) (le_update_self_iff.2 hl) le_rfl) →
      R.res le_rfl (update_le_self_iff.2 hu) x = 0 →
      R.res (le_update_self_iff.2 hl) le_rfl x = 0 → x = 0
  /-- A class that dies at a point dies near it. -/
  exists_nhds : ∀ {j} {a b q : ι → ℝ}, a₀ ≤ a → b ≤ b₀ → ∀ (ha : a ≤ q) (hb : q ≤ b)
    (x : K j a b), R.res ha hb x = 0 → ∃ W ∈ 𝓝 q, ∀ a' b' (h₁ : a ≤ a') (_ : a' ≤ b')
      (h₃ : b' ≤ b), Icc a' b' ⊆ W → R.res h₁ h₃ x = 0

variable {a₀ b₀ : ι → ℝ}
  {R : BoxRestriction K}

variable (R) in
/-- Near the point `q` there are subgroups, kept by the restrictions, that restrict bijectively
to every point. -/
def SplitsNear (a₀ b₀ q : ι → ℝ) : Prop :=
  ∃ W ∈ 𝓝 q, ∃ S : ∀ j a b, AddSubgroup (K j a b),
    (∀ j a b a' b' (h₁ : a ≤ a') (h₂ : b' ≤ b) (x : K j a b), x ∈ S j a b →
      R.res h₁ h₂ x ∈ S j a' b') ∧
    ∀ j a b p (_ : a₀ ≤ a) (ha : a ≤ p) (hb : p ≤ b) (_ : b ≤ b₀), Icc a b ⊆ W →
      Bijective fun s : S j a b => R.res ha hb (s : K j a b)

variable (R) in
/-- Restriction to every point of the box is bijective. -/
def IsPointwise (a b : ι → ℝ) : Prop :=
  ∀ j p (ha : a ≤ p) (hb : p ≤ b), Bijective (R.res (j := j) (a' := p) (b' := p) ha hb)

omit [Fintype ι] [DecidableEq ι] in
/-- A class of a subgroup that restricts bijectively to a point is determined there. -/
theorem BoxRestriction.eq_of_res_eq {j : ℕ} {a b p : ι → ℝ} (S : AddSubgroup (K j a b)) {ha : a ≤ p}
    {hb : p ≤ b} (hS : Bijective fun s : S => R.res ha hb (s : K j a b)) {x y : K j a b}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : R.res ha hb x = R.res ha hb y) : x = y :=
  congrArg Subtype.val (hS.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

namespace IsBoxSystem

variable (h : IsBoxSystem R a₀ b₀)

include h

/-- **Inside a neighbourhood with split subgroups every class is in the subgroup.** -/
theorem mem_of_splits {W : Set (ι → ℝ)} {S : ∀ j a b, AddSubgroup (K j a b)}
    (hS : ∀ j a b a' b' (h₁ : a ≤ a') (h₂ : b' ≤ b) (x : K j a b), x ∈ S j a b →
      R.res h₁ h₂ x ∈ S j a' b')
    (hb : ∀ j a b p (_ : a₀ ≤ a) (ha : a ≤ p) (hb : p ≤ b) (_ : b ≤ b₀), Icc a b ⊆ W →
      Bijective fun s : S j a b => R.res ha hb (s : K j a b))
    (T : Finset ι) {j : ℕ} {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀)
    (hW : Icc a b ⊆ W) (hT : ∀ i ∉ T, a i = b i) (x : K j a b) : x ∈ S j a b := by
  induction T using Finset.strongInduction generalizing j a b with | _ T ih => ?_
  let P : (ι → ℝ) → (ι → ℝ) → Prop := fun a' b' => ∀ (l₁ : a ≤ a') (l₃ : b' ≤ b),
    R.res l₁ l₃ x ∈ S j a' b'
  suffices P a b by simpa only [R.res_self] using this le_rfl le_rfl
  refine box_induction (a₀ := a) (b₀ := b) (P := P) (fun q hq => ?_) ?_ le_rfl h₂ le_rfl
  · obtain ⟨s, hs⟩ := (hb j a b q h₁ hq.1 hq.2 h₃ hW).2 (R.res hq.1 hq.2 x)
    obtain ⟨V, hV, hVz⟩ := h.exists_nhds h₁ h₃ hq.1 hq.2 (x - (s : K j a b)) (by
      rw [map_sub, sub_eq_zero]
      exact hs.symm)
    refine ⟨V, hV, fun a' b' l₁ l₂ l₃ hsub m₁ m₃ => ?_⟩
    have := hVz a' b' m₁ l₂ m₃ hsub
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    exact hS _ _ _ _ _ _ _ _ s.2
  intro a' b' i c l₁ l₂ l₃ hl hu hP₁ hP₂ m₁ m₃
  have hiT : i ∈ T := by
    by_contra hi
    linarith [l₁ i, l₃ i, hT i hi]
  have g₁ : a' ≤ update a' i c := le_update_self_iff.2 hl.le
  have g₃ : update b' i c ≤ b' := update_le_self_iff.2 hu.le
  have g₂ : a' ≤ update b' i c := le_update_iff.2 ⟨hl.le, fun k _ => l₂ k⟩
  have g₄ : update a' i c ≤ b' := update_le_iff.2 ⟨hu.le, fun k _ => l₂ k⟩
  have hface : update a' i c ≤ update b' i c := update_le_update_iff.2 ⟨le_rfl, fun k _ => l₂ k⟩
  have hWsub : Icc a' b' ⊆ W := (Icc_subset_Icc l₁ l₃).trans hW
  have e₁ : a₀ ≤ a' := h₁.trans l₁
  have e₃ : b' ≤ b₀ := l₃.trans h₃
  -- the class of the subgroup with the value of `x` at a point of the face
  obtain ⟨s, hs⟩ := (hb j a' b' (update a' i c) e₁ g₁ g₄ e₃ hWsub).2
    (R.res g₁ g₄ (R.res m₁ m₃ x))
  have hs₁ : R.res le_rfl g₃ (R.res m₁ m₃ x) = R.res le_rfl g₃ (s : K j a' b') := by
    refine R.eq_of_res_eq _ (hb j a' (update b' i c) (update a' i c) e₁ g₁ hface (g₃.trans e₃)
      ((Icc_subset_Icc le_rfl g₃).trans hWsub)) ?_ (hS _ _ _ _ _ _ _ _ s.2) ?_
    · rw [R.res_res]
      exact hP₁ _ _
    · simp only [R.res_res] at hs ⊢
      exact hs.symm
  have hs₂ : R.res g₁ le_rfl (R.res m₁ m₃ x) = R.res g₁ le_rfl (s : K j a' b') := by
    refine R.eq_of_res_eq _ (hb j (update a' i c) b' (update a' i c) (e₁.trans g₁) le_rfl g₄ e₃
      ((Icc_subset_Icc g₁ le_rfl).trans hWsub)) ?_ (hS _ _ _ _ _ _ _ _ s.2) ?_
    · rw [R.res_res]
      exact hP₂ _ _
    · simp only [R.res_res] at hs ⊢
      exact hs.symm
  suffices R.res m₁ m₃ x = s by rw [this]; exact s.2
  rw [← sub_eq_zero]
  refine h.eq_zero e₁ l₂ e₃ hl.le hu.le _ (fun y => ?_) (by rw [map_sub, hs₁, sub_self])
    (by rw [map_sub, hs₂, sub_self])
  -- the face is smaller, so its classes are in the subgroup
  have hy : y ∈ S (j + 1) (update a' i c) (update b' i c) :=
    ih (T.erase i) (Finset.erase_ssubset hiT) (e₁.trans g₁) hface (g₃.trans e₃)
      ((Icc_subset_Icc g₁ g₃).trans hWsub) (fun k hk => by
        rcases eq_or_ne k i with rfl | hki
        · simp
        · have hkT : k ∉ T := fun hkT => hk (Finset.mem_erase.2 ⟨hki, hkT⟩)
          rw [update_of_ne hki, update_of_ne hki]
          linarith [l₁ k, l₃ k, l₂ k, hT k hkT]) y
  obtain ⟨t, ht⟩ := (hb (j + 1) a' (update b' i c) (update a' i c) e₁ g₁ hface (g₃.trans e₃)
    ((Icc_subset_Icc le_rfl g₃).trans hWsub)).2 (R.res le_rfl hface y)
  refine ⟨t, R.eq_of_res_eq _ (hb (j + 1) (update a' i c) (update b' i c) (update a' i c)
    (e₁.trans g₁) le_rfl hface (g₃.trans e₃) ((Icc_subset_Icc g₁ g₃).trans hWsub))
    (hS _ _ _ _ _ _ _ _ t.2) hy ?_⟩
  rw [R.res_res]
  exact ht

/-- A box in a neighbourhood with split subgroups restricts bijectively to its points. -/
theorem isPointwise_of_splits {W : Set (ι → ℝ)} {S : ∀ j a b, AddSubgroup (K j a b)}
    (hS : ∀ j a b a' b' (h₁ : a ≤ a') (h₂ : b' ≤ b) (x : K j a b), x ∈ S j a b →
      R.res h₁ h₂ x ∈ S j a' b')
    (hb : ∀ j a b p (_ : a₀ ≤ a) (ha : a ≤ p) (hb : p ≤ b) (_ : b ≤ b₀), Icc a b ⊆ W →
      Bijective fun s : S j a b => R.res ha hb (s : K j a b))
    {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀) (hW : Icc a b ⊆ W) :
    IsPointwise R a b := fun j p ha hp => by
  have hmem : ∀ x : K j a b, x ∈ S j a b := h.mem_of_splits hS hb Finset.univ h₁ h₂ h₃ hW
    (fun i hi => absurd (Finset.mem_univ i) hi)
  obtain ⟨hi, hs⟩ := hb j a b p h₁ ha hp h₃ hW
  exact ⟨fun x y hxy => congrArg Subtype.val (hi (a₁ := ⟨x, hmem x⟩) (a₂ := ⟨y, hmem y⟩) hxy),
    fun z => (hs z).imp' Subtype.val fun _ => id⟩

omit [Fintype ι] in
/-- A box whose halves and face restrict bijectively to their points does so. -/
theorem isPointwise_union {a b : ι → ℝ} {i : ι} {c : ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀)
    (hl : a i ≤ c) (hu : c ≤ b i) (P₁ : IsPointwise R a (update b i c))
    (P₂ : IsPointwise R (update a i c) b)
    (P₀ : IsPointwise R (update a i c) (update b i c)) : IsPointwise R a b := by
  intro j p ha hp
  have g₁ : a ≤ update a i c := le_update_self_iff.2 hl
  have g₃ : update b i c ≤ b := update_le_self_iff.2 hu
  have g₄ : update a i c ≤ b := update_le_iff.2 ⟨hu, fun k _ => h₂ k⟩
  have hface : update a i c ≤ update b i c := update_le_update_iff.2 ⟨le_rfl, fun k _ => h₂ k⟩
  -- restriction to the point `update a i c` of the face is injective on the classes of the box
  have hinj : ∀ x : K j a b, R.res g₁ g₄ x = 0 → x = 0 := fun x hx => by
    refine h.eq_zero h₁ h₂ h₃ hl hu x (fun y => ?_) ((P₁ j _ g₁ hface).1 ?_)
      ((P₂ j _ le_rfl g₄).1 ?_)
    · obtain ⟨t, ht⟩ := (P₁ (j + 1) _ g₁ hface).2 (R.res le_rfl hface y)
      refine ⟨t, (P₀ (j + 1) _ le_rfl hface).1 ?_⟩
      rw [R.res_res]
      exact ht
    · rw [R.res_res, hx, map_zero]
    · rw [R.res_res, hx, map_zero]
  -- a class of a half with a given value at a point of the half extends
  have hext₁ : ∀ x₁ : K j a (update b i c), ∃ x, R.res le_rfl g₃ x = x₁ := fun x₁ => by
    obtain ⟨x₂, hx₂⟩ := (P₂ j _ le_rfl g₄).2 (R.res g₁ hface x₁)
    obtain ⟨x, hx, -⟩ := h.exists_glue h₁ h₂ h₃ hl hu x₁ x₂
      ((P₀ j _ le_rfl hface).1 (by rw [R.res_res, R.res_res]; exact hx₂.symm))
    exact ⟨x, hx⟩
  have hext₂ : ∀ x₂ : K j (update a i c) b, ∃ x, R.res g₁ le_rfl x = x₂ := fun x₂ => by
    obtain ⟨x₁, hx₁⟩ := (P₁ j _ g₁ hface).2 (R.res le_rfl g₄ x₂)
    obtain ⟨x, -, hx⟩ := h.exists_glue h₁ h₂ h₃ hl hu x₁ x₂
      ((P₀ j _ le_rfl hface).1 (by rw [R.res_res, R.res_res]; exact hx₁))
    exact ⟨x, hx⟩
  rcases le_total (p i) c with hpc | hpc
  · have hp' : p ≤ update b i c := le_update_iff.2 ⟨hpc, fun k _ => hp k⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => hinj x ?_, fun z => ?_⟩
    · have h0 : R.res le_rfl g₃ x = 0 := (P₁ j p ha hp').1 (by rw [R.res_res, map_zero]; exact hx)
      rw [← R.res_res le_rfl g₃ g₁ hface, h0, map_zero]
    · obtain ⟨x₁, hx₁⟩ := (P₁ j p ha hp').2 z
      obtain ⟨x, rfl⟩ := hext₁ x₁
      exact ⟨x, by rw [← hx₁, R.res_res]⟩
  · have ha' : update a i c ≤ p := update_le_iff.2 ⟨hpc, fun k _ => ha k⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => hinj x ?_, fun z => ?_⟩
    · have h0 : R.res g₁ le_rfl x = 0 := (P₂ j p ha' hp).1 (by rw [R.res_res, map_zero]; exact hx)
      rw [← R.res_res g₁ le_rfl le_rfl g₄, h0, map_zero]
    · obtain ⟨x₂, hx₂⟩ := (P₂ j p ha' hp).2 z
      obtain ⟨x, rfl⟩ := hext₂ x₂
      exact ⟨x, by rw [← hx₂, R.res_res]⟩

/-- **If there are split subgroups near every point, restriction to every point is bijective.** -/
theorem bijective_res (hsplit : ∀ q ∈ Icc a₀ b₀, SplitsNear R a₀ b₀ q) {a b : ι → ℝ}
    (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀) : IsPointwise R a b := by
  suffices H : ∀ T : Finset ι, ∀ a b : ι → ℝ, a₀ ≤ a → a ≤ b → b ≤ b₀ → (∀ i ∉ T, a i = b i) →
      IsPointwise R a b from
    H Finset.univ a b h₁ h₂ h₃ fun i hi => absurd (Finset.mem_univ i) hi
  intro T
  induction T using Finset.strongInduction with | _ T ih => ?_
  intro a b l₁ l₂ l₃ hT
  refine box_induction (a₀ := a₀) (b₀ := b₀)
    (P := fun a b => (∀ i ∉ T, a i = b i) → IsPointwise R a b)
    (fun q hq => ?_) ?_ l₁ l₂ l₃ hT
  · obtain ⟨W, hW, S, hS, hb⟩ := hsplit q hq
    exact ⟨W, hW, fun a b m₁ m₂ m₃ hsub _ => h.isPointwise_of_splits hS hb m₁ m₂ m₃ hsub⟩
  intro a b i c m₁ m₂ m₃ hl hu hP₁ hP₂ hT
  have hiT : i ∈ T := by
    by_contra hi
    linarith [hT i hi]
  have hout : ∀ k ∉ T, k ≠ i := fun k hk hki => hk (hki ▸ hiT)
  refine h.isPointwise_union m₁ m₂ m₃ hl.le hu.le
    (hP₁ fun k hk => by rw [update_of_ne (hout k hk), hT k hk])
    (hP₂ fun k hk => by rw [update_of_ne (hout k hk), hT k hk])
    (ih (T.erase i) (Finset.erase_ssubset hiT) _ _ (m₁.trans (le_update_self_iff.2 hl.le))
      (update_le_update_iff.2 ⟨le_rfl, fun k _ => m₂ k⟩)
      ((update_le_self_iff.2 hu.le).trans m₃) fun k hk => ?_)
  rcases eq_or_ne k i with rfl | hki
  · simp
  · have hkT : k ∉ T := fun hkT => hk (Finset.mem_erase.2 ⟨hki, hkT⟩)
    rw [update_of_ne hki, update_of_ne hki, hT k hkT]

end IsBoxSystem

end KTheory
