/-
Acyclicity in one degree of the pieces of a based complex: gluing along a cone, and cancelling
a split-off circle.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Based complexes that are acyclic in one degree

A based complex is given by its generators `G`, their degrees and the matrix `inc` of a
differential that lowers the degree by one.  A set `S` of generators that is convex for the
nonzero entries carries a complex of its own.  This file gives two ways to see that this complex
has no homology in a degree `k`.

## Main definitions and results

* `KhovanovB.FrontBound.AcyclicAt`: every cycle of `S` of degree `k` is a boundary in `S`.
* `KhovanovB.FrontBound.Cone`: `S` is the cone of a map from the complex of `S₀` to that of `S₁`.
* `KhovanovB.FrontBound.Cone.acyclicAt`: a cone is acyclic in the degree `k` when both of its
  parts are.
* `KhovanovB.FrontBound.Cone.acyclicAt_of_split`: when `S₁` consists of two copies of `S₀` and
  the edges from `S₀` match it with the lower copy, as they do when a small circle is split off,
  the cone is acyclic in the degree `k` as soon as `S₀` is in the degrees `k` and `k - 1`.
-/

namespace KhovanovB

namespace FrontBound

open Finset

variable {G Λ : Type*} [Fintype G] [CommRing Λ]

/-- The image of a chain under a matrix acting on rows. -/
def matMap (inc : G → G → Λ) (f : G → Λ) (y : G) : Λ :=
  ∑ x, f x * inc x y

/-- Every chain on the generators in `S` of degree `k` whose image vanishes on `S` is, on `S`,
the image of a chain on the generators in `S` of degree `k + 1`. -/
def AcyclicAt (inc : G → G → Λ) (deg : G → ℤ) (S : G → Prop) (k : ℤ) : Prop :=
  ∀ z : G → Λ, (∀ x, z x ≠ 0 → S x ∧ deg x = k) → (∀ y, S y → matMap inc z y = 0) →
    ∃ w : G → Λ, (∀ x, w x ≠ 0 → S x ∧ deg x = k + 1) ∧ ∀ y, S y → matMap inc w y = z y

/-- The generators in `S` split into the parts `S₀` and `S₁`, no entry leads from `S₁` to `S₀`,
nonzero entries lower the degree by one, and two steps inside `S` compose to zero. -/
structure Cone (inc : G → G → Λ) (deg : G → ℤ) (S S₀ S₁ : G → Prop) : Prop where
  iff_or : ∀ x, S x ↔ S₀ x ∨ S₁ x
  disjoint : ∀ x, S₀ x → ¬ S₁ x
  upper : ∀ x y, S₁ x → S₀ y → inc x y = 0
  deg_eq : ∀ x y, inc x y ≠ 0 → deg y = deg x - 1
  convex : ∀ x y z, S x → S z → inc x y ≠ 0 → inc y z ≠ 0 → S y
  sq_zero : ∀ x z, ∑ y, inc x y * inc y z = 0

variable {inc : G → G → Λ} {deg : G → ℤ} {S S₀ S₁ : G → Prop}

/-- The image of a chain vanishes where every entry from its support does. -/
theorem matMap_eq_zero {f : G → Λ} {y : G} (h : ∀ x, f x ≠ 0 → inc x y = 0) :
    matMap inc f y = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_zero]

/-- The image of a chain is additive in the chain. -/
theorem matMap_add (f g : G → Λ) (y : G) :
    matMap inc (fun x => f x + g x) y = matMap inc f y + matMap inc g y := by
  simp only [matMap, add_mul, Finset.sum_add_distrib]

/-- A nonzero value of the image comes from a nonzero entry. -/
theorem exists_of_matMap_ne_zero {f : G → Λ} {y : G} (h : matMap inc f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ inc x y ≠ 0 := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-- Applying the matrix twice inside `S` gives zero on `S`. -/
theorem Cone.matMap_matMap [DecidablePred S] (hC : Cone inc deg S S₀ S₁) {f : G → Λ}
    (hf : ∀ x, f x ≠ 0 → S x) {z : G} (hz : S z) :
    matMap inc (fun y => if S y then matMap inc f y else 0) z = 0 := by
  unfold matMap
  have : ∀ y, (if S y then ∑ x, f x * inc x y else 0) * inc y z =
      ∑ x, f x * (inc x y * inc y z) := by
    intro y
    split_ifs with hy
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    · rw [zero_mul]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_contra h
      exact hy (hC.convex x y z (hf x (left_ne_zero_of_mul h)) hz
        (left_ne_zero_of_mul (right_ne_zero_of_mul h))
        (right_ne_zero_of_mul (right_ne_zero_of_mul h)))
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.mul_sum, hC.sq_zero, mul_zero]

/-- If `S₀` is acyclic in the degree `k` and every cycle of degree `k` on `S₁` is a boundary in
`S`, then `S` is acyclic in the degree `k`. -/
theorem Cone.acyclicAt_of_upper (hC : Cone inc deg S S₀ S₁) {k : ℤ}
    (h₀ : AcyclicAt inc deg S₀ k)
    (h₁ : ∀ z : G → Λ, (∀ x, z x ≠ 0 → S₁ x ∧ deg x = k) →
      (∀ y, S y → matMap inc z y = 0) →
      ∃ w : G → Λ, (∀ x, w x ≠ 0 → S x ∧ deg x = k + 1) ∧ ∀ y, S y → matMap inc w y = z y) :
    AcyclicAt inc deg S k := by
  classical
  intro z hz hcyc
  let z₀ : G → Λ := fun x => if S₀ x then z x else 0
  have hz₀cyc : ∀ y, S₀ y → matMap inc z₀ y = 0 := by
    intro y hy
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (hcyc y ((hC.iff_or y).2 (Or.inl hy)))
    by_cases hx : S₀ x
    · simp only [z₀, if_pos hx]
    · simp only [z₀, if_neg hx, zero_mul]
      by_cases hzx : z x = 0
      · rw [hzx, zero_mul]
      · rw [hC.upper x y (((hC.iff_or x).1 (hz x hzx).1).resolve_left hx) hy, mul_zero]
  obtain ⟨w₀, hw₀, hw₀'⟩ := h₀ z₀ (fun x hx => by
    by_cases h : S₀ x
    · exact ⟨h, (hz x (by simpa only [z₀, if_pos h] using hx)).2⟩
    · exact absurd (if_neg h) hx) hz₀cyc
  let z₁ : G → Λ := fun x => if S₁ x then z x - matMap inc w₀ x else 0
  have hsum : ∀ x, z x = z₁ x + (if S x then matMap inc w₀ x else 0) := by
    intro x
    by_cases h0 : S₀ x
    · rw [if_pos ((hC.iff_or x).2 (Or.inl h0)), hw₀' x h0]
      simp only [z₁, z₀, if_pos h0, if_neg (hC.disjoint x h0), zero_add]
    · by_cases h1 : S₁ x
      · rw [if_pos ((hC.iff_or x).2 (Or.inr h1))]
        simp only [z₁, if_pos h1, sub_add_cancel]
      · have hS : ¬ S x := fun h => ((hC.iff_or x).1 h).elim h0 h1
        rw [if_neg hS]
        simp only [z₁, if_neg h1, add_zero]
        by_contra h
        exact hS (hz x h).1
  obtain ⟨w₁, hw₁, hw₁'⟩ := h₁ z₁ (fun x hx => by
    by_cases h : S₁ x
    · refine ⟨h, ?_⟩
      simp only [z₁, if_pos h] at hx
      by_cases hzx : z x = 0
      · rw [hzx, zero_sub, neg_ne_zero] at hx
        obtain ⟨x', hx', hi⟩ := exists_of_matMap_ne_zero hx
        rw [hC.deg_eq x' x hi, (hw₀ x' hx').2]
        exact add_sub_cancel_right _ _
      · exact (hz x hzx).2
    · exact absurd (if_neg h) hx) (fun y hy => by
      have h := hcyc y hy
      rw [funext hsum, matMap_add,
        hC.matMap_matMap (fun x hx => (hC.iff_or x).2 (Or.inl (hw₀ x hx).1)) hy, add_zero] at h
      exact h)
  refine ⟨fun x => w₀ x + w₁ x, fun x hx => ?_, fun y hy => ?_⟩
  · by_cases h : w₀ x = 0
    · exact hw₁ x (by simpa [h] using hx)
    · exact ⟨(hC.iff_or x).2 (Or.inl (hw₀ x h).1), (hw₀ x h).2⟩
  · rw [matMap_add, hw₁' y hy, hsum y, if_pos hy]
    exact add_comm _ _

/-- A cone is acyclic in the degree `k` when both of its parts are. -/
theorem Cone.acyclicAt (hC : Cone inc deg S S₀ S₁) {k : ℤ} (h₀ : AcyclicAt inc deg S₀ k)
    (h₁ : AcyclicAt inc deg S₁ k) : AcyclicAt inc deg S k := by
  refine hC.acyclicAt_of_upper h₀ fun z hz hcyc => ?_
  obtain ⟨w, hw, hw'⟩ := h₁ z hz fun y hy => hcyc y ((hC.iff_or y).2 (Or.inr hy))
  refine ⟨w, fun x hx => ⟨(hC.iff_or x).2 (Or.inr (hw x hx).1), (hw x hx).2⟩, fun y hy => ?_⟩
  rcases (hC.iff_or y).1 hy with h | h
  · have hzy : z y = 0 := by
      by_contra h'
      exact hC.disjoint y h (hz y h').1
    rw [hzy]
    exact matMap_eq_zero fun x hx => hC.upper x y (hw x hx).1 h
  · exact hw' y h

/-- The part `S₁` consists of two copies of `S₀`, lifted by `lift ℓ`, the upper one for `false`
and the lower one for `true`; entries between different copies vanish, the two copies have the
same entries, and the entries from `S₀` to the lower copy match the generators with signs. -/
structure IsSplitOff (inc : G → G → Λ) (deg : G → ℤ) (S₀ S₁ : G → Prop)
    (lift : Bool → G → G) (σ : G → Λ) : Prop where
  mem : ∀ ℓ g, S₀ g → S₁ (lift ℓ g)
  surj : ∀ y, S₁ y → ∃ ℓ g, S₀ g ∧ lift ℓ g = y
  inj : ∀ ℓ ℓ' g g', S₀ g → S₀ g' → lift ℓ g = lift ℓ' g' → ℓ = ℓ' ∧ g = g'
  deg_true : ∀ g, S₀ g → deg (lift true g) = deg g - 1
  deg_false : ∀ g, S₀ g → deg (lift false g) = deg g + 1
  inc_ne : ∀ ℓ g h, S₀ g → S₀ h → inc (lift (!ℓ) g) (lift ℓ h) = 0
  inc_same : ∀ g h, S₀ g → S₀ h →
    inc (lift false g) (lift false h) = inc (lift true g) (lift true h)
  inc_match : ∀ g, S₀ g → inc g (lift true g) = σ g
  inc_unmatch : ∀ g h, S₀ g → S₀ h → g ≠ h → inc g (lift true h) = 0
  σ_sq : ∀ g, S₀ g → σ g * σ g = 1

variable {lift : Bool → G → G} {σ : G → Λ}

/-- A sum over all generators of a function supported on one copy is a sum over `S₀`. -/
theorem IsSplitOff.sum_eq (hL : IsSplitOff inc deg S₀ S₁ lift σ) [DecidablePred S₀] (ℓ : Bool)
    (f : G → Λ) (hf : ∀ y, f y ≠ 0 → ∃ g, S₀ g ∧ lift ℓ g = y) :
    ∑ y, f y = ∑ g ∈ Finset.univ.filter S₀, f (lift ℓ g) := by
  symm
  refine Finset.sum_bij_ne_zero (fun g _ _ => lift ℓ g) (fun _ _ _ => Finset.mem_univ _)
    (fun g hg _ g' hg' _ h => ?_) (fun y _ hy => ?_) (fun _ _ _ => rfl)
  · exact (hL.inj ℓ ℓ g g' (Finset.mem_filter.1 hg).2 (Finset.mem_filter.1 hg').2 h).2
  · obtain ⟨g, hg, rfl⟩ := hf y hy
    exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, hy, rfl⟩

/-- The entries inside the lower copy are, up to the signs of the matching, the entries of
`S₀`. -/
theorem IsSplitOff.inc_true (hL : IsSplitOff inc deg S₀ S₁ lift σ)
    (hC : Cone inc deg S S₀ S₁) {g h : G} (hg : S₀ g) (hh : S₀ h) :
    σ g * inc (lift true g) (lift true h) + inc g h * σ h = 0 := by
  classical
  have hsq := hC.sq_zero g (lift true h)
  have hne : lift true g ≠ h := fun e => hC.disjoint h hh (e ▸ hL.mem true g hg)
  have key : ∀ y, y ≠ lift true g → y ≠ h → inc g y * inc y (lift true h) = 0 := by
    intro y hy1 hy2
    by_contra h0
    have e1 := left_ne_zero_of_mul h0
    have e2 := right_ne_zero_of_mul h0
    have hS : S y := hC.convex g y _ ((hC.iff_or g).2 (Or.inl hg))
      ((hC.iff_or _).2 (Or.inr (hL.mem true h hh))) e1 e2
    rcases (hC.iff_or y).1 hS with hy | hy
    · exact e2 (hL.inc_unmatch y h hy hh hy2)
    · obtain ⟨ℓ, g', hg', rfl⟩ := hL.surj y hy
      cases ℓ
      · exact e2 (hL.inc_ne true g' h hg' hh)
      · exact e1 (hL.inc_unmatch g g' hg hg' fun e => hy1 (by rw [e]))
  rw [← Finset.sum_subset (Finset.subset_univ {lift true g, h}) (fun y _ hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact key y hy.1 hy.2), Finset.sum_pair hne, hL.inc_match g hg, hL.inc_match h hh] at hsq
  exact hsq

/-- On each copy the image of a chain is, up to the signs of the matching, the image of its
restriction to that copy. -/
theorem IsSplitOff.matMap_lift [DecidablePred S₀] (hL : IsSplitOff inc deg S₀ S₁ lift σ)
    (hC : Cone inc deg S S₀ S₁) (ℓ : Bool) {f : G → Λ} (hf : ∀ x, f x ≠ 0 → S₁ x) {h : G}
    (hh : S₀ h) :
    matMap inc f (lift ℓ h) =
      -σ h * matMap inc (fun g => if S₀ g then σ g * f (lift ℓ g) else 0) h := by
  have h1 : matMap inc f (lift ℓ h) =
      ∑ g ∈ Finset.univ.filter S₀, f (lift ℓ g) * inc (lift ℓ g) (lift ℓ h) := by
    refine hL.sum_eq ℓ (fun x => f x * inc x (lift ℓ h)) fun x hx => ?_
    obtain ⟨ℓ', g, hg, rfl⟩ := hL.surj x (hf x (left_ne_zero_of_mul hx))
    by_cases hℓ : ℓ' = ℓ
    · exact ⟨g, hg, by rw [hℓ]⟩
    · rw [show ℓ' = !ℓ by cases ℓ <;> cases ℓ' <;> simp_all, hL.inc_ne ℓ g h hg hh] at hx
      exact absurd (mul_zero _) hx
  rw [h1, matMap, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : S₀ g
  · rw [if_pos hg, if_pos hg]
    have hT : inc (lift ℓ g) (lift ℓ h) = inc (lift true g) (lift true h) := by
      cases ℓ
      · exact hL.inc_same g h hg hh
      · rfl
    rw [hT]
    linear_combination (σ g * f (lift ℓ g)) * hL.inc_true hC hg hh -
      (f (lift ℓ g) * inc (lift true g) (lift true h)) * hL.σ_sq g hg
  · rw [if_neg hg, if_neg hg, zero_mul, mul_zero]

/-- **Cancelling a split-off circle.**  If the upper part of a cone consists of two copies of the
lower part, the lower copy matched with it by the connecting entries, then the cone is acyclic
in the degree `k` as soon as the lower part is in the degrees `k` and `k - 1`. -/
theorem Cone.acyclicAt_of_split (hC : Cone inc deg S S₀ S₁)
    (hL : IsSplitOff inc deg S₀ S₁ lift σ) {k : ℤ} (h₀ : AcyclicAt inc deg S₀ k)
    (h₀' : AcyclicAt inc deg S₀ (k - 1)) : AcyclicAt inc deg S k := by
  classical
  refine hC.acyclicAt_of_upper h₀ fun z hz hcyc => ?_
  have hS₁ : ∀ y, S₁ y → S y := fun y hy => (hC.iff_or y).2 (Or.inr hy)
  have hcycle : ∀ (f : G → Λ) ℓ, (∀ x, f x ≠ 0 → S₁ x) → (∀ y, S y → matMap inc f y = 0) →
      ∀ h, S₀ h → matMap inc (fun g => if S₀ g then σ g * f (lift ℓ g) else 0) h = 0 := by
    intro f ℓ hf hcycf h hh
    have h1 := hL.matMap_lift hC ℓ hf hh
    rw [hcycf _ (hS₁ _ (hL.mem ℓ h hh))] at h1
    linear_combination σ h * h1 -
      matMap inc (fun g => if S₀ g then σ g * f (lift ℓ g) else 0) h * hL.σ_sq h hh
  have hz' : ∀ x, z x ≠ 0 → S₁ x := fun x hx => (hz x hx).1
  let a : G → Λ := fun g => if S₀ g then σ g * z (lift true g) else 0
  have ha : ∀ x, a x ≠ 0 → S₀ x ∧ deg x = k + 1 := by
    intro x hx
    by_cases h : S₀ x
    · simp only [a, if_pos h] at hx
      have h1 := (hz _ (right_ne_zero_of_mul hx)).2
      rw [hL.deg_true x h] at h1
      exact ⟨h, by omega⟩
    · exact absurd (if_neg h) hx
  have hda₀ : ∀ h, S₀ h → matMap inc a h = 0 := hcycle z true hz' hcyc
  have hda₁ : ∀ h, S₀ h → matMap inc a (lift true h) = z (lift true h) := by
    intro h hh
    unfold matMap
    rw [Finset.sum_eq_single h]
    · simp only [a, if_pos hh]
      rw [hL.inc_match h hh]
      linear_combination z (lift true h) * hL.σ_sq h hh
    · intro g _ hne
      by_cases hg : S₀ g
      · rw [hL.inc_unmatch g h hg hh hne, mul_zero]
      · simp only [a, if_neg hg, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  let z₂ : G → Λ := fun x => if S₁ x then z x - matMap inc a x else 0
  have hz₂' : ∀ x, z₂ x ≠ 0 → S₁ x := fun x hx => by
    by_contra h
    exact hx (if_neg h)
  have hsum : ∀ x, z x = z₂ x + (if S x then matMap inc a x else 0) := by
    intro x
    by_cases h1 : S₁ x
    · simp only [z₂, if_pos h1, if_pos (hS₁ x h1), sub_add_cancel]
    · simp only [z₂, if_neg h1, zero_add]
      have hzx : z x = 0 := by
        by_contra h
        exact h1 (hz' x h)
      split_ifs with hS
      · rw [hzx, hda₀ x (((hC.iff_or x).1 hS).resolve_right h1)]
      · exact hzx
  have hz₂cyc : ∀ y, S y → matMap inc z₂ y = 0 := by
    intro y hy
    have h := hcyc y hy
    rw [funext hsum, matMap_add,
      hC.matMap_matMap (fun x hx => (hC.iff_or x).2 (Or.inl (ha x hx).1)) hy, add_zero] at h
    exact h
  let b : G → Λ := fun g => if S₀ g then σ g * z₂ (lift false g) else 0
  obtain ⟨u, hu, hu'⟩ := h₀' b (fun x hx => by
    by_cases h : S₀ x
    · refine ⟨h, ?_⟩
      simp only [b, if_pos h] at hx
      have h2 : deg (lift false x) = k := by
        have h2 := right_ne_zero_of_mul hx
        simp only [z₂, if_pos (hL.mem false x h)] at h2
        by_cases hzx : z (lift false x) = 0
        · rw [hzx, zero_sub, neg_ne_zero] at h2
          obtain ⟨x', hx', hi⟩ := exists_of_matMap_ne_zero h2
          rw [hC.deg_eq x' _ hi, (ha x' hx').2]
          exact add_sub_cancel_right _ _
        · exact (hz _ hzx).2
      rw [hL.deg_false x h] at h2
      omega
    · exact absurd (if_neg h) hx) (hcycle z₂ false hz₂' hz₂cyc)
  let v : G → Λ := fun y => ∑ g, if S₀ g ∧ lift false g = y then -(σ g * u g) else 0
  have hv : ∀ x, v x ≠ 0 → S₁ x ∧ deg x = k + 1 := by
    intro x hx
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    split_ifs at hg with h
    · obtain ⟨h1, rfl⟩ := h
      have h2 := (hu g (right_ne_zero_of_mul (neg_ne_zero.1 hg))).2
      exact ⟨hL.mem false g h1, by rw [hL.deg_false g h1]; omega⟩
    · exact absurd rfl hg
  have hvlift : ∀ ℓ g, S₀ g → v (lift ℓ g) = if ℓ = false then -(σ g * u g) else 0 := by
    intro ℓ g hg
    simp only [v]
    rw [Finset.sum_eq_single g]
    · cases ℓ
      · rw [if_pos ⟨hg, rfl⟩, if_pos rfl]
      · rw [if_neg fun h => Bool.false_ne_true (hL.inj _ _ _ _ hg hg h.2).1,
          if_neg Bool.noConfusion]
    · intro g' _ hne
      rw [if_neg fun h => hne (hL.inj _ _ _ _ h.1 hg h.2).2]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  refine ⟨fun x => a x + v x, fun x hx => ?_, fun y hy => ?_⟩
  · by_cases h : a x = 0
    · have h' := hv x (by simpa [h] using hx)
      exact ⟨hS₁ x h'.1, h'.2⟩
    · exact ⟨(hC.iff_or x).2 (Or.inl (ha x h).1), (ha x h).2⟩
  rw [matMap_add]
  rcases (hC.iff_or y).1 hy with hy₀ | hy₁
  · have hzy : z y = 0 := by
      by_contra h
      exact hC.disjoint y hy₀ (hz' y h)
    rw [hda₀ y hy₀, matMap_eq_zero fun x hx => hC.upper x y (hv x hx).1 hy₀, hzy, add_zero]
  obtain ⟨ℓ, h, hh, rfl⟩ := hL.surj y hy₁
  rw [hL.matMap_lift hC ℓ (fun x hx => (hv x hx).1) hh]
  cases ℓ
  · have e : (fun g => if S₀ g then σ g * v (lift false g) else 0) = fun g => -u g := by
      funext g
      by_cases hg : S₀ g
      · rw [if_pos hg, hvlift false g hg, if_pos rfl]
        linear_combination -u g * hL.σ_sq g hg
      · rw [if_neg hg]
        by_contra hne
        exact hg (hu g fun h0 => hne (by rw [h0, neg_zero])).1
    rw [e]
    have e' : matMap inc (fun g => -u g) h = -matMap inc u h := by
      simp only [matMap, neg_mul, Finset.sum_neg_distrib]
    rw [e', hu' h hh]
    simp only [b, if_pos hh, z₂, if_pos hy₁]
    linear_combination (z (lift false h) - matMap inc a (lift false h)) * hL.σ_sq h hh
  · have e : (fun g => if S₀ g then σ g * v (lift true g) else 0) = fun _ => (0 : Λ) := by
      funext g
      by_cases hg : S₀ g
      · rw [if_pos hg, hvlift true g hg, if_neg Bool.noConfusion, mul_zero]
      · rw [if_neg hg]
    rw [e, hda₁ h hh, matMap_eq_zero fun x hx => absurd rfl hx, mul_zero, add_zero]

end FrontBound

end KhovanovB
