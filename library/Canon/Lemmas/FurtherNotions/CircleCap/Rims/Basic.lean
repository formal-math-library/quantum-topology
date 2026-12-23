/-
Boundary circles of a ribbon graph that have a single interval.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Collar
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Rims of ribbon graphs

A *rim* is a boundary circle with a single interval.  The slots in a set `A` are rims if their
boundaries are alone on their circles and each component of the ribbon graph has a corner on another
circle.  Contracting an edge between two discs does not change this.

## Main definitions

* `FurtherNotions.CircleCap.IsRims`: sets of rims.
* `FurtherNotions.CircleCap.takeOut`: taking a point out of a permutation.

## Main results

* `FurtherNotions.CircleCap.isRims_contract_iff`: contracting an edge.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm MulAction
open scoped Pointwise

variable {σ τ f g : Perm ℕ} {A : Set ℕ} {p q s x y : ℕ}

/-- The boundaries at the slots in `A` are alone on their boundary circles, and each component of
the ribbon graph has a corner on another circle. -/
structure IsRims (σ τ : Perm ℕ) (A : Set ℕ) : Prop where
  eq_of_opposite : ∀ s ∈ A, ∀ x ∈ rim σ τ s, τ x = x → x = s
  exists_corner : ∀ x, ∃ g ∈ Subgroup.closure {σ, τ}, ∀ s ∈ A, g x ∉ rim σ τ s

/-- An invariant set contains the cycles of its points. -/
theorem mem_iff_of_sameCycle {S : Set ℕ} (hf : f ∈ stabilizer (Perm ℕ) S) (h : f.SameCycle x y) :
    x ∈ S ↔ y ∈ S :=
  rel_of_sameCycle (R := fun x y => x ∈ S ↔ y ∈ S) ⟨fun _ => .rfl, .symm, .trans⟩
    (fun x => (mem_stabilizer_set.1 hf x).symm) h

/-- Each union of components has a corner off the rims. -/
theorem IsRims.exists_notMem (h : IsRims σ τ A) {S : Set ℕ} (hS : S.Nonempty)
    (hσ : σ ∈ stabilizer (Perm ℕ) S) (hτ : τ ∈ stabilizer (Perm ℕ) S) :
    ∃ x ∈ S, ∀ s ∈ A, x ∉ rim σ τ s := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨g, hg, h⟩ := h.exists_corner x
  have hle : Subgroup.closure {σ, τ} ≤ stabilizer (Perm ℕ) S := by
    simp [Set.insert_subset_iff, hσ, hτ]
  exact ⟨g x, (mem_stabilizer_set.1 (hle hg) x).2 hx, h⟩

/-- It suffices that each union of components has a corner off the rims. -/
theorem IsRims.mk' (h : ∀ s ∈ A, ∀ x ∈ rim σ τ s, τ x = x → x = s)
    (h' : ∀ S : Set ℕ, S.Nonempty → σ ∈ stabilizer (Perm ℕ) S → τ ∈ stabilizer (Perm ℕ) S →
      ∃ x ∈ S, ∀ s ∈ A, x ∉ rim σ τ s) : IsRims σ τ A := by
  refine ⟨h, fun x => ?_⟩
  let S : Set ℕ := {y | ∃ g ∈ Subgroup.closure {σ, τ}, g x = y}
  have key {f : Perm ℕ} (hf : f ∈ Subgroup.closure {σ, τ}) : f ∈ stabilizer (Perm ℕ) S :=
    mem_stabilizer_set.2 fun y => by
      constructor
      · rintro ⟨g, hg, h⟩
        exact ⟨f⁻¹ * g, mul_mem (inv_mem hf) hg, by simp [h]⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨f * g, mul_mem hf hg, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := h' S ⟨x, 1, one_mem _, rfl⟩
    (key (Subgroup.subset_closure (by simp))) (key (Subgroup.subset_closure (by simp)))
  exact ⟨g, hg, h⟩

/-- A permutation with the point `p` taken out of its cycle. -/
def takeOut (p : ℕ) (f : Perm ℕ) : Perm ℕ := swap p (f p) * f

/-- The point is fixed. -/
theorem takeOut_self : takeOut p f p = p := swap_apply_right _ _

/-- Fixed points stay fixed. -/
theorem takeOut_eq_self (h : f x = x) : takeOut p f x = x := by
  by_cases hx : x = p
  · rw [hx, takeOut_self]
  · refine (congrArg _ h).trans (swap_apply_of_ne_of_ne hx fun e => hx (f.injective (h.trans e)))

/-- Taking out a point that the second factor fixes. -/
theorem takeOut_mul (h : g p = p) : takeOut p (f * g) = takeOut p f * g := by
  simp [takeOut, h, mul_assoc]

/-- **Taking out a point** does not change the cycles of the others. -/
theorem sameCycle_takeOut (hx : x ≠ p) (hy : y ≠ p) :
    (takeOut p f).SameCycle x y ↔ f.SameCycle x y := by
  have step (z : ℕ) (h : f z ≠ p) (hz : z ≠ p) : takeOut p f z = f z :=
    swap_apply_of_ne_of_ne h (f.injective.ne hz)
  have last (z : ℕ) (h : f z = p) : takeOut p f z = f p := by simp [takeOut, h]
  constructor
  · refine rel_of_sameCycle ⟨.refl _, .symm, .trans⟩ fun z => ?_
    by_cases hz : z = p
    · rw [hz, takeOut_self]
    by_cases h : f z = p
    · rw [last z h, ← h, sameCycle_apply_right, sameCycle_apply_right]
    · rw [step z h hz, sameCycle_apply_right]
  · intro h
    have := rel_of_sameCycle (R := fun x y => (takeOut p f).SameCycle (if x = p then f p else x)
      (if y = p then f p else y)) ⟨fun _ => .refl _ _, .symm, .trans⟩ (fun z => ?_) h
    · simpa [hx, hy] using this
    by_cases hz : z = p
    · rw [hz, if_pos rfl, ite_self]
    by_cases h : f z = p
    · rw [if_neg hz, if_pos h, ← last z h, sameCycle_apply_right]
    · rw [if_neg hz, if_neg h, ← step z h hz, sameCycle_apply_right]

/-- Invariant sets stay invariant. -/
theorem takeOut_mem_stabilizer {S : Set ℕ} (hf : f ∈ stabilizer (Perm ℕ) S) :
    takeOut p f ∈ stabilizer (Perm ℕ) S :=
  mul_mem (swap_mem_stabilizer.2 (mem_stabilizer_set.1 hf p).symm) hf

/-- **Contracting the edge between `p` and `q`**, which joins two discs, keeps the rims. -/
theorem isRims_contract_iff (hpq : p ≠ q) (hp : τ p = q) (hq : τ q = p)
    (hs : (σ * swap p q).SameCycle p q) (hA : ∀ s ∈ A, τ s = s) :
    IsRims (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) A ↔ IsRims σ τ A := by
  set σ₁ := σ * swap p q with hσ₁
  set σ' := takeOut p (takeOut q σ₁) with hσ'
  set τ' := swap p q * τ with hτ'
  have hp' : τ' p = p := by simp [hτ', hp]
  have hq' : τ' q = q := by simp [hτ', hq]
  have hg : σ₁ * τ' = σ * τ := by simp [hσ₁, hτ', mul_assoc]
  have hg' : σ' * τ' = takeOut p (takeOut q (σ * τ)) := by
    rw [hσ', ← takeOut_mul hp', ← takeOut_mul hq', hg]
  have hσp : σ' p = p := takeOut_self
  have hσq : σ' q = q := takeOut_eq_self takeOut_self
  have hcyc {f : Perm ℕ} {x y : ℕ} (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q) :
      (takeOut p (takeOut q f)).SameCycle x y ↔ f.SameCycle x y := by
    rw [sameCycle_takeOut hx.1 hy.1, sameCycle_takeOut hx.2 hy.2]
  have hAne {s : ℕ} (h : s ∈ A) : s ≠ p ∧ s ≠ q :=
    ⟨fun e => hpq (hp ▸ e ▸ (hA s h).symm), fun e => hpq (hq ▸ e ▸ hA s h)⟩
  have hrim {s x : ℕ} (h : s ∈ A) (hx : x ≠ p ∧ x ≠ q) : x ∈ rim σ' τ' s ↔ x ∈ rim σ τ s := by
    rw [rim, hg']
    exact hcyc (hAne h) hx
  have hoff {s x : ℕ} (h : s ∈ A) (hx : x ∈ rim σ' τ' s) : x ≠ p ∧ x ≠ q := by
    constructor <;> rintro rfl
    · exact (hAne h).1 (SameCycle.eq_of_right hx (by simp [Function.IsFixedPt, hp', hσp]))
    · exact (hAne h).2 (SameCycle.eq_of_right hx (by simp [Function.IsFixedPt, hq', hσq]))
  have hτx {x : ℕ} (hx : x ≠ p ∧ x ≠ q) : τ' x = τ x :=
    swap_apply_of_ne_of_ne (fun e => hx.2 (τ.injective (e.trans hq.symm)))
      fun e => hx.1 (τ.injective (e.trans hp.symm))
  constructor
  · refine fun H => .mk' (fun s hs' x hx h => ?_) fun S hS h h' => ?_
    · have hx' : x ≠ p ∧ x ≠ q :=
        ⟨fun e => hpq (by rw [← hp, ← e, h]), fun e => hpq (by rw [← hq, ← e, h])⟩
      exact H.eq_of_opposite s hs' x ((hrim hs' hx').2 hx) ((hτx hx').trans h)
    · have hw : swap p q ∈ stabilizer (Perm ℕ) S :=
        swap_mem_stabilizer.2 (hp ▸ (mem_stabilizer_set.1 h' p).symm)
      by_cases hne : ∃ x ∈ S, x ≠ p ∧ x ≠ q
      · have key {f : Perm ℕ} (hf : f ∈ stabilizer (Perm ℕ) S) (hfp : f p = p) (hfq : f q = q) :
            f ∈ stabilizer (Perm ℕ) (S ∩ {x | x ≠ p ∧ x ≠ q}) :=
          mem_stabilizer_set.2 fun x => and_congr (mem_stabilizer_set.1 hf x) (and_congr
            (f.injective.ne_iff' hfp) (f.injective.ne_iff' hfq))
        obtain ⟨x, hx, hx'⟩ := H.exists_notMem hne
          (key (takeOut_mem_stabilizer (takeOut_mem_stabilizer (mul_mem h hw))) hσp hσq)
          (key (mul_mem hw h') hp' hq')
        exact ⟨x, hx.1, fun s hs' => mt (hrim hs' hx.2).2 (hx' s hs')⟩
      · obtain ⟨x, hx⟩ := hS
        exact ⟨x, hx, fun s hs' hsx =>
          hne ⟨s, (mem_iff_of_sameCycle (mul_mem h h') hsx).2 hx, hAne hs'⟩⟩
  · refine fun H => .mk' (fun s hs' x hx h => ?_) fun S hS h h' => ?_
    · have hx' := hoff hs' hx
      exact H.eq_of_opposite s hs' x ((hrim hs' hx').1 hx) ((hτx hx').symm.trans h)
    · by_contra! hall
      have hS' {y : ℕ} (hy : y ∈ S) : y ≠ p ∧ y ≠ q := by
        obtain ⟨s, hs', h⟩ := hall y hy
        exact hoff hs' h
      let T : Set ℕ := {x | ∃ y ∈ S, σ₁.SameCycle x y}
      have hT {x : ℕ} (hx : x ≠ p ∧ x ≠ q) : x ∈ T ↔ x ∈ S :=
        ⟨fun ⟨y, hy, hxy⟩ => (mem_iff_of_sameCycle h ((hcyc hx (hS' hy)).2 hxy)).2 hy,
          fun hx => ⟨x, hx, .refl _ _⟩⟩
      have hT₁ : σ₁ ∈ stabilizer (Perm ℕ) T := mem_stabilizer_set.2 fun x => by
        simp [T, Perm.smul_def, sameCycle_apply_left]
      have hT₂ : swap p q ∈ stabilizer (Perm ℕ) T :=
        swap_mem_stabilizer.2 (mem_iff_of_sameCycle hT₁ hs)
      have hT₃ : τ' ∈ stabilizer (Perm ℕ) T := mem_stabilizer_set.2 fun x => by
        by_cases hx : x ≠ p ∧ x ≠ q
        · exact ((hT ⟨(τ'.injective.ne_iff' hp').2 hx.1, (τ'.injective.ne_iff' hq').2 hx.2⟩).trans
            (mem_stabilizer_set.1 h' x)).trans (hT hx).symm
        · obtain rfl | rfl : x = p ∨ x = q := by tauto
          · rw [Perm.smul_def, hp']
          · rw [Perm.smul_def, hq']
      obtain ⟨x, hx, hx'⟩ := H.exists_notMem (S := T) (hS.imp fun x hx => ⟨x, hx, .refl _ _⟩)
        (by simpa [hσ₁, mul_assoc] using mul_mem hT₁ hT₂) (by simpa [hτ'] using mul_mem hT₂ hT₃)
      -- the points of `T` off the circles
      let U : Set ℕ := {z | z ∈ T ∧ ∀ s ∈ A, z ∉ rim σ τ s}
      have hU : U ⊆ {p, q} := fun z hz => by
        by_contra hn
        have hz' : z ≠ p ∧ z ≠ q := by simpa using hn
        obtain ⟨s, hs', h⟩ := hall z ((hT hz').1 hz.1)
        exact hz.2 s hs' ((hrim hs' hz').1 h)
      have hU' : σ₁ ∈ stabilizer (Perm ℕ) U :=
        (mem_stabilizer_set_iff_smul_set_subset ((Set.toFinite _).subset hU)).2 (by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨(mem_stabilizer_set.1 hT₁ z).2 hz.1, fun s hs' h => hz.2 s hs' ?_⟩
          rw [← next_mem_rim_iff, ← Perm.mul_apply, ← hg, Perm.mul_apply]
          rcases hU hz with rfl | rfl
          · rwa [hp']
          · rwa [hq'])
      obtain ⟨y, hy, hxy⟩ := hx
      have := hU ((mem_iff_of_sameCycle hU' hxy).1 ⟨⟨y, hy, hxy⟩, hx'⟩)
      have := hS' hy
      simp_all

section Image

variable {σ' τ' : Perm ℕ} {e : ℕ → ℕ}

/-- The boundary circle at the image of a slot under a map that keeps the circle. -/
theorem mem_rim_image (hσ : ∀ x, σ' (e x) = e (σ x))
    (hτ : ∀ x ∈ rim σ τ s, τ' (e x) = e (τ x)) : y ∈ rim σ' τ' (e s) ↔ y ∈ e '' rim σ τ s := by
  have h (x : ℕ) (hx : x ∈ rim σ τ s) : (σ' * τ') (e x) = e ((σ * τ) x) := by
    rw [Perm.mul_apply, hτ x hx, hσ, Perm.mul_apply]
  have hs : σ' * τ' ∈ stabilizer (Perm ℕ) (e '' rim σ τ s) := mem_stabilizer_set.2 fun y => by
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨x, rfl⟩ := (σ * τ).surjective x
      rw [Perm.mul_apply, next_mem_rim_iff] at hx
      exact ⟨x, hx, (σ' * τ').injective ((h x hx).trans hxy)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, next_mem_rim_iff.2 hx, (h x hx).symm⟩
  have hs' : σ * τ ∈ stabilizer (Perm ℕ) (rim σ τ s ∩ e ⁻¹' rim σ' τ' (e s)) :=
    mem_stabilizer_set.2 fun x => by
      refine (and_congr_left' next_mem_rim_iff).trans (and_congr_right fun hx => ?_)
      rw [Set.mem_preimage, Perm.smul_def, ← h x hx, Perm.mul_apply, next_mem_rim_iff]
      rfl
  refine ⟨fun hy => (mem_iff_of_sameCycle hs hy).1 ⟨s, self_mem_rim, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ((mem_iff_of_sameCycle hs' hx).1 ⟨self_mem_rim, self_mem_rim⟩).2

/-- **Rims of a part of a ribbon graph** that is joined to the rest at slots off the rims. -/
theorem IsRims.image (h : IsRims σ τ A) (he : Function.Injective e) (hσ : ∀ x, σ' (e x) = e (σ x))
    (hτ : ∀ s ∈ A, ∀ x ∈ rim σ τ s, τ' (e x) = e (τ x)) (hττ : ∀ x, τ (τ x) = x) :
    IsRims σ' τ' (e '' A) := by
  refine .mk' ?_ fun S hS h₁ h₂ => ?_
  · rintro _ ⟨s, hs, rfl⟩ y hy hy'
    obtain ⟨x, hx, rfl⟩ := (mem_rim_image hσ (hτ s hs)).1 hy
    rw [hτ s hs x hx] at hy'
    exact congrArg e (h.eq_of_opposite s hs x hx (he hy'))
  · by_contra! hall
    have hS' {x : ℕ} (hx : e x ∈ S) : ∃ s ∈ A, x ∈ rim σ τ s := by
      obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := hall _ hx
      obtain ⟨x', hx', h⟩ := (mem_rim_image hσ (hτ s hs)).1 h
      exact ⟨s, hs, he h ▸ hx'⟩
    have hS'' {x : ℕ} (hx : e x ∈ S) : e (τ x) ∈ S := by
      obtain ⟨s, hs, h⟩ := hS' hx
      exact hτ s hs x h ▸ (mem_stabilizer_set.1 h₂ (e x)).2 hx
    have hne : (e ⁻¹' S).Nonempty := by
      obtain ⟨y, hy⟩ := hS
      obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := hall _ hy
      obtain ⟨x, -, rfl⟩ := (mem_rim_image hσ (hτ s hs)).1 h
      exact ⟨x, hy⟩
    obtain ⟨x, hx, hx'⟩ := h.exists_notMem hne (mem_stabilizer_set.2 fun x => by
        rw [Perm.smul_def, Set.mem_preimage, ← hσ]
        exact mem_stabilizer_set.1 h₁ (e x))
      (mem_stabilizer_set.2 fun x => ⟨fun h => hττ x ▸ hS'' h, hS''⟩)
    obtain ⟨s, hs, h⟩ := hS' hx
    exact hx' s hs h

/-- Rims of a component of a ribbon graph. -/
theorem IsRims.of_image {B : Set ℕ} (h : IsRims σ' τ' B) (he : Function.Injective e)
    (hσ : ∀ x, σ' (e x) = e (σ x)) (hτ : ∀ x, τ' (e x) = e (τ x)) (hA : ∀ s ∈ A, e s ∈ B) :
    IsRims σ τ A := by
  refine .mk' (fun s hs x hx hx' => he ?_) fun S hS h₁ h₂ => ?_
  · exact h.eq_of_opposite _ (hA s hs) _ ((mem_rim_image hσ fun x _ => hτ x).2 ⟨x, hx, rfl⟩)
      ((hτ x).trans (congrArg e hx'))
  · have key {f f' : Perm ℕ} (hf : ∀ x, f' (e x) = e (f x)) (h : f ∈ stabilizer (Perm ℕ) S) :
        f' ∈ stabilizer (Perm ℕ) (e '' S) := mem_stabilizer_set.2 fun y => by
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨x, rfl⟩ := f.surjective x
        exact ⟨x, (mem_stabilizer_set.1 h x).1 hx, f'.injective ((hf x).trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, (mem_stabilizer_set.1 h x).2 hx, (hf x).symm⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := h.exists_notMem (hS.image e) (key hσ h₁) (key hτ h₂)
    exact ⟨x, hx, fun s hs hx' => h' _ (hA s hs)
      ((mem_rim_image hσ fun x _ => hτ x).2 ⟨x, hx', rfl⟩)⟩

/-- **Rims of two ribbon graphs side by side.** -/
theorem isRims_union_iff {σ₁ τ₁ σ₂ τ₂ : Perm ℕ} {B : Set ℕ} {f : ℕ → ℕ}
    (he : Function.Injective e) (hf : Function.Injective f) (hef : ∀ x y, e x ≠ f y)
    (hc : ∀ x, x ∈ Set.range e ∨ x ∈ Set.range f) (h₁ : ∀ x, σ (e x) = e (σ₁ x))
    (h₂ : ∀ x, τ (e x) = e (τ₁ x)) (h₃ : ∀ x, σ (f x) = f (σ₂ x)) (h₄ : ∀ x, τ (f x) = f (τ₂ x)) :
    IsRims σ τ (e '' A ∪ f '' B) ↔ IsRims σ₁ τ₁ A ∧ IsRims σ₂ τ₂ B := by
  have he' {s y : ℕ} : y ∈ rim σ τ (e s) ↔ y ∈ e '' rim σ₁ τ₁ s := mem_rim_image h₁ fun x _ => h₂ x
  have hf' {s y : ℕ} : y ∈ rim σ τ (f s) ↔ y ∈ f '' rim σ₂ τ₂ s := mem_rim_image h₃ fun x _ => h₄ x
  refine ⟨fun h => ⟨h.of_image he h₁ h₂ fun s hs => .inl ⟨s, hs, rfl⟩,
    h.of_image hf h₃ h₄ fun s hs => .inr ⟨s, hs, rfl⟩⟩, fun ⟨H, H'⟩ => .mk' ?_ fun S hS h h' => ?_⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) y hy hy'
    · obtain ⟨x, hx, rfl⟩ := he'.1 hy
      exact congrArg e (H.eq_of_opposite s hs x hx (he ((h₂ x).symm.trans hy')))
    · obtain ⟨x, hx, rfl⟩ := hf'.1 hy
      exact congrArg f (H'.eq_of_opposite s hs x hx (hf ((h₄ x).symm.trans hy')))
  · have key {e : ℕ → ℕ} {σ₁ : Perm ℕ} {σ : Perm ℕ} (h₁ : ∀ x, σ (e x) = e (σ₁ x))
        (h : σ ∈ stabilizer (Perm ℕ) S) : σ₁ ∈ stabilizer (Perm ℕ) (e ⁻¹' S) :=
      mem_stabilizer_set.2 fun x => by
        rw [Perm.smul_def, Set.mem_preimage, ← h₁]
        exact mem_stabilizer_set.1 h (e x)
    obtain ⟨y, hy⟩ := hS
    rcases hc y with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨x, hx, hx'⟩ := H.exists_notMem ⟨x, hy⟩ (key h₁ h) (key h₂ h')
      refine ⟨e x, hx, ?_⟩
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) hs'
      · obtain ⟨x', hx'', e'⟩ := he'.1 hs'
        exact hx' s hs (he e' ▸ hx'')
      · obtain ⟨x', -, e'⟩ := hf'.1 hs'
        exact hef x x' e'.symm
    · obtain ⟨x, hx, hx'⟩ := H'.exists_notMem ⟨x, hy⟩ (key h₃ h) (key h₄ h')
      refine ⟨f x, hx, ?_⟩
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) hs'
      · obtain ⟨x', -, e'⟩ := he'.1 hs'
        exact hef x' x e'
      · obtain ⟨x', hx'', e'⟩ := hf'.1 hs'
        exact hx' s hs (hf e' ▸ hx'')

end Image

section Words

open List

variable {U V v w : List ℕ} {ρ : Perm ℕ}

/-- Taking the first letter out of a cyclic word. -/
theorem takeOut_formPerm (h : (p :: w).Nodup) : takeOut p (formPerm (p :: w)) = formPerm w := by
  cases w with
  | nil => rw [takeOut, formPerm_singleton, Perm.one_apply, Equiv.swap_self]; rfl
  | cons x w =>
    rw [takeOut, formPerm_apply_head _ _ _ h, formPerm_cons_cons, ← mul_assoc, swap_mul_self,
      one_mul]

/-- Joining words at a common letter. -/
theorem formPerm_append_cons (U W : List ℕ) (p : ℕ) :
    formPerm (U ++ p :: W) = formPerm (U ++ [p]) * formPerm (p :: W) := by
  induction U with
  | nil => simp
  | cons x U ih =>
    cases U with
    | nil => simp
    | cons y U =>
      simp only [cons_append, formPerm_cons_cons] at ih ⊢
      rw [ih, mul_assoc]

/-- **The next slots after contracting the edge** between the last slots of two cyclic words. -/
theorem takeOut_takeOut_formPerm (hn : (p :: q :: (V ++ U)).Nodup)
    (hρ : ∀ x ∈ p :: q :: (V ++ U), ρ x = x) :
    takeOut p (takeOut q (formPerm (U ++ [p]) * formPerm (V ++ [q]) * ρ * swap p q)) =
        formPerm (V ++ U) * ρ ∧
      (formPerm (U ++ [p]) * formPerm (V ++ [q]) * ρ * swap p q).SameCycle p q := by
  have hp : ρ p = p := hρ p mem_cons_self
  have hq : ρ q = q := hρ q (mem_cons_of_mem _ mem_cons_self)
  have r₁ : U ++ p :: V ++ [q] ~r q :: (U ++ p :: V) := isRotated_append (l' := [q])
  have r₂ : U ++ p :: V ~r p :: (V ++ U) := isRotated_append (l' := p :: V)
  have r₃ : V ++ [q, p] ~r p :: (V ++ [q]) := by
    simpa using isRotated_append (l := V ++ [q]) (l' := [p])
  have n₁ : (q :: (U ++ p :: V)).Nodup :=
    (((r₂.perm.cons q).trans (.swap _ _ _)).nodup_iff).2 hn
  have n₃ : (p :: (V ++ [q])).Nodup := by
    refine ((perm_append_singleton q V).cons p).nodup_iff.2 (hn.sublist ?_)
    simp
  have e : formPerm (U ++ [p]) * formPerm (V ++ [q]) * ρ * swap p q =
      formPerm (q :: (U ++ p :: V)) * ρ := by
    rw [mul_assoc _ ρ, mul_swap_eq_swap_mul, hp, hq, Equiv.swap_comm, ← mul_assoc,
      mul_assoc (formPerm _),
      ← formPerm_append_pair, formPerm_eq_of_isRotated (r₃.nodup_iff.2 n₃) r₃,
      ← formPerm_append_cons, ← cons_append, ← append_assoc,
      formPerm_eq_of_isRotated (r₁.nodup_iff.2 n₁) r₁]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [takeOut_mul hq, takeOut_formPerm n₁, takeOut_mul hp, formPerm_eq_of_isRotated n₁.of_cons r₂,
      takeOut_formPerm (r₂.nodup_iff.1 n₁.of_cons)]
  · have h₂ : 2 ≤ (q :: (U ++ p :: V)).length := by simp; omega
    have h := (isCycle_formPerm n₁ h₂).sameCycle
      ((formPerm_apply_mem_ne_self_iff _ n₁ p (by simp)).2 h₂)
      ((formPerm_apply_mem_ne_self_iff _ n₁ q (by simp)).2 h₂)
    refine rel_of_sameCycle ⟨.refl _, .symm, .trans⟩ (fun x => ?_) h
    by_cases hx : x ∈ q :: (U ++ p :: V)
    · have : ρ x = x := hρ x (((r₂.perm.cons q).trans (.swap _ _ _)).mem_iff.1 hx)
      exact ⟨1, by rw [zpow_one, Perm.mul_apply, this]⟩
    · rw [formPerm_apply_of_notMem hx]

end Words

end FurtherNotions.CircleCap
