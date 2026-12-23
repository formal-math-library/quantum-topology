/-
Unique products in locally indicable groups.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.LocallyIndicable
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Unique products in locally indicable groups

Of two finite sets in a locally indicable group, moved to contain `1`, only the elements of
greatest height in a map of the group they generate to the integers give the greatest products, and
these are fewer.  So there is a product attained once, and the group algebras over domains have no
zero divisors.

## Main results

* `TreeSpelling.IsLocallyIndicable.uniqueProds`

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace TreeSpelling

variable {G : Type*} [Group G]

/-- **A locally indicable group has unique products.** -/
theorem IsLocallyIndicable.uniqueProds (hG : IsLocallyIndicable G) : UniqueProds G := by
  classical
  suffices h : ∀ n : ℕ, ∀ A B : Finset G, A.card + B.card = n → A.Nonempty → B.Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b from ⟨fun {A B} hA hB => h _ A B rfl hA hB⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA hB
  by_cases h1 : A.card ≤ 1 ∧ B.card ≤ 1
  · exact UniqueMul.of_card_le_one hA hB h1.1 h1.2
  obtain ⟨a₁, ha₁⟩ := id hA
  obtain ⟨b₁, hb₁⟩ := id hB
  set gens : Finset G := A.image (a₁⁻¹ * ·) ∪ B.image (· * b₁⁻¹)
  set H := Subgroup.closure (gens : Set G)
  have hAH : ∀ a ∈ A, a₁⁻¹ * a ∈ H := fun a ha =>
    Subgroup.subset_closure (mem_union_left _ (mem_image_of_mem _ ha))
  have hBH : ∀ b ∈ B, b * b₁⁻¹ ∈ H := fun b hb =>
    Subgroup.subset_closure (mem_union_right _ (mem_image_of_mem _ hb))
  have hne : H ≠ ⊥ := fun hbot => by
    refine h1 ⟨card_le_one.2 fun a ha a' ha' => ?_, card_le_one.2 fun b hb b' hb' => ?_⟩
    · have h := hAH a ha; have h' := hAH a' ha'
      rw [hbot, Subgroup.mem_bot, inv_mul_eq_one] at h h'
      rw [← h, ← h']
    · have h := hBH b hb; have h' := hBH b' hb'
      rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at h h'
      rw [h, h']
  obtain ⟨ψ, hψ⟩ := hG H ⟨gens, rfl⟩ hne
  -- the heights and the elements of greatest height
  let f : G → ℤ := fun x => if h : x ∈ H then (ψ ⟨x, h⟩).toAdd else 0
  have hf : ∀ x y, x ∈ H → y ∈ H → f (x * y) = f x + f y := fun x y hx hy => by
    simp only [f, dif_pos hx, dif_pos hy, dif_pos (mul_mem hx hy), ← toAdd_mul, ← map_mul]
    rfl
  obtain ⟨am, ham, hmaxA⟩ := A.exists_max_image (fun a => f (a₁⁻¹ * a)) hA
  obtain ⟨bm, hbm, hmaxB⟩ := B.exists_max_image (fun b => f (b * b₁⁻¹)) hB
  set A' := A.filter fun a => f (a₁⁻¹ * a) = f (a₁⁻¹ * am)
  set B' := B.filter fun b => f (b * b₁⁻¹) = f (bm * b₁⁻¹)
  have hlt : A'.card + B'.card < n := by
    have hA' : A'.card ≤ A.card := card_filter_le _ _
    have hB' : B'.card ≤ B.card := card_filter_le _ _
    by_contra hge
    have h0 : f 1 = 0 := by
      have h := hf 1 1 (one_mem H) (one_mem H)
      rw [one_mul] at h; omega
    have hAeq : A' = A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hBeq : B' = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hA0 : ∀ a ∈ A, f (a₁⁻¹ * a) = 0 := fun a ha => by
      have h := (mem_filter.1 (hAeq ▸ ha : a ∈ A')).2
      have h' := (mem_filter.1 (hAeq ▸ ha₁ : a₁ ∈ A')).2
      rw [inv_mul_cancel] at h'
      omega
    have hB0 : ∀ b ∈ B, f (b * b₁⁻¹) = 0 := fun b hb => by
      have h := (mem_filter.1 (hBeq ▸ hb : b ∈ B')).2
      have h' := (mem_filter.1 (hBeq ▸ hb₁ : b₁ ∈ B')).2
      rw [mul_inv_cancel] at h'
      omega
    refine hψ (MonoidHom.ext fun ⟨x, hx⟩ => ?_)
    have hker : H ≤ ψ.ker.map H.subtype := (Subgroup.closure_le _).2 fun y hy => by
      have hyH : y ∈ H := Subgroup.subset_closure hy
      refine ⟨⟨y, hyH⟩, MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_), rfl⟩
      have : f y = 0 := by
        rcases mem_union.1 hy with h | h <;> obtain ⟨z, hz, rfl⟩ := mem_image.1 h
        exacts [hA0 z hz, hB0 z hz]
      simpa [f, dif_pos hyH] using this
    obtain ⟨z, hz, rfl⟩ := hker hx
    exact MonoidHom.mem_ker.1 hz
  obtain ⟨a, ha, b, hb, hu⟩ := ih _ hlt A' B' rfl ⟨am, mem_filter.2 ⟨ham, rfl⟩⟩
    ⟨bm, mem_filter.2 ⟨hbm, rfl⟩⟩
  obtain ⟨haA, hfa⟩ := mem_filter.1 ha
  obtain ⟨hbB, hfb⟩ := mem_filter.1 hb
  refine ⟨a, haA, b, hbB, fun a' b' ha' hb' heq => ?_⟩
  have hsum : f (a₁⁻¹ * a') + f (b' * b₁⁻¹) = f (a₁⁻¹ * a) + f (b * b₁⁻¹) := by
    rw [← hf _ _ (hAH _ ha') (hBH _ hb'), ← hf _ _ (hAH _ haA) (hBH _ hbB),
      mul_assoc, ← mul_assoc a', heq, mul_assoc a, ← mul_assoc a₁⁻¹]
  have := hmaxA a' ha'
  have := hmaxB b' hb'
  exact hu (mem_filter.2 ⟨ha', by omega⟩) (mem_filter.2 ⟨hb', by omega⟩) heq

end TreeSpelling
