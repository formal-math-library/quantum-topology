/-
Elements of the two factors of an amalgam over an infinite cyclic group do not commute.
-/
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.OrderOfElement

/-!
# Elements of the factors of an amalgam over a cyclic group

## Main results

* `Subgroup.not_commute_of_amalgam`: in a group with the extension property of an amalgam over
  the powers of two elements of infinite order, elements of the two factors outside the powers do
  not commute.
-/

open Monoid

namespace Subgroup

/-- Let `j₁` and `j₂` be homomorphisms into a group `G` such that any two homomorphisms on their
sources that agree on `ν₁` and `ν₂` extend along them, and let `ν₁` and `ν₂` have infinite order.
Then the images of elements outside the powers of `ν₁` and `ν₂` do not commute. -/
theorem not_commute_of_amalgam {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] {j₁ : G₁ →* G}
    {j₂ : G₂ →* G} {ν₁ : G₁} {ν₂ : G₂} (h₁ : ¬IsOfFinOrder ν₁) (h₂ : ¬IsOfFinOrder ν₂)
    (hex : ∀ (K : Type) [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K), f₁ ν₁ = f₂ ν₂ →
      ∃ f : G →* K, f.comp j₁ = f₁ ∧ f.comp j₂ = f₂)
    {a₁ : G₁} {a₂ : G₂} (ha₁ : a₁ ∉ zpowers ν₁) (ha₂ : a₂ ∉ zpowers ν₂) :
    ¬Commute (j₁ a₁) (j₂ a₂) := by
  intro hc
  -- both factors in one group
  let φ : Bool → Multiplicative ℤ →* G₁ × G₂ := fun b =>
    bif b then (MonoidHom.inl G₁ G₂).comp (zpowersHom G₁ ν₁)
    else (MonoidHom.inr G₁ G₂).comp (zpowersHom G₂ ν₂)
  have hφ : ∀ b, Function.Injective (φ b) := by
    intro b x y h
    refine Multiplicative.toAdd.injective ?_
    cases b
    · exact injective_zpow_iff_not_isOfFinOrder.2 h₂ (congrArg Prod.snd h)
    · exact injective_zpow_iff_not_isOfFinOrder.2 h₁ (congrArg Prod.fst h)
  obtain ⟨f, hf₁, hf₂⟩ := hex (PushoutI φ)
    ((PushoutI.of (φ := φ) true).comp (MonoidHom.inl G₁ G₂))
    ((PushoutI.of (φ := φ) false).comp (MonoidHom.inr G₁ G₂)) (by
      have ht := PushoutI.of_apply_eq_base φ true (Multiplicative.ofAdd 1)
      have hf := PushoutI.of_apply_eq_base φ false (Multiplicative.ofAdd 1)
      simpa [φ] using ht.trans hf.symm)
  have hc' : Commute (PushoutI.of (φ := φ) true (a₁, 1)) (PushoutI.of false (1, a₂)) := by
    have h := hc.map f
    rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hf₁, hf₂] at h
  -- the commutator is a reduced word
  have n₁ : ((a₁, 1) : G₁ × G₂) ∉ (φ true).range := by
    rintro ⟨n, hn⟩
    exact ha₁ ⟨Multiplicative.toAdd n, congrArg Prod.fst hn⟩
  have n₁' : ((a₁, 1) : G₁ × G₂)⁻¹ ∉ (φ true).range := fun h => n₁ (inv_mem_iff.1 h)
  have n₂ : ((1, a₂) : G₁ × G₂) ∉ (φ false).range := by
    rintro ⟨n, hn⟩
    exact ha₂ ⟨Multiplicative.toAdd n, congrArg Prod.snd hn⟩
  have n₂' : ((1, a₂) : G₁ × G₂)⁻¹ ∉ (φ false).range := fun h => n₂ (inv_mem_iff.1 h)
  have ne : ∀ (b : Bool) (x : G₁ × G₂), x ∉ (φ b).range → x ≠ 1 := fun b x h e =>
    h (e ▸ one_mem _)
  let w : CoprodI.Word fun _ : Bool => G₁ × G₂ :=
    ⟨[⟨true, (a₁, 1)⟩, ⟨false, (1, a₂)⟩, ⟨true, (a₁, 1)⁻¹⟩, ⟨false, (1, a₂)⁻¹⟩], by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ne _ _ n₁, ne _ _ n₂, ne _ _ n₁', ne _ _ n₂'⟩, by simp⟩
  have hw : PushoutI.Reduced φ w := by
    intro g hg
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  have := hw.eq_empty_of_mem_range hφ (by
    simp only [w, CoprodI.Word.prod, List.map_cons, List.prod_cons, List.prod_nil, List.map_nil,
      map_mul, PushoutI.ofCoprodI_of, map_inv, mul_one]
    rw [← mul_assoc, ← mul_assoc, hc'.eq, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _)
  simp [w, CoprodI.Word.ext_iff] at this

end Subgroup
