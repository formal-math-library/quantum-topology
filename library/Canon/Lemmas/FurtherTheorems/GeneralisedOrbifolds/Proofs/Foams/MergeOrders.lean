/-
Merging two finite linear orders.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order

/-!
# Merging two finite linear orders

Two finite linear orders contain smaller ones, whose disjoint union has been put in one linear
order. Then the disjoint union of the large orders has a linear order that extends this one and the
orders of the parts.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_merge_orders`: the common order.
-/

open Function Finset

namespace FurtherTheorems.GeneralisedOrbifolds

/-- An order `h` on the disjoint union of `Fin p` and `Fin q` extends to the disjoint union of
`Fin n` and `Fin m`, which contain them in their order. -/
theorem exists_merge_orders {p q n m N : ℕ} {i₁ : Fin p → Fin n} {i₂ : Fin q → Fin m}
    (h₁ : StrictMono i₁) (h₂ : StrictMono i₂) (h : Fin p ⊕ Fin q ≃ Fin N)
    (hl : StrictMono (h ∘ Sum.inl)) (hr : StrictMono (h ∘ Sum.inr)) :
    ∃ σ : Fin n ⊕ Fin m ≃ Fin (n + m), StrictMono (σ ∘ Sum.inl) ∧ StrictMono (σ ∘ Sum.inr) ∧
      ∀ x y, h x < h y → σ (Sum.map i₁ i₂ x) < σ (Sum.map i₁ i₂ y) := by
  -- the place in the order `h` of the last point of the smaller order up to `a`
  let key {k l : ℕ} (i : Fin k → Fin l) (g : Fin k → Fin N) (a : Fin l) : ℕ :=
    (univ.filter fun u => i u ≤ a).sup fun u => (g u : ℕ) + 1
  have hkey {k l : ℕ} {i : Fin k → Fin l} {g : Fin k → Fin N} (hi : StrictMono i)
      (hg : StrictMono g) (u : Fin k) : key i g (i u) = (g u : ℕ) + 1 := by
    refine le_antisymm (Finset.sup_le fun v hv => Nat.succ_le_succ ?_)
      (le_sup (f := fun u => (g u : ℕ) + 1) (by simp))
    exact hg.monotone (hi.le_iff_le.1 (mem_filter.1 hv).2)
  have hmono {k l : ℕ} (i : Fin k → Fin l) (g : Fin k → Fin N) : Monotone (key i g) :=
    fun a b hab => sup_mono (monotone_filter_right _ fun u _ hu => hu.trans hab)
  let F : Fin n ⊕ Fin m → ℕ ×ₗ (Fin n ⊕ₗ Fin m) := fun x =>
    toLex (Sum.elim (key i₁ (h ∘ Sum.inl)) (key i₂ (h ∘ Sum.inr)) x, toLex x)
  have hF : Injective F := fun x y e => toLex.injective (congrArg (fun z => (ofLex z).2) e)
  have hc : (univ.image F).card = n + m := by
    rw [card_image_of_injective _ hF]
    simp
  let σ : Fin n ⊕ Fin m ≃ Fin (n + m) :=
    (Equiv.ofBijective (fun x => (⟨F x, mem_image_of_mem F (mem_univ x)⟩ : univ.image F))
      ⟨fun x y e => hF (congrArg Subtype.val e), fun ⟨y, hy⟩ =>
        let ⟨x, _, e⟩ := mem_image.1 hy
        ⟨x, Subtype.ext e⟩⟩).trans ((univ.image F).orderIsoOfFin hc).symm.toEquiv
  have hσ {x y} (hxy : F x < F y) : σ x < σ y :=
    ((univ.image F).orderIsoOfFin hc).symm.strictMono hxy
  refine ⟨σ, fun a b hab => hσ ?_, fun a b hab => hσ ?_, fun x y hxy => hσ ?_⟩
  · exact Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_of_le_of_lt (hmono _ _ hab.le)
      (Sum.Lex.inl_lt_inl_iff.2 hab))
  · exact Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_of_le_of_lt (hmono _ _ hab.le)
      (Sum.Lex.inr_lt_inr_iff.2 hab))
  · have e (z : Fin p ⊕ Fin q) : Sum.elim (key i₁ (h ∘ Sum.inl)) (key i₂ (h ∘ Sum.inr))
        (Sum.map i₁ i₂ z) = (h z : ℕ) + 1 := by
      rcases z with u | v
      exacts [hkey h₁ hl u, hkey h₂ hr v]
    exact Prod.Lex.toLex_lt_toLex.2 (.inl (by rw [e, e]; exact Nat.succ_lt_succ hxy))

end FurtherTheorems.GeneralisedOrbifolds
