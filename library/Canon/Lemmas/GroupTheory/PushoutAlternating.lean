/-
Alternating products in an amalgam.
-/
import Mathlib.GroupTheory.PushoutI

/-!
# Alternating products in an amalgam

A product of letters of neighbouring different factors, none from the base, lies in a factor only
when it has one letter.

## Main results

* `Monoid.PushoutI.listProd_notMem_range`: the first letter is from another factor.
* `Monoid.PushoutI.listProd_notMem_range_of_two_le`: there are at least two letters.
-/

open Function Monoid

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
  {φ : ∀ i, H →* G i}

/-- An alternating product of letters outside the base is not in the base. -/
theorem listProd_notMem_range_base (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)} (hne : L ≠ [])
    (hchain : L.IsChain fun x y => x.1 ≠ y.1) (hred : ∀ g ∈ L, g.2 ∉ (φ g.1).range) :
    (L.map fun g => of (φ := φ) g.1 g.2).prod ∉ (base φ).range := by
  intro h
  let w : CoprodI.Word G := ⟨L, fun g hg e => hred g hg (e ▸ one_mem _), hchain⟩
  have hw : Reduced φ w := hred
  have e := hw.eq_empty_of_mem_range hφ (by
    have : ofCoprodI (φ := φ) w.prod = (L.map fun g => of (φ := φ) g.1 g.2).prod := by
      rw [CoprodI.Word.prod, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun g _ => ofCoprodI_of _ _)
    rw [this]
    exact h)
  exact hne (congrArg CoprodI.Word.toList e)

/-- An alternating product that starts in another factor is not in a factor. -/
theorem listProd_notMem_range (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)} (hne : L ≠ [])
    (hchain : L.IsChain fun x y => x.1 ≠ y.1) (hred : ∀ g ∈ L, g.2 ∉ (φ g.1).range) {i : ι}
    (hhead : ∀ g ∈ L.head?, g.1 ≠ i) :
    (L.map fun g => of (φ := φ) g.1 g.2).prod ∉ (of (φ := φ) i).range := by
  rintro ⟨x, hx⟩
  by_cases hxH : x ∈ (φ i).range
  · obtain ⟨d, rfl⟩ := hxH
    exact listProd_notMem_range_base hφ hne hchain hred ⟨d, by rw [← hx, of_apply_eq_base]⟩
  · refine listProd_notMem_range_base hφ (List.cons_ne_nil ⟨i, x⁻¹⟩ L)
      (List.isChain_cons.2 ⟨fun g hg => (hhead g hg).symm, hchain⟩) ?_ ⟨1, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact fun h => hxH (inv_mem_iff.1 h)
      · exact hred g hg
    · rw [List.map_cons, List.prod_cons, ← hx, map_one, map_inv, inv_mul_cancel]

/-- An alternating product of at least two letters is in no factor. -/
theorem listProd_notMem_range_of_two_le (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)}
    (hlen : 2 ≤ L.length) (hchain : L.IsChain fun x y => x.1 ≠ y.1)
    (hred : ∀ g ∈ L, g.2 ∉ (φ g.1).range) (i : ι) :
    (L.map fun g => of (φ := φ) g.1 g.2).prod ∉ (of (φ := φ) i).range := by
  classical
  match L, hlen with
  | g :: g' :: L, _ =>
    by_cases hg : g.1 = i
    · obtain ⟨j, y⟩ := g
      obtain rfl : j = i := hg
      rw [List.map_cons, List.prod_cons]
      intro h
      refine listProd_notMem_range hφ (List.cons_ne_nil g' L) (List.isChain_cons.1 hchain).2
        (fun x hx => hred x (List.mem_cons_of_mem _ hx)) ?_
        ((Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.2 ⟨y, rfl⟩)).1 h)
      intro x hx
      exact ((List.isChain_cons.1 hchain).1 x hx).symm
    · exact listProd_notMem_range hφ (List.cons_ne_nil _ _) hchain hred
        fun x hx => by cases hx; exact hg

end Monoid.PushoutI
