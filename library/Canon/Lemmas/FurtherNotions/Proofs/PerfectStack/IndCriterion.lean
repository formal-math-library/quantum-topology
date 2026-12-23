import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallFillers
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactObjects

/-!
# Infinity-categories that are the Ind-completion of a class of objects

A cocomplete infinity-category is the Ind-completion of a class of its objects that is closed under
retracts, and essentially small, exactly when it is compactly generated and the class consists of
the compact objects.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.11 and 5.3.4.17; Ben-Zvi, Francis and
Nadler, *Integral transforms and Drinfeld centers*, proof of Proposition 3.9.

## Main results

* `FurtherNotions.PerfectStack.isCompactlyGenerated_and_forall_iff`: the statement.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite
open scoped Cardinal

namespace FurtherNotions.PerfectStack

/-- **A cocomplete infinity-category is compactly generated, with the objects in `P` as the compact
ones, exactly when it is the Ind-completion of the essentially small full subcategory on `P`**, for
a class `P` that is closed under retracts. -/
theorem isCompactlyGenerated_and_forall_iff {C : SSet.{u + 1}} [Quasicategory C]
    (hco : SSet.IsCocomplete.{u} C) {P : Set (C _⦋0⦌)}
    (hP : ∀ x, ∀ y ∈ P, Nonempty (Retract
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x)
      (Truncated.HomotopyCategory.mk y)) → x ∈ P) :
    (InfinityCat.IsCompactlyGenerated.{u} C ∧ ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ x ∈ P) ↔
      (∃ (A : SSet.{u + 1}) (_ : ∀ n, Small.{u} (A.obj n))
        (φ : A ⟶ (InfinityCat.fullSubcomplex C P : SSet.{u + 1})), InfinityCat.IsEquivalence φ) ∧
        IsIndCompletion.{u} (InfinityCat.fullSubcomplex C P).ι := by
  refine ⟨fun ⟨hC, hc⟩ => ⟨exists_small_model_of_isCardinalCompact hC fun x hx => (hc x).2 hx,
    hC.isIndCompletion hc⟩, fun ⟨⟨A, hA, φ, hφ⟩, hI⟩ => ?_⟩
  have : Small.{u} (A _⦋0⦌) := hA _
  have : Small.{u} (Set.range fun a => (φ.app (op ⦋0⦌) a).1) := small_range _
  refine ⟨isCompactlyGenerated_of_isIndCompletion hI hco (hI.hasSmallFillers hφ).locallySmall
    (S := Set.range fun a => (φ.app (op ⦋0⦌) a).1) ?_ fun x hx => ?_, fun x => ⟨fun hx => ?_,
      fun hx => hI.2.2.2.2.1 ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 (φ.app _ a).2
  · obtain ⟨b, hb⟩ := hφ.exists_vertexIso_app ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    obtain ⟨m⟩ := nonempty_hoIso_map (InfinityCat.fullSubcomplex C P).ι hb
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq m.hom
    refine ⟨_, ⟨b, rfl⟩, e, (isInvertibleEdge_iff_isIso_class e).2 ?_⟩
    rw [he]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  · obtain ⟨a, hr⟩ := hI.exists_retract hx
    exact hP x _ ((vertex_mem_fullSubcomplex_iff _).1 a.2) hr

end FurtherNotions.PerfectStack
