import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.LanglandsTheory.Main.Proofs.CompactLift

/-!
# The compact objects of a compactly generated infinity-category are essentially small

In a compactly generated infinity-category every compact object is a retract of one of a small set
of generators.  A retract is determined up to equivalence by its idempotent, and the generators have
small sets of endomorphisms up to homotopy, so the compact objects form an essentially small full
subcategory.

See more: Lurie, *Higher topos theory*, Remark 5.4.2.13.

## Main results

* `FurtherNotions.PerfectStack.exists_small_model_of_isCardinalCompact`: the small model.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat
open scoped Cardinal

namespace FurtherNotions.PerfectStack

/-- Two retracts of one object with the same idempotent are isomorphic. -/
theorem nonempty_iso_of_retract {D : Type*} [Category D] {x y z : D} (r : Retract x z)
    (s : Retract y z) (h : r.r ≫ r.i = s.r ≫ s.i) : Nonempty (x ≅ y) :=
  ⟨{ hom := r.i ≫ s.r
     inv := s.i ≫ r.r
     hom_inv_id := by
       rw [Category.assoc, ← Category.assoc s.r, ← h, Category.assoc, r.retract_assoc, r.retract]
     inv_hom_id := by
       rw [Category.assoc, ← Category.assoc r.r, h, Category.assoc, s.retract_assoc, s.retract] }⟩

/-- **The compact objects of a compactly generated infinity-category are essentially small**: the
full subcategory on them is equivalent to a small infinity-category. -/
theorem exists_small_model_of_isCardinalCompact {C : SSet.{w + 1}}
    (hC : InfinityCat.IsCompactlyGenerated.{w} C) {P : Set (C _⦋0⦌)}
    (hP : ∀ x ∈ P, SSet.IsCardinalCompact.{w} ℵ₀ x) :
    ∃ (A : SSet.{w + 1}) (_ : ∀ n, Small.{w} (A.obj n))
      (φ : A ⟶ (InfinityCat.fullSubcomplex C P : SSet.{w + 1})), InfinityCat.IsEquivalence φ := by
  classical
  have := hC.1
  have hfill := hasSmallFillers_of_locallySmall hC.2.2.1
  obtain ⟨S, -, hS, J, hJ, φ, hφ⟩ :=
    LanglandsTheory.exists_small_isIndCompletion_of_isCompactlyGenerated hC
  have hSJ := hS.equivalence_comp hφ
  let g : J _⦋0⦌ → C _⦋0⦌ := fun j => (φ ≫ (InfinityCat.fullSubcomplex C S).ι).app _ j
  let H : C _⦋0⦌ → ((truncation 2).obj C).HomotopyCategory := fun x =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x
  have hret : ∀ x ∈ P, ∃ j, Nonempty (Retract (H x) (H (g j))) := fun x hx =>
    hSJ.exists_retract (hP x hx)
  have : Small.{w} (J _⦋0⦌) := hJ _
  have : ∀ j, Small.{w} (H (g j) ⟶ H (g j)) := fun j => hfill.small_hom _ _
  -- the members of `P` are labelled by the idempotents of the generators
  let R : Set (Σ j, H (g j) ⟶ H (g j)) :=
    {e | ∃ x ∈ P, ∃ r : Retract (H x) (H (g e.1)), r.r ≫ r.i = e.2}
  choose v hv r hr using fun e : R => e.2
  let T : Set ((InfinityCat.fullSubcomplex C P : SSet.{w + 1}) _⦋0⦌) :=
    Set.range fun e : R => ⟨v e, (vertex_mem_fullSubcomplex_iff _).2 (hv e)⟩
  have : Small.{w} T := small_range _
  refine exists_small_model (hfill.fullSubcomplex P) T fun c => ?_
  have hc : c.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 c.2
  obtain ⟨j, ⟨s⟩⟩ := hret c.1 hc
  let e : R := ⟨⟨j, s.r ≫ s.i⟩, c.1, hc, s, rfl⟩
  exact ⟨_, ⟨e, rfl⟩, vertexIso_fullSubcomplex (nonempty_iso_of_retract (r e) s (hr e))⟩

end FurtherNotions.PerfectStack
