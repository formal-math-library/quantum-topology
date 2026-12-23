import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Strongly initial vertices and full simplicial subsets

A strongly initial vertex is strongly initial in every full simplicial subset containing it, and
a vertex strongly initial in the full simplicial subset on all vertices is strongly initial.

## Main results

* `InfinityCat.IsStronglyInitial.fullSubcomplex`
* `InfinityCat.IsStronglyInitial.of_fullSubcomplex_univ`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {X : SSet.{u}}

/-- A strongly initial vertex is strongly initial in a full simplicial subset containing it. -/
theorem IsStronglyInitial.fullSubcomplex {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    {P : Set (X _⦋0⦌)} (h : x ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u})) ⟨x, h⟩ := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ (InfinityCat.fullSubcomplex X P).ι) (congrArg Subtype.val hσ)
  have hmem : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, τ.app _ y ∈ P := fun y => by
    have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ]
    rw [show τ.app _ y = (σ.app (op ⦋0⦌) ⟨y, hy⟩).1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨y, hy⟩]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app (op ⦋0⦌) ⟨y, hy⟩).2
  refine ⟨Subcomplex.lift τ (range_le_fullSubcomplex _ hmem), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
  exact hτ

/-- A vertex strongly initial in the full simplicial subset on all vertices is strongly
initial. -/
theorem IsStronglyInitial.of_fullSubcomplex_univ {x : X _⦋0⦌}
    {h : x ∈ (InfinityCat.fullSubcomplex X Set.univ).obj (op ⦋0⦌)}
    (hx : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex X Set.univ : SSet.{u})) ⟨x, h⟩) :
    IsStronglyInitial x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (Subcomplex.lift σ (range_le_fullSubcomplex _ fun _ => Set.mem_univ _))
    (Subtype.ext hσ)
  refine ⟨τ ≫ (InfinityCat.fullSubcomplex X Set.univ).ι, ?_⟩
  rw [reassoc_of% hτ, Subcomplex.lift_ι]

end InfinityCat
