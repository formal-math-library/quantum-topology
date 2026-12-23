import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement

/-!
# Equivalences from enough vertices initial over a map

An inner fibration of quasicategories is an equivalence when a set of vertices initial over it
meets every equivalence class of the source and has image meeting every class of the target.

## Main results

* `InfinityCat.isEquivalence_of_isInitialOver_of_essSurj`: the criterion.

See more: Lurie, *Higher algebra*, proof of Theorem 4.7.3.5.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {D C : SSet.{u}}

/-- **The criterion up to equivalence.**  Let `q` be an inner fibration of quasicategories and `P`
a set of vertices initial over it such that every vertex of the source receives an invertible
edge from one in `P` and every vertex of the target one from an image of one in `P`.  Then `q` is
an equivalence. -/
theorem isEquivalence_of_isInitialOver_of_essSurj [Quasicategory D] [Quasicategory C]
    (q : D ⟶ C) [InnerFibration q] {P : Set (D _⦋0⦌)} (hgood : ∀ x ∈ P, IsInitialOver q x)
    (hD : ∀ d, ∃ x ∈ P, ∃ e : Edge x d, IsInvertibleEdge e)
    (hC : ∀ c, ∃ x ∈ P, ∃ e : Edge (q.app _ x) c, IsInvertibleEdge e) : IsEquivalence q := by
  let Q : Set (C _⦋0⦌) := q.app (op ⦋0⦌) '' P
  let r : (fullSubcomplex D P : SSet.{u}) ⟶ (fullSubcomplex C Q : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex D P).ι ≫ q) (range_le_fullSubcomplex _ fun x =>
      ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2, rfl⟩)
  have hr : r ≫ (fullSubcomplex C Q).ι = (fullSubcomplex D P).ι ≫ q := Subcomplex.lift_ι _ _
  have hrgood : ∀ x, IsInitialOver r x := fun x n σ τ hστ hσ => by
    obtain ⟨l, hl, hlq⟩ := hgood x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) n
      (σ ≫ (fullSubcomplex D P).ι) (τ ≫ (fullSubcomplex C Q).ι)
      (by rw [Category.assoc, ← hr, reassoc_of% hστ]) (congrArg Subtype.val hσ)
    have hrange : Subcomplex.range l ≤ fullSubcomplex D P := range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      refine Set.mem_of_eq_of_mem (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ D =>
        φ.app _ ⟨y, hy⟩) hl) ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
    refine ⟨Subcomplex.lift l hrange, ?_, ?_⟩
    · rw [← cancel_mono (fullSubcomplex D P).ι, Category.assoc, Subcomplex.lift_ι, hl]
    · rw [← cancel_mono (fullSubcomplex C Q).ι, Category.assoc, hr, Subcomplex.lift_ι_assoc, hlq]
  have hrsurj : ∀ c, ∃ x, r.app _ x = c := fun c => by
    obtain ⟨x, hx, hxc⟩ := (vertex_mem_fullSubcomplex_iff _).1 c.2
    exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff x).2 hx⟩, Subtype.ext hxc⟩
  have hι : IsEquivalence (fullSubcomplex D P).ι := isEquivalence_fullSubcomplex_ι hD
  have hιQ : IsEquivalence (fullSubcomplex C Q).ι := isEquivalence_fullSubcomplex_ι fun c => by
    obtain ⟨x, hx, e, he⟩ := hC c
    exact ⟨_, ⟨x, hx, rfl⟩, e, he⟩
  have h := (isEquivalence_of_isInitialOver r hrgood hrsurj).comp hιQ
  rw [hr] at h
  exact hι.of_comp_left h

end InfinityCat
