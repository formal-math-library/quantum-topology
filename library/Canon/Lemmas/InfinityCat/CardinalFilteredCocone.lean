import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Filtered nerves of preorders, by cocone spaces

`SSet.IsCardinalFiltered` asks, of a quasicategory, that the simplicial set of cocones of every
diagram with fewer than `κ` nondegenerate simplices has a vertex.  For the nerve of a preorder
these cocones are the upper bounds of the diagram, so that the nerve is `κ`-filtered in this
sense exactly when every set of fewer than `κ` elements has an upper bound.

## Main results

* `SSet.isCardinalFiltered_nerve_iff_bddAbove`: the criterion for nerves of preorders.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

open InfinityCat.DiscreteDiagram

/-- The nerve of a preorder is `κ`-filtered, in the sense of cocone spaces, exactly when every
set of fewer than `κ` elements has an upper bound. -/
theorem isCardinalFiltered_nerve_iff_bddAbove {P : Type u} [Preorder P] (κ : Cardinal.{w}) :
    IsCardinalFiltered κ (nerve P) ↔ ∀ S : Set P, HasCardinalLT S κ → BddAbove S := by
  constructor
  · rintro ⟨-, h⟩ S hS
    obtain ⟨f, hf⟩ := exists_surjective_N S
    have hg : Function.Surjective fun t : (sset S).N =>
        (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, (sset S).nonDegenerate n) :=
      fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
    obtain ⟨c⟩ := h (sset S) (hom (C := nerve P) fun s => ComposableArrows.mk₀ s.1)
      (hS.of_surjective _ (hg.comp hf))
    refine ⟨nerveEquiv (coconeApex c), fun s hs => ?_⟩
    have hb := (exists_coconeApex_eq_nerve_iff _ _).1 ⟨c, rfl⟩
    have hm := hb ⟨(⟨s, hs⟩ : S), rfl⟩
    exact (congrArg nerveEquiv (hom_app_zero (C := nerve P)
      (fun s : S => ComposableArrows.mk₀ s.1) ⟨s, hs⟩)).symm.le.trans hm
  · intro h
    refine ⟨inferInstance, fun A p hA => ?_⟩
    obtain ⟨b, hb⟩ := h (Set.range fun k : A _⦋0⦌ => nerveEquiv (p.app _ k))
      ((HasCardinalLT.of_injective hA (fun k : A _⦋0⦌ => (⟨0, k, by
        rw [nondegenerate_zero]; trivial⟩ : Σ n : ℕ, A.nonDegenerate n)) fun k k' e => by
          simpa using e).of_surjective _ Set.rangeFactorization_surjective)
    obtain ⟨c, -⟩ := (exists_coconeApex_eq_nerve_iff p b).2 hb
    exact ⟨c⟩

end SSet
