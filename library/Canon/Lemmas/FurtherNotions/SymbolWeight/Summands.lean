/-
The summands of the products of simple objects in a multiplicity-free category.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.FurtherNotions.SymbolWeight

/-!
# Products of simple objects without repeated summands

Over an algebraically closed field a semisimple category is multiplicity-free when no two summands
of a product of two simple objects are isomorphic.

## Main results

* `FurtherNotions.isMultiplicityFree_iff_pairwise`: the criterion by the summands.
-/

namespace FurtherNotions

open CategoryTheory Limits MonoidalCategory TensorCat

universe w v u

/-- A semisimple locally finite monoidal category over an algebraically closed field is
multiplicity-free exactly when no two summands are isomorphic in any decomposition of a product
of two simple objects into simple objects. -/
theorem isMultiplicityFree_iff_pairwise {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteBiproducts C]
    [IsLocallyFinite k C] [IsSemisimple C] :
    IsMultiplicityFree k C ↔ ∀ (X Y : C) (n : ℕ) (S : Fin n → C), Simple X → Simple Y →
      (∀ i, Simple (S i)) → Nonempty (X ⊗ Y ≅ ⨁ S) → Pairwise fun i j => IsEmpty (S i ≅ S j) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hfin (X Y : C) := IsLocallyFinite.finite_hom (k := k) X Y
  have hcard (X Y Z : C) (n : ℕ) (S : Fin n → C) (hZ : Simple Z) (hS : ∀ i, Simple (S i))
      (e : X ⊗ Y ≅ ⨁ S) :
      fusionCoeff k X Y Z = (Finset.univ.filter fun i => Nonempty (Z ≅ S i)).card := by
    rw [← finrank_hom_biproduct_of_finrank_end S Z (finrank_endomorphism_simple_eq_one k Z)]
    exact (Linear.homCongr k (Iso.refl Z) e).finrank_eq
  refine ⟨fun h X Y n S hX hY hS ⟨e⟩ i j hij => ⟨fun f => hij ?_⟩, fun h X Y Z hX hY hZ => ?_⟩
  · exact Finset.card_le_one.1 (hcard X Y (S i) n S (hS i) hS e ▸ h X Y (S i) hX hY (hS i)) i
      (by simpa using ⟨Iso.refl _⟩) j (by simpa using ⟨f⟩)
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (X ⊗ Y)
    have e' : X ⊗ Y ≅ ⨁ S := e ≪≫ biproduct.uniqueUpToIso S hb
    rw [hcard X Y Z n S hZ hS e', Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    obtain ⟨f⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨g⟩ := (Finset.mem_filter.1 hj).2
    exact (h X Y n S hX hY hS ⟨e'⟩ hij).false (f.symm ≪≫ g)

end FurtherNotions
