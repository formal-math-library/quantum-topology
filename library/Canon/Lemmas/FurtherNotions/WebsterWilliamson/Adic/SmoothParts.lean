import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth parts of schemes over a perfect field

Every irreducible closed subset of a scheme of finite type over a perfect field has a nonempty open
part where it is smooth, with the reduced structure.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsSmoothPart f s`: the part `s` is smooth over the base.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isSmoothPart`: the generic smoothness.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FurtherNotions.WebsterWilliamson

/-- A part of a scheme is smooth over the base if it is the image of an immersion of a smooth
scheme. -/
def IsSmoothPart {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Set X) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsImmersion i ∧ Smooth (i ≫ f) ∧ Set.range i = s

/-- Over a perfect field every irreducible closed subset has a nonempty open part on which it is
smooth. -/
theorem exists_isSmoothPart {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {Z : Set X} (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) : ∃ W : Set X, IsOpen W ∧ (Z ∩ W).Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → IsSmoothPart f (Z ∩ W') := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ' hZ
  obtain ⟨Y, i, _, _, hi⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
  rw [hη.def] at hi
  let g := i ≫ f
  obtain ⟨W, hW, hW'⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 g.smoothLocus.2
  refine ⟨W, hW, ⟨i (genericPoint _), hi ▸ ⟨_, rfl⟩, ?_⟩, fun W' h hW₂ ↦ ?_⟩
  · exact hW'.ge g.genericPoint_mem_smoothLocus_of_perfectField
  · let U := i ⁻¹ᵁ ⟨W', hW₂⟩
    refine ⟨_, U.ι ≫ i, inferInstance, ?_, ?_⟩
    · rw [Category.assoc, ← Scheme.Hom.smoothLocus_eq_top_iff,
        ← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_le_iff.1 fun x _ ↦ hW'.le (h x.2)
    · have : Set.range (U.ι ≫ i) = i '' Set.range U.ι := by
        rw [← Set.range_comp]
        rfl
      rw [this, Scheme.Opens.range_ι]
      change i '' (i ⁻¹' W') = _
      rw [Set.image_preimage_eq_range_inter, hi]

end FurtherNotions.WebsterWilliamson
