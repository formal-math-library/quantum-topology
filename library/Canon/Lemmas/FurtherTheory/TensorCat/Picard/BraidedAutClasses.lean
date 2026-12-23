/-
The group of braided autoequivalences in terms of functors.
-/
import Canon.TensorCat.Picard.AutoequivalenceGroup

/-!
# The group of braided autoequivalences in terms of functors

The elements of `FurtherTheory.BraidedAutGroup k C` are the classes of the `k`-linear braided
autoequivalences of `C` up to monoidal natural isomorphism, and the product comes from composition.

## Main result

* `FurtherTheory.exists_class_braidedAutGroup`: the classes and their products.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace FurtherTheory

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- **The elements of the group are the classes of braided autoequivalences.**  Two of them have one
class exactly when a monoidal natural isomorphism joins them, and the product of the classes of `F`
and `G` is that of the composite which applies `G` first. -/
theorem exists_class_braidedAutGroup :
    ∃ c : BraidedAutGroupoid k C → BraidedAutGroup k C, Function.Surjective c ∧
      (∀ F G, c F = c G ↔
        ∃ e : F.of.obj.toFunctor ≅ G.of.obj.toFunctor, NatTrans.IsMonoidal e.hom) ∧
      ∀ F G H, c F * c G = c H ↔
        ∃ e : G.of.obj.toFunctor ⋙ F.of.obj.toFunctor ≅ H.of.obj.toFunctor,
          NatTrans.IsMonoidal e.hom := by
  have h (F G : BraidedAutGroupoid k C) : (toSkeleton F : BraidedAutGroup k C) = toSkeleton G ↔
      ∃ e : F.of.obj.toFunctor ≅ G.of.obj.toFunctor, NatTrans.IsMonoidal e.hom := by
    refine toSkeleton_eq_toSkeleton_iff.trans
      ⟨fun ⟨e⟩ => ?_, fun ⟨e, he⟩ => ⟨BraidedEquivalenceGroupoid.isoMk e he⟩⟩
    let η := BraidedEquivalenceGroupoid.natTrans e.hom
    exact ⟨asIso η, inferInstanceAs (NatTrans.IsMonoidal η)⟩
  exact ⟨toSkeleton, Quotient.mk_surjective, h, fun F G H =>
    (Eq.congr_left (Skeleton.toSkeleton_tensorObj F G).symm).trans (h (F ⊗ G) H)⟩

end FurtherTheory
