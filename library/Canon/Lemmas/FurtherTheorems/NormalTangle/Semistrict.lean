/-
Monoidal categories with duals, compared with the semistrict ones.
-/
import Canon.Lemmas.DouglasReutter.Strictification.Dagger
import Canon.FurtherTheorems.NormalTangle.Duals

/-!
# Monoidal categories with duals and semistrict ones

Baez and Dolan give the axioms for duals in strict monoidal categories, with `x** = x`.  Every such
category, braided or symmetric as it may be, is a monoidal category with duals in which equations
between objects are coherent unitary isomorphisms, and every one of these is equivalent to a strict
one by a functor that respects the whole structure.

## Main definitions

* `FurtherTheorems.CategoryWithDuals.ofStrict`, `FurtherTheorems.CategoryWithDuals.ofSemistrict`: a
  semistrict monoidal category with duals is a monoidal category with duals.

## Main results

* `FurtherTheorems.CategoryWithDuals.exists_semistrict`: every monoidal category with duals is
  equivalent to a semistrict one.
-/

universe v u

open CategoryTheory MonoidalCategory DouglasReutter.SignedWord Functor.IsUnitaryMonoidal

namespace FurtherTheorems.CategoryWithDuals

/-- A strict monoidal category with duals, in which `x** = x` for every object `x`, is a monoidal
category with duals, for the braidings that `k` asks for. -/
def ofStrict {k : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [TensorCat.IsStrictMonoidal C] (D : MonoidalCategoryWithDuals C)
    (b : 0 < k → BraidedCategory C) (h : ∀ hk, letI := b hk; D.IsBraidedWithDuals)
    (hs : ∀ (hk : 1 < k) (X Y : C), letI := b (by omega); (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    CategoryWithDuals.{v, u} k :=
  letI := D.daggerCategory
  letI := D.leftRigidCategory
  letI := D.pivotalCategory
  haveI := D.isDaggerPivotal
  { carrier := C
    braidedCategory := b
    isUnitary_braiding hk :=
      letI := b hk
      haveI := (h hk).isDaggerBraidedPivotal
      IsDaggerBraided.isUnitary_braiding
    isUnitary_balancing hk :=
      letI := b hk
      (h hk).isUnitary_braidedTwist
    symmetry := hs }

/-- A semistrict monoidal category with duals is a monoidal category with duals. -/
def ofSemistrict : {k : ℕ} → SemistrictWithDuals.{u} 1 (k + 1) → CategoryWithDuals.{u, u} k
  | 0, @SemistrictWithDuals.monoidal _ _ _ _ D => ofStrict D (by omega) (by omega) (by omega)
  | 1, @SemistrictWithDuals.braided _ _ _ _ b D h => ofStrict D (fun _ => b) (fun _ => h) (by omega)
  | _ + 2, @SemistrictWithDuals.symmetric _ _ _ _ _ b D h =>
    ofStrict D (fun _ => b.toBraidedCategory) (fun _ => h) fun _ => b.symmetry

/-- Every monoidal category with duals is equivalent to a semistrict one, by a functor that respects
the whole structure.  Every object is the image of some object, up to a unitary isomorphism. -/
theorem exists_semistrict : ∀ {k : ℕ} (C : CategoryWithDuals.{u, u} k),
    ∃ (X : SemistrictWithDuals.{u} 1 (k + 1)) (F : ofSemistrict X ⥤ C) (_ : F.Monoidal),
      (ofSemistrict X).IsFunctor C F ∧ F.IsEquivalence ∧
        ∀ P, ∃ (W : ofSemistrict X) (e : F.obj W ≅ P), IsUnitary e.hom
  | 0, C =>
    letI := daggerRightDuals C
    ⟨.monoidal (DouglasReutter.SignedWord C) (withDuals C), forget C,
      (inferInstance : (forget C).Monoidal),
      ⟨fun _ => rfl, isUnitary_ε (F := forget C), isUnitary_μ (F := forget C), isPivotal_forget,
        by omega⟩,
      (inferInstance : (forget C).IsEquivalence),
      fun P => ⟨⟨[(P, true)]⟩, ρ_ P, IsDaggerMonoidal.isUnitary_rightUnitor P⟩⟩
  | 1, C =>
    letI := daggerRightDuals C
    letI := C.braidedCategory one_pos
    haveI : IsDaggerTortile C :=
      { isUnitary_braiding := C.isUnitary_braiding one_pos
        isUnitary_braidedTwist := C.isUnitary_balancing one_pos }
    ⟨.braided (DouglasReutter.SignedWord C) (withDuals C) isBraidedWithDuals, forget C,
      (inferInstance : (forget C).Monoidal),
      ⟨fun _ => rfl, isUnitary_ε (F := forget C), isUnitary_μ (F := forget C), isPivotal_forget,
        fun _ => Functor.LaxBraided.braided (F := forget C)⟩,
      (inferInstance : (forget C).IsEquivalence),
      fun P => ⟨⟨[(P, true)]⟩, ρ_ P, IsDaggerMonoidal.isUnitary_rightUnitor P⟩⟩
  | k + 2, C =>
    letI := daggerRightDuals C
    letI : SymmetricCategory C :=
      { toBraidedCategory := C.braidedCategory k.succ.succ_pos
        symmetry := C.symmetry (by omega) }
    letI := SymmetricCategory.ofFaithful (forget C)
    haveI : IsDaggerTortile C :=
      { isUnitary_braiding := C.isUnitary_braiding k.succ.succ_pos
        isUnitary_braidedTwist := C.isUnitary_balancing k.succ.succ_pos }
    ⟨.symmetric k (DouglasReutter.SignedWord C) (withDuals C) isBraidedWithDuals, forget C,
      (inferInstance : (forget C).Monoidal),
      ⟨fun _ => rfl, isUnitary_ε (F := forget C), isUnitary_μ (F := forget C), isPivotal_forget,
        fun _ => Functor.LaxBraided.braided (F := forget C)⟩,
      (inferInstance : (forget C).IsEquivalence),
      fun P => ⟨⟨[(P, true)]⟩, ρ_ P, IsDaggerMonoidal.isUnitary_rightUnitor P⟩⟩

end FurtherTheorems.CategoryWithDuals
