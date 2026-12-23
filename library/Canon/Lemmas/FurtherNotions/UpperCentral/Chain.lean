/-
Semisimple nilpotent tensor categories are built from the vector spaces by graded extensions.
-/
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSums
import Canon.Lemmas.FurtherNotions.UpperCentral.Nilpotent
import Canon.Lemmas.FurtherNotions.UpperCentral.TrivialSubcategory
import Canon.Lemmas.FurtherNotions.UpperCentral.UniversalGrading

/-!
# Semisimple nilpotent tensor categories and graded extensions

The adjoint subcategory of a semisimple tensor category is the component of degree `1` of its
universal grading. So one reaches a semisimple nilpotent tensor category from the vector spaces by
finitely many graded extensions, and statements about such categories can be proved by induction
along these extensions.

* `TensorCat.IsNilpotent.induction_of_isSemisimple`
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherNotions.UpperCentral

universe w v u

/-- **Induction on semisimple nilpotent tensor categories.** A property of categories holds for
every semisimple nilpotent tensor category if it holds for the categories that are tensor equivalent
to the finite-dimensional vector spaces, and holds for a semisimple tensor category `C` as soon as
it holds for the component of degree `1` of some faithful grading of `C`. -/
theorem IsNilpotent.induction_of_isSemisimple {k : Type w} [Field k]
    {motive : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C],
      Prop}
    (vec : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C],
      IsTensorEquivalent k C (FGModuleCat.{w} k) → motive C)
    (extension : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsTensor k C] [IsSemisimple C] (G : Type u) [Group G] (γ : Grading G C), γ.IsFaithful →
      IsSemisimple (γ.component 1).FullSubcategory →
      IsNilpotent k (γ.component 1).FullSubcategory → motive (γ.component 1).FullSubcategory →
      motive C)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsSemisimple C] (h : IsNilpotent k C) : motive C := by
  have key (n : ℕ) : ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [RightRigidCategory C] [LeftRigidCategory C] [IsTensor k C] [IsSemisimple C],
      (∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → adjointSeries C n ≤ Q) → motive C := by
    induction n with
    | zero =>
      intro C _ _ _ _ _ _ _ _ hn
      exact vec C (isTensorEquivalent_fgModuleCat_of_forall k fun Q hQ X => hn Q hQ X trivial)
    | succ n ih =>
      intro C _ _ _ _ _ _ _ _ hn
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
      have : Simple (𝟙_ C) := simple_of_exists_bicone_simple_of_bijective k
        (exists_bicone_simple k (𝟙_ C)) IsTensor.unit_end
      let P := (universalGrading C).component 1
      have hP : P.IsSerreTensorSubcategory :=
        isSerreTensorSubcategory_component_one (universalGrading C)
      have := hP.1
      have := isClosedUnderFiniteProducts P
      have := preservesFiniteLimits_ι P
      have := preservesFiniteColimits_ι P
      have : P.IsStableUnderRetracts := ⟨fun r h => P.prop_of_mono r.i h⟩
      have := isTensor_fullSubcategory P k hP
      have hs := SemisimpleAbelian.isSemisimple_fullSubcategory k P
      let _ := IsMultitensor.rigidCategory k P.FullSubcategory
      have hD := adjointSeries_le_of_le P.ι (by rwa [essImage_ι]) (m := 1)
        (by rw [essImage_ι, ← universalGrading_component_one]) (n := n) (by rwa [Nat.add_comm])
      exact extension C (UniversalGroup C) (universalGrading C) universalGrading_isFaithful hs
        ((isNilpotent_iff_isUpperCentralNilpotent k _).2
          ((FurtherNotions.isUpperCentralNilpotent_iff_exists_le k).2 ⟨n, hD⟩))
        (ih P.FullSubcategory hD)
  have := h.1
  let _ := IsLocallyFinite.toAbelian k C
  let _ := IsMultitensor.rigidCategory k C
  obtain ⟨n, hn⟩ := (FurtherNotions.isUpperCentralNilpotent_iff_exists_le k).1
    ((isNilpotent_iff_isUpperCentralNilpotent k C).1 h)
  exact key n C hn

end TensorCat
