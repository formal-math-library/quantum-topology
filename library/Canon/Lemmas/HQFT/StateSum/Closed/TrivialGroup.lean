/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.HQFT.StateSum.Reps
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The trivial group

Over a trivial group a fusion graded category is finite semisimple spherical, its dimension is
that of the neutral component, and the state sum invariant of Barrett and Westbury is the
positional sum of the weights of representatives.

* `HQFT.StateSum.Reps.isFiniteSemisimpleSpherical`, `HQFT.StateSum.Reps.categoryDim_eq`.
* `HQFT.StateSum.Reps.invariant_eq_positionalSum`.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open CategoryTheory.Limits

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- Over a trivial group every object has degree one. -/
theorem component_one (X : C) : γ.component 1 X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  exact γ.of_iso e.symm
    (γ.biproduct_mem 1 b hb fun i => Subsingleton.elim (g i) 1 ▸ hY i)

omit [Subsingleton G] in
/-- Isomorphic representatives of one degree are equal. -/
theorem eq_of_iso {a : G} {i j : Fin (R.n a)} (h : Nonempty (R.S a i ≅ R.S a j)) : i = j := by
  have h' := R.isLabelFamily.eq_of_iso (i := ⟨a, i⟩) (j := ⟨a, j⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

/-- Over a trivial group every simple object is one of the representatives. -/
theorem exists_iso {X : C} (hX : IsSimpleObject k X) : ∃ i, Nonempty (X ≅ R.S 1 i) := by
  obtain ⟨⟨a, i⟩, ha, hi⟩ := R.isLabelFamily.exists_iso_of_covers (R.covers 1) (component_one X) hX
  subst ha
  exact ⟨i, hi⟩

/-- Over a trivial group the representatives split the category. -/
theorem isSplittingFamily : IsSplittingFamily k (R.S 1) := by
  refine isSplittingFamily_iff.2 ⟨(R.isRepresentative 1).end_scalar,
    (R.isRepresentative 1).eq_zero, fun X => ?_⟩
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ :=
    (R.isRepresentative 1).exists_decomposition X (component_one X)
  refine ⟨m, fun l => ⟨s l, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
  calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [IsBilimit.total hb]; simp

include R in
/-- Over a trivial group a fusion graded category is finite semisimple spherical. -/
theorem isFiniteSemisimpleSpherical (hγ : γ.IsGFusion k) : IsFiniteSemisimpleSpherical k C := by
  refine ⟨⟨inferInstance, hγ.isNonDegenerate, Set.range (R.S 1),
    R.isSplittingFamily.of_complete (fun a => ?_) (fun a b h => ?_) fun X hX => ?_⟩,
    (Set.finite_range fun i => Quotient.mk (isIsomorphicSetoid C) (R.S 1 i)).subset ?_⟩
  · obtain ⟨_, i, rfl⟩ := a
    exact (R.isRepresentative 1).end_scalar i
  · obtain ⟨_, i, rfl⟩ := a
    obtain ⟨_, j, rfl⟩ := b
    obtain rfl := R.eq_of_iso h
    rfl
  · obtain ⟨i, hi⟩ := R.exists_iso hX
    exact ⟨⟨R.S 1 i, i, rfl⟩, hi⟩
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := R.exists_iso hX
    exact ⟨i, Quotient.sound ⟨e.symm⟩⟩

/-- Over a trivial group the dimension of the category is that of the representatives. -/
theorem categoryDim_eq :
    IsAdditiveSpherical.categoryDim k C = PivotalCategoryB.categoryDim k (R.S 1) :=
  IsAdditiveSpherical.categoryDim_eq_of_complete (R.isRepresentative 1).end_scalar
    (fun _ _ h => R.eq_of_iso h) fun _ hX => R.exists_iso hX

include R in
/-- A set of simple objects, one in each isomorphism class, exists over a trivial group. -/
theorem exists_simpleSet :
    ∃ J : Set {X : C // IsSimpleObject k X}, ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)) := by
  refine ⟨Set.range fun i => ⟨R.S 1 i, (R.isRepresentative 1).end_scalar i⟩, fun X hX => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := R.exists_iso hX
  refine ⟨_, ⟨⟨i, rfl⟩, ⟨e⟩⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, ⟨e'⟩⟩
  obtain rfl := R.eq_of_iso ⟨e.symm ≪≫ e'⟩
  rfl

open Classical in
/-- Over a trivial group the invariant of Barrett and Westbury is the positional sum of the
weights of the representatives, whatever the degrees. -/
theorem invariant_eq_positionalSum (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (h : V → V → G) :
    _root_.StateSum.invariant k J K P =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ K.vertices.ncard *
        _root_.StateSum.positionalSum R.gp R.gn ∅
          (fun u v j => if j.1 = h u v then R.weight j else 0) (fun _ _ _ _ => 1) K P := by
  obtain ⟨e, he⟩ : ∃ e : J ≃ R.Label, ∀ a : J, Nonempty ((a.1 : C) ≅ R.obj (e a)) :=
    exists_equiv_of_complete (S := fun a : J => (a.1 : C)) (S' := R.obj) (fun a => a.1.2)
      (fun a b hab => by
        obtain ⟨c, -, hc⟩ := hJ a.1.1 a.1.2
        exact Subtype.ext ((hc a.1 ⟨a.2, ⟨Iso.refl _⟩⟩).trans (hc b.1 ⟨b.2, hab⟩).symm))
      (fun X hX => by
        obtain ⟨c, ⟨hc, hiso⟩, -⟩ := hJ X hX
        exact ⟨⟨c, hc⟩, hiso⟩)
      R.isLabelFamily.isSimpleObject (fun _ _ hij => R.isLabelFamily.eq_of_iso hij)
      fun X hX => by
        obtain ⟨i, hi⟩ := R.exists_iso hX
        exact ⟨⟨1, i⟩, hi⟩
  unfold _root_.StateSum.invariant
  rw [if_pos ⟨hK, hP, hJ⟩, R.categoryDim_eq]
  refine congrArg _ (finsum_eq_of_bijective (fun ℓ => e ∘ ℓ)
    (Equiv.arrowCongr (Equiv.refl _) e).bijective fun ℓ => ?_)
  simp only [Set.mem_empty_iff_false, exists_false, if_false, finprod_one, mul_one]
  refine congrArg₂ (· * ·)
    (simplicialInvariant_categoryModel_eq R hK hP (e ∘ ℓ) _ fun d => he (ℓ d))
    (finprod_congr fun d => ?_)
  rw [if_pos (Subsingleton.elim _ _), Reps.weight, _root_.StateSum.sphericalTrace_id,
    _root_.StateSum.sphericalTrace_id]
  exact PivotalCategoryB.scalarDim_eq_of_iso k (he (ℓ d)).some

end HQFT.StateSum.Reps

end
