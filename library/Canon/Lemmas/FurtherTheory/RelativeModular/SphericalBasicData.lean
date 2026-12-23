/-
Basic data of relative spherical categories.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousSpherical
import Canon.Lemmas.FurtherTheory.RelativeModular.GenericPair
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Families
import Canon.Lemmas.FurtherTheory.RelativeModular.SignedBasicData

/-!
# Basic data of relative spherical categories

A graded category whose generic degrees are semisimple with finitely many simple objects is relative
spherical for every function without zeros on these simple objects that is invariant under duality
and respects the partial traces of the endomorphisms of `V ⊗ W`. One object of every isomorphism
class of these simple objects makes basic data when those isomorphic to their duals have the
Frobenius–Schur indicator `1`.

## Main results

* `RelativeModular.IsAmbidextrousSpherical.of_ambidextrous`: the category is relative
  spherical.
* `FurtherTheory.BasicData.indicator_eq_one`: basic data need the indicator `1`.
* `RelativeModular.IsRelativeSpherical.nonempty_basicData`: representatives have basic data.
* `RelativeModular.IsGrading.add_self_eq_zero`: the degree of a simple object isomorphic to its
  dual.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- A graded category is relative spherical when its generic degrees are semisimple with finitely
many simple objects, on which a function without zeros is invariant under duality and respects the
partial traces of all endomorphisms of tensor products of two of them. -/
theorem IsAmbidextrousSpherical.of_ambidextrous (unit_simple : ModifiedTrace.IsSimple k (𝟙_ C))
    (small : IsSmallSymmetric X) (grading : IsGrading 𝒞) (unit_mem : 𝒞 0 (𝟙_ C))
    (generic_semisimple : ∀ g : G, g ∉ X → ∀ V : C, 𝒞 g V →
      ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
        b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i))
    (generic_hom_eq_zero : ∀ g : G, g ∉ X → ∀ V W : C, 𝒞 g V → 𝒞 g W →
      ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W → IsEmpty (V ≅ W) →
        ∀ f : V ⟶ W, f = 0)
    (generic_finite : ∀ g : G, g ∉ X → ∃ (n : ℕ) (S : Fin n → C),
      ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ i, Nonempty (V ≅ S i))
    (dim_ne_zero : ∀ V : C, IsGenericSimple k 𝒞 X V → d V ≠ 0)
    (dim_rightDual : ∀ V : C, IsGenericSimple k 𝒞 X V → d (Vᘁ : C) = d V)
    (ambidextrous : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
      ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k),
        TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f = a • 𝟙 V →
          TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f = b • 𝟙 W →
            d V * a = d W * b) : IsAmbidextrousSpherical k 𝒞 X d where
  toIsRelativeSpherical := by
    obtain ⟨I, V, hV, h0, hI⟩ := FurtherTheorems.RelativeSpherical.exists_family grading
      (fun _ => Iff.rfl) (fun g hg => (Supplements.isSemisimpleClass_iff_isSimple
        unit_simple).2 ⟨generic_semisimple g hg, generic_hom_eq_zero g hg⟩) generic_finite
    exact ⟨unit_simple, small, grading, unit_mem, ⟨I, V, hV, h0, hI⟩,
      FurtherTheory.isTrivalentAmbidextrous_of_isGrading small.1 grading (fun _ => Iff.rfl)
        dim_rightDual ambidextrous, dim_ne_zero⟩
  ambidextrous := ambidextrous

/-- A simple object isomorphic to its dual and to a member of a family with basic data has the
Frobenius–Schur indicator `1`. -/
theorem _root_.FurtherTheory.BasicData.indicator_eq_one {I : Type*} {V : I → C}
    (D : FurtherTheory.BasicData k V) {W : C} (hs : ModifiedTrace.IsSimple k W) {i : I}
    (e : W ≅ V i) (u : W ≅ (Wᘁ : C)) : FrobeniusSchur.indicator k 2 W = 1 := by
  obtain ⟨e', he'⟩ : ∃ e' : ((V i)ᘁ : C) ≅ (Wᘁ : C), e'.hom = rightAdjointMate e.hom :=
    ⟨⟨rightAdjointMate e.hom, rightAdjointMate e.inv,
      by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]⟩, rfl⟩
  have hq : D.star i = i := D.star_eq_iff.2 ⟨e.symm ≪≫ u ≪≫ e'.symm⟩
  refine (FurtherTheorems.RelativeSpherical.pairing_eq_iff_indicator hs (e ≪≫ D.iso _ _ hq ≪≫ e')).1
    ((FurtherTheory.familyIso_iff _ _).2 ?_)
  have h := (FurtherTheory.familyIso_iff _ _).1 (D.pairing_eq _ _ hq hq)
  simp only [Iso.trans_hom, he', comp_rightAdjointMate, Category.assoc]
  rw [← reassoc_of% PivotalCategoryB.pivotalIso_naturality e.hom, ← reassoc_of% h]

/-- A family with exactly one object of every isomorphism class of generic simple objects has basic
data when its members isomorphic to their duals have the Frobenius–Schur indicator `1`. -/
theorem IsRelativeSpherical.nonempty_basicData (h : IsRelativeSpherical k 𝒞 X d) {I : Type*}
    {V : I → C} (hV : ∀ i, IsGenericSimple k 𝒞 X (V i))
    (hu : ∀ W, IsGenericSimple k 𝒞 X W → ∃! i, Nonempty (W ≅ V i))
    (hν : ∀ i, Nonempty (V i ≅ ((V i)ᘁ : C)) → FrobeniusSchur.indicator k 2 (V i) = 1) :
    Nonempty (FurtherTheory.BasicData k V) :=
  FurtherTheorems.RelativeSpherical.nonempty_basicData h.grading (fun _ => Iff.rfl)
    h.isSemisimpleClass hV hu h.small.1 hν

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The degree of a simple object isomorphic to its dual is its own opposite. -/
theorem IsGrading.add_self_eq_zero (h𝒞 : IsGrading 𝒞) {g : G} {V : C}
    (hs : ModifiedTrace.IsSimple k V) (hV : 𝒞 g V) (u : V ≅ (Vᘁ : C)) : g + g = 0 :=
  eq_neg_iff_add_eq_zero.1 (by_contra fun h => hs.id_ne_zero (by
    rw [← u.hom_inv_id, h𝒞.eq_zero_of_ne hV (h𝒞.rightDual_mem hV) h u.hom, zero_comp]))

end RelativeModular
