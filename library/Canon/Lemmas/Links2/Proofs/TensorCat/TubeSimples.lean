/-
Nets on the annulus through simple strands.
-/
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.CutNetsSemisimple
import Canon.Published2.TubeSimples

/-!
# Nets on the annulus through simple strands

A proof about string nets decomposes the nets on the annulus by the simple strands across the
radius. It takes any family of objects with scalar endomorphisms that are orthogonal to each other
and into which every object decomposes. If no member is zero this is a splitting family of simple
objects, and the decomposition is the official one.

## Main results

* `isSimpleSplittingFamily`: such a family of non-zero objects is a splitting family of simple
  objects.
* `simplesEquiv_eq`: the decompositions agree for every such family.
* `fusionEquiv_eq`: the decompositions agree for the simple objects of a fusion category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory DirectSum TensorCat

noncomputable section

namespace Published2.Links.TubeSimples

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : Type*} {S : J → C}

/-- Non-zero objects with scalar endomorphisms that are orthogonal to each other and into which
every object decomposes form a splitting family of simple objects. -/
theorem isSimpleSplittingFamily (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) (hne : ∀ j, ¬ IsZero (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) : IsSimpleSplittingFamily k S := by
  have hs (j : J) : IsSimpleObject k (S j) := by
    refine ⟨fun c d h => ?_, fun f => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
      exact smul_left_injective k (mt (IsZero.iff_id_eq_zero _).2 (hne j)) h
    · obtain ⟨c, rfl⟩ := hend j f
      exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  exact ⟨hs, isSplittingFamily_iff.2 ⟨hs, fun i j hij g => (hS hij).elim g 0,
    fun X => ⟨_, fun m => ⟨(dec X).idx m, (dec X).π m, (dec X).ι m⟩, (dec X).total⟩⟩⟩

/-- The simple objects of a fusion category, one from each isomorphism class, form a splitting
family of simple objects. -/
theorem isSimpleSplittingFamily_out [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C] :
    IsSimpleSplittingFamily k fun a : SimpleClass C => a.out :=
  ⟨(isSplittingFamily_iff.1 (isSplittingFamily_out k)).1, isSplittingFamily_out k⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The decomposition of the nets on the annulus in the proof is the official one, for every
splitting family of simple objects. -/
theorem simplesEquiv_eq [inst : DecidableEq J] (h : IsSimpleSplittingFamily k S)
    (hS : HomOrthogonal S) (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) (V W : C) :
    CutNets.simplesEquiv k S hS hend dec V W = Published2.TubeSimples.equiv h V W := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact LinearEquiv.toLinearMap_injective rfl

/-- The decomposition of the nets on the annulus over a fusion category in the proof is the official
one, for one simple object from each isomorphism class. -/
theorem fusionEquiv_eq [IsAlgClosed k] [IsFusion k C] (V W : C) :
    CutNets.fusionEquiv k V W = Published2.TubeSimples.equiv isSimpleSplittingFamily_out V W :=
  LinearEquiv.toLinearMap_injective rfl

end Published2.Links.TubeSimples

end
