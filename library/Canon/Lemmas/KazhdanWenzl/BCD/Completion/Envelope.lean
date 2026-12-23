import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Envelope
import Canon.Lemmas.CategoryTheory.KaroubiMultifusion
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.Regular

/-!
# The envelope of a braided category with nondegenerate composition

Let `D` be a linear braided category with right duals, finite-dimensional spaces of morphisms,
regular endomorphisms and nondegenerate composition: for `f ≠ 0` some `f ≫ g` in the opposite
direction is nonzero. The Karoubi envelope of `Mat_ D` is a semisimple tensor category, generated
under sums and summands by the image of `D`, as soon as `End (𝟙_ D)` is the field.

* `CategoryTheory.Idempotents.Karoubi.generatesSummands_envelope`: the image of `D` generates.
* `CategoryTheory.Idempotents.Karoubi.isSemisimple_envelope`: the envelope is semisimple.
* `CategoryTheory.Idempotents.Karoubi.isTensor_envelope`: it is a tensor category.
-/

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

open MonoidalCategory Limits

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon monoidalCategoryStruct monoidalCategory
  TensorCat.matCompletionLinear linear Mat_.embeddingFunctorMonoidal Mat_.embedding_linear
  Mat_.monoidalLinear_envelope toKaroubi_linear rightRigidCategory braidedCategory

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- The image of a category generates the Karoubi envelope of its additive envelope. -/
theorem generatesSummands_envelope :
    GeneratesSummands fun d : D => (Mat_.embedding D ⋙ toKaroubi (Mat_ D)).obj d := by
  classical
  intro Z
  obtain ⟨r, l, i, π, hiπ⟩ := exists_retract_biproduct
    (fun d : D => (Mat_.embedding D ⋙ toKaroubi (Mat_ D)).obj d) (fun d => ⟨d, ⟨Iso.refl _⟩⟩) Z
  let f := fun j => (Mat_.embedding D ⋙ toKaroubi (Mat_ D)).obj (l j)
  refine ⟨r, l, fun a => i ≫ biproduct.π f a, fun a => biproduct.ι f a ≫ π, ?_⟩
  calc ∑ a, (i ≫ biproduct.π f a) ≫ biproduct.ι f a ≫ π
      = i ≫ (∑ a, biproduct.π f a ≫ biproduct.ι f a) ≫ π := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 Z := by rw [biproduct.total, Category.id_comp, hiπ]

variable (k : Type w) [Field k] [Linear k D]

/-- The spaces of morphisms of the additive envelope are finite-dimensional when those of the
category are. -/
theorem finite_hom_mat (hfin : ∀ a b : D, Module.Finite k (a ⟶ b)) (M N : Mat_ D) :
    Module.Finite k (M ⟶ N) := by
  have := hfin
  exact inferInstanceAs (Module.Finite k (∀ (i : M.ι) (j : N.ι), M.X i ⟶ N.X j))

variable (hfin : ∀ a b : D, Module.Finite k (a ⟶ b))
  (hreg : ∀ (a : D) (f : a ⟶ a), ∃ g, f ≫ g ≫ f = f)
  (hnd : ∀ {a b : D} (f : a ⟶ b), f ≠ 0 → ∃ g : b ⟶ a, f ≫ g ≠ 0)

include hfin hreg hnd

/-- All morphisms of the envelope are regular. -/
theorem exists_comp_comp_eq_envelope {X Y : Karoubi (Mat_ D)} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let F := Mat_.embedding D ⋙ toKaroubi (Mat_ D)
  have : HasBinaryBiproducts (Karoubi (Mat_ D)) := hasBinaryBiproducts_of_finite_biproducts _
  refine generatesSummands_envelope.exists_comp_comp_eq k
    (fun P Q => finite_hom k (finite_hom_mat k hfin) P Q) (fun i a => ?_) (fun {i j} f hf => ?_) f
  · obtain ⟨a, rfl⟩ : ∃ a', F.map a' = a := F.map_surjective a
    obtain ⟨b, hb⟩ := hreg i a
    exact ⟨F.map b, by rw [← F.map_comp, ← F.map_comp, hb]⟩
  · obtain ⟨f, rfl⟩ : ∃ f', F.map f' = f := F.map_surjective f
    obtain ⟨g, hg⟩ := hnd f fun h => hf (by rw [h, F.map_zero])
    refine ⟨F.map g, fun h => hg (F.map_injective ?_)⟩
    rw [F.map_comp, h, F.map_zero]

/-- The envelope is semisimple. -/
theorem isSemisimple_envelope : TensorCat.IsSemisimple (Karoubi (Mat_ D)) :=
  SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => exists_comp_comp_eq_envelope k hfin hreg hnd f)
    fun P => finite_hom k (finite_hom_mat k hfin) P P

variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  [RightRigidCategory D]

/-- The envelope of a category with scalar endomorphisms of the unit object is a tensor category.-/
theorem isTensor_envelope (hunit : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    TensorCat.IsTensor k (Karoubi (Mat_ D)) := by
  let _ : RigidCategory (Karoubi (Mat_ D)) := BraidedCategory.rigidCategoryOfRightRigidCategory
  let F := Mat_.embedding D ⋙ toKaroubi (Mat_ D)
  refine
    { toIsLocallyFinite := SemisimpleAbelian.isLocallyFinite_of_regular k
        (fun f => exists_comp_comp_eq_envelope k hfin hreg hnd f)
        (fun P Q => finite_hom k (finite_hom_mat k hfin) P Q)
      rigid := ⟨inferInstance⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := monoidalLinear k
      unit_end := ?_ }
  have hmap : Function.Bijective (F.map : (𝟙_ D ⟶ 𝟙_ D) → (F.obj (𝟙_ D) ⟶ F.obj (𝟙_ D))) :=
    ⟨F.map_injective, F.map_surjective⟩
  have key : ⇑(algebraMap k (End (𝟙_ (Karoubi (Mat_ D))))) =
      fun c => F.map (algebraMap k (End (𝟙_ D)) c : 𝟙_ D ⟶ 𝟙_ D) := by
    funext c
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def]
    exact ((F.map_smul c (𝟙 (𝟙_ D))).trans (congrArg (c • ·) (F.map_id (𝟙_ D)))).symm
  exact key ▸ hmap.comp hunit

end CategoryTheory.Idempotents.Karoubi
