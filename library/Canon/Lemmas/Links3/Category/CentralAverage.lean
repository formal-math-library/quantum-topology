/-
Averaging a morphism over the simple objects of a semisimple pivotal category.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Averages over a splitting family

Let `S` be a finite splitting family of a linear pivotal category `C` whose unit object is simple.
The sum `CenterAveraging.average` over `S`, with the dual objects and the dimensions of the pivotal
structure, of a morphism between two objects of the Drinfeld centre is a morphism of the centre.

* `Published3.average_comm_of_isSplittingFamily`: it commutes with the half-braidings.
* `Published3.average_map_of_isSpherical`: in a spherical category it multiplies a morphism of the
  centre by the sum of the squares of the dimensions.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open TensorCat TensorCat.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} [Fintype ι] {S : ι → C}

/-- The average of a morphism over a splitting family commutes with the half-braidings. -/
theorem average_comm_of_isSplittingFamily (hS : IsSplittingFamily k S)
    (h1 : IsSimpleObject k (𝟙_ C)) (X Y : TensorCat.DrinfeldCenter C)
    (t : (forget C).obj X ⟶ (forget C).obj Y) (U : C) :
    letI := fun i => PivotalCategoryB.leftDualPairing (S i)
    letI a := CenterAveraging.average S (fun i => (S i)ᘁ)
      (fun i => PivotalCategoryB.scalarDim k (S i)) X Y t
    a ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ a := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have o : HomOrthogonal S := fun i j hij =>
    ⟨fun f g => (hS.eq_zero_of_ne hij f).trans (hS.eq_zero_of_ne hij g).symm⟩
  have hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i) := fun i f =>
    (hS.exists_smul_id_eq i f).imp fun _ h => h.symm
  have hd : ∀ i, Pivotal.leftTrace (S i) (S i)ᘁ (𝟙 (S i)) =
      PivotalCategoryB.scalarDim k (S i) • 𝟙 (𝟙_ C) := fun i =>
    (PivotalCategoryB.leftTrace_eq (𝟙 (S i))).symm.trans
      (endScalar_smul_id_eq h1 (PivotalCategoryB.dim (S i))).symm
  have hu : ∃ u, Nonempty (S u ≅ 𝟙_ C) := (hS.exists_iso h1).imp fun _ ⟨e⟩ => ⟨e.symm⟩
  have hdec : ∀ Z : C, Nonempty (Decomposition S Z) := fun Z => by
    obtain ⟨n, a, ha⟩ := hS.exists_sum_comp_eq_id Z
    exact Decomposition.nonempty_of_sum_comp_eq_id o hs (fun m => (a m).1) (fun m => (a m).2.1)
      (fun m => (a m).2.2) ha
  exact CenterAveraging.average_comm S (fun i => (S i)ᘁ) _ hd o hs hS.id_ne_zero hu hdec X Y t U

/-- In a spherical category the average of a morphism of the Drinfeld centre is this morphism times
the sum of the squares of the dimensions. -/
theorem average_map_of_isSpherical [IsSpherical C] (h1 : IsSimpleObject k (𝟙_ C)) (S : ι → C)
    {X Y : TensorCat.DrinfeldCenter C} (φ : X ⟶ Y) :
    letI := fun i => PivotalCategoryB.leftDualPairing (S i)
    CenterAveraging.average S (fun i => (S i)ᘁ) (fun i => PivotalCategoryB.scalarDim k (S i)) X Y
      ((forget C).map φ) = PivotalCategoryB.categoryDim k S • (forget C).map φ := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have hd : ∀ i, Pivotal.rightTrace (S i) (S i)ᘁ (𝟙 (S i)) =
      PivotalCategoryB.scalarDim k (S i) • 𝟙 (𝟙_ C) := fun i => by
    rw [← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq h1 (PivotalCategoryB.dim (S i))).symm
  refine (CenterAveraging.average_map S (fun i => (S i)ᘁ) _ _ hd φ).trans ?_
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp_rw [pow_two]

end Published3

end
