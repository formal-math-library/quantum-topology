import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SphericalExamples

/-!
# A spherical category with an object of dimension `-1`

The lines graded by `ℤ/2`, with the pivotal structure of the sign character: a semisimple spherical
category with two classes of simple objects, the unit object and one of dimension `-1`.

* `FurtherTheory.SignCategory`: the category.
* `FurtherTheory.SignCategory.line`: its two simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace FurtherTheory

/-- The lines graded by `ℤ/2` over `ℚ`. -/
def SignCategory : Type :=
  Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))

namespace SignCategory

instance : Category.{0} SignCategory :=
  inferInstanceAs (Category (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : MonoidalCategory SignCategory :=
  inferInstanceAs (MonoidalCategory (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : RightRigidCategory SignCategory :=
  inferInstanceAs (RightRigidCategory (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : PivotalCategoryB SignCategory :=
  Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2)) Pointed.signCharacter
    Pointed.signCharacter_add

instance : Preadditive SignCategory :=
  inferInstanceAs (Preadditive (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : Linear ℚ SignCategory :=
  inferInstanceAs (Linear ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : MonoidalPreadditive SignCategory :=
  inferInstanceAs (MonoidalPreadditive (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : MonoidalLinear ℚ SignCategory :=
  inferInstanceAs (MonoidalLinear ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))

instance : IsAdditiveSpherical ℚ SignCategory where
  toIsSpherical := Pointed.isSpherical_pivotalOfCharacter _ Pointed.signCharacter_add
    Pointed.signCharacter_mul_self
  algebraMap_bijective := Pointed.bijective_algebraMap_end _
  finite_hom := Pointed.finite_hom

/-- The simple object of each degree. -/
def line (g : ZMod 2) : {X : SignCategory // IsSimpleObject ℚ X} :=
  ⟨(⟨g⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))), Pointed.bijective_algebraMap_end _⟩

/-- The category is semisimple spherical. -/
theorem isSemisimpleSpherical : IsSemisimpleSpherical ℚ SignCategory := by
  refine ⟨inferInstance, fun x y => ⟨fun f hf =>
    Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero _ Pointed.signCharacter_add f hf,
      fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero' _ Pointed.signCharacter_add g
        hg⟩, Set.univ, ?_⟩
  refine isSplittingFamily_iff.2 ⟨fun _ => Pointed.bijective_algebraMap_end _,
    fun i j hij f => Pointed.eq_zero_of_deg_ne f fun h => hij (Subtype.ext ?_),
    fun z => ⟨1, fun _ => ⟨⟨z, Set.mem_univ z⟩, 𝟙 z, 𝟙 z⟩, by simp⟩⟩
  obtain ⟨⟨a⟩, _⟩ := i
  obtain ⟨⟨b⟩, _⟩ := j
  exact congrArg Pointed.mk h

/-- It has finitely many simple objects. -/
theorem isFiniteSemisimpleSpherical : IsFiniteSemisimpleSpherical ℚ SignCategory := by
  have : Finite SignCategory := Finite.of_injective
    (β := ZMod 2) (fun X : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)) => X.deg) fun X Y h => by
      obtain ⟨a⟩ := X
      obtain ⟨b⟩ := Y
      exact congrArg Pointed.mk h
  exact ⟨isSemisimpleSpherical, (Set.toFinite _).image _⟩

/-- Every object is isomorphic to exactly one of the two lines. -/
theorem existsUnique_iso (X : SignCategory) : ∃! g, Nonempty (X ≅ (line g : SignCategory)) :=
  ⟨Pointed.deg X, ⟨Iso.refl _⟩, fun _ ⟨e⟩ => (Pointed.deg_eq_of_iso e).symm⟩

/-- The dimensions are the signs. -/
theorem scalarDim_line (g : ZMod 2) :
    PivotalCategoryB.scalarDim ℚ (line g : SignCategory) = (Pointed.signCharacter g : ℚ) := by
  refine (Pointed.scalarDim_pivotalOfCharacter _ Pointed.signCharacter_add _).trans ?_
  exact congrArg Units.val (inv_eq_of_mul_eq_one_left (Pointed.signCharacter_mul_self g))

/-- The dimension of the category is `2`. -/
theorem colourDim_line : DefectTQFT.colourDim ℚ line Finset.univ = 2 := by
  have h (g : ZMod 2) : PivotalCategoryB.scalarDim ℚ (line g : SignCategory) ^ 2 = 1 := by
    rw [scalarDim_line, sq, ← Units.val_mul, Pointed.signCharacter_mul_self, Units.val_one]
  rw [DefectTQFT.colourDim, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp [h]

end SignCategory

end FurtherTheory

end
