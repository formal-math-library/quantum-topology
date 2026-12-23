import Canon.Lemmas.FurtherTheory.TambaraYamagami.GradedFusion
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.SphericalFusion
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Tambara–Yamagami category of the group with three elements

Over `ℂ`, with the bicharacter `χ(a, b) = exp(2πi a b / 3)` and the positive square root of `1/3`,
and with the spherical structure in which all dimensions are positive: three invertible objects and
an object `m` of dimension `√3`.

* `FurtherTheory.TYThree`: the category.
* `FurtherTheory.TYThree.simple`: its simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat TambaraYamagami

noncomputable section

namespace FurtherTheory

namespace TYThree

/-- The character `j ↦ exp(2πi j / 3)`. -/
def character : Multiplicative (ZMod 3) →* ℂˣ :=
  (ZMod.stdAddChar (N := 3)).toMonoidHom.toHomUnits

theorem val_character (j : ZMod 3) :
    (character (Multiplicative.ofAdd j) : ℂ) = ZMod.stdAddChar j :=
  rfl

/-- The parameters. -/
def datum : Datum ℂ (Multiplicative (ZMod 3)) where
  χ := MonoidHom.mk' (fun a => MonoidHom.mk'
    (fun b => character (Multiplicative.ofAdd (a.toAdd * b.toAdd))) fun b c => by
      rw [toAdd_mul, mul_add, ofAdd_add, map_mul]) fun a b => MonoidHom.ext fun c => by
    change character (Multiplicative.ofAdd ((a * b).toAdd * c.toAdd)) = character _ * character _
    rw [toAdd_mul, add_mul, ofAdd_add, map_mul]
  symm a b := congrArg (fun x => character (Multiplicative.ofAdd x)) (mul_comm _ _)
  nondegenerate a h := by
    have h1 : character (Multiplicative.ofAdd (a.toAdd * 1)) = 1 := h (Multiplicative.ofAdd 1)
    rw [mul_one] at h1
    have h2 := congrArg Units.val h1
    rw [val_character, Units.val_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 3))] at h2
    exact ZMod.injective_stdAddChar h2
  τ := ((√3 : ℝ) : ℂ)⁻¹
  tau_sq := by
    have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
    rw [inv_pow, h, h2]
    norm_num

end TYThree

/-- The Tambara–Yamagami category of the group with three elements. -/
def TYThree : Type 1 :=
  (TY TYThree.datum).1

namespace TYThree

instance : Category.{0} TYThree :=
  inferInstanceAs (Category (TY datum).1)

instance : MonoidalCategory TYThree :=
  inferInstanceAs (MonoidalCategory (TY datum).1)

instance : Preadditive TYThree :=
  inferInstanceAs (Preadditive (TY datum).1)

instance : Linear ℂ TYThree :=
  inferInstanceAs (Linear ℂ (TY datum).1)

instance : MonoidalPreadditive TYThree :=
  inferInstanceAs (MonoidalPreadditive (TY datum).1)

instance : MonoidalLinear ℂ TYThree :=
  inferInstanceAs (MonoidalLinear ℂ (TY datum).1)

/-- The simple objects with the bases of their fusion channels. -/
def channels : FSymbol.Realization ℂ TYThree (fusion (A := Multiplicative (ZMod 3))) :=
  realization datum

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem exists_spherical :
    ∃ (_ : RightRigidCategory TYThree) (_ : PivotalCategoryB TYThree),
      IsSpherical TYThree ∧ (∀ a, PivotalCategoryB.dim (channels.X (some a)) = 𝟙 _) ∧
        PivotalCategoryB.dim (channels.X none) = ((√3 : ℝ) : ℂ) • 𝟙 _ :=
  exists_isSpherical_dim_TY datum _ (by
    have h2 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
    rw [sqrt_three_sq, h2]
    norm_num)

instance : RightRigidCategory TYThree := exists_spherical.choose

instance : PivotalCategoryB TYThree := exists_spherical.choose_spec.choose

instance : IsSpherical TYThree := exists_spherical.choose_spec.choose_spec.1

instance : IsSphericalFusion ℂ TYThree :=
  { isFusion datum with toIsSpherical := inferInstance }

instance : IsAdditiveSpherical ℂ TYThree where
  algebraMap_bijective := (isFusion datum).unit_end
  finite_hom := (isFusion datum).finite_hom

/-- The labels of the simple objects: the elements of the group and `m`. -/
def label : Fin 4 → Option (Multiplicative (ZMod 3)) :=
  ![some (Multiplicative.ofAdd 0), some (Multiplicative.ofAdd 1), some (Multiplicative.ofAdd 2),
    none]

theorem label_bijective : Function.Bijective label := by decide

/-- The simple objects `1`, `g`, `g²` and `m`. -/
abbrev simple (i : Fin 4) : TYThree :=
  channels.X (label i)

theorem isSimpleObject_simple (i : Fin 4) : IsSimpleObject ℂ (simple i) :=
  FurtherTheory.TambaraYamagami.bijective_algebraMap_end_X datum (label i)

theorem eq_of_iso {i j : Fin 4} (h : Nonempty (simple i ≅ simple j)) : i = j :=
  label_bijective.1 (channels.eq_of_iso _ _ h)

theorem exists_iso_simple (X : TYThree) (hX : IsSimpleObject ℂ X) :
    ∃ i, Nonempty (X ≅ simple i) := by
  obtain ⟨s, ⟨e⟩⟩ := @exists_iso_X_of_simple _ _ _ _ _ _ datum X
    ((isSimpleObject_iff_simple_of_isSemisimple ℂ X).1 hX)
  obtain ⟨i, rfl⟩ := label_bijective.2 s
  exact ⟨i, ⟨e.symm⟩⟩

theorem dim_simple (i : Fin 4) :
    PivotalCategoryB.dim (simple i) = (![1, 1, 1, ((√3 : ℝ) : ℂ)] i) • 𝟙 (𝟙_ TYThree) := by
  obtain ⟨-, h1, h2⟩ := exists_spherical.choose_spec.choose_spec
  fin_cases i
  · exact (h1 _).trans (one_smul _ _).symm
  · exact (h1 _).trans (one_smul _ _).symm
  · exact (h1 _).trans (one_smul _ _).symm
  · exact h2

theorem scalarDim_simple (i : Fin 4) :
    PivotalCategoryB.scalarDim ℂ (simple i) = ![1, 1, 1, ((√3 : ℝ) : ℂ)] i := by
  have h0 : 𝟙 (𝟙_ TYThree) ≠ 0 :=
    Grading.id_ne_zero_of_end_bijective (isFusion datum).unit_end
  rw [PivotalCategoryB.scalarDim, dim_simple, endScalar_smul_id ℂ h0]

/-- The dimension of the category is `1 + 1 + 1 + 3`. -/
theorem categoryDim : IsAdditiveSpherical.categoryDim ℂ TYThree = 6 := by
  rw [IsAdditiveSpherical.categoryDim_eq_finsum isSimpleObject_simple (fun _ _ => eq_of_iso)
    exists_iso_simple, finsum_eq_sum_of_fintype, Fin.sum_univ_four, scalarDim_simple,
    scalarDim_simple, scalarDim_simple, scalarDim_simple]
  change (1 : ℂ) ^ 2 + 1 ^ 2 + 1 ^ 2 + ((√3 : ℝ) : ℂ) ^ 2 = 6
  rw [sqrt_three_sq]
  norm_num

end TYThree

end FurtherTheory
