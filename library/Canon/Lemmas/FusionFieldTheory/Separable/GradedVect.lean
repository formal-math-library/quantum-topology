/-
Separability and sphericality of graded vector spaces.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Mathlib.FieldTheory.Perfect

/-!
# Graded vector spaces are spherical, separable fusion categories

For a finite group `G` and a field `k`, the category `Vec_G^ω` is a fusion category, spherical
for its canonical pivotal structure, and separable when the order of `G` is not zero in the
perfect field `k`, in particular in characteristic zero (Douglas, Schommer-Pries and Snyder,
Corollary 2.6.8).

* `FusionFieldTheory.isSeparable_finTensorCat_vecG_of_card_ne_zero`,
  `FusionFieldTheory.isSeparable_finTensorCat_vecG`: separability of `Vec_G^ω`.
* `FusionFieldTheory.isFusion_and_isSpherical_vecG`: `Vec_G^ω` is fusion and spherical.
-/

namespace FusionFieldTheory

open CategoryTheory TensorCat groupCohomology

universe w v

section Separable

variable (k : Type w) [Field k] {G : Type v} [Group G] [Finite G]

/-- The category `Vec_G^ω` of a finite group, as a finite tensor category, is separable over a
perfect field in which the order of the group is not zero. -/
theorem isSeparable_finTensorCat_vecG_of_card_ne_zero [PerfectField k]
    (ω : mulCocycles₃ G kˣ) (hG : (Nat.card G : k) ≠ 0) :
    IsSeparable k (VecG.finTensorCat k ω).carrier := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  exact ⟨inferInstance, (VecG.isFusion).toIsMultifusion, inferInstance,
    DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k (VecG k ω),
    (VecG.isFusion_drinfeldCenter hG).toIsMultifusion.toIsSemisimple⟩

/-- The category `Vec_G^ω` of a finite group, as a finite tensor category, is separable over a
field of characteristic zero. -/
theorem isSeparable_finTensorCat_vecG [CharZero k] (ω : mulCocycles₃ G kˣ) :
    IsSeparable k (VecG.finTensorCat k ω).carrier :=
  isSeparable_finTensorCat_vecG_of_card_ne_zero k ω (Nat.cast_ne_zero.2 Nat.card_pos.ne')

end Separable

/-- The category `Vec_G^ω` of a finite group over a field is a fusion category and, with its
canonical pivotal structure, spherical. -/
theorem isFusion_and_isSpherical_vecG (k : Type w) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) : IsFusion k (VecG k ω) ∧ IsSpherical (VecG k ω) :=
  ⟨VecG.isFusion, VecG.instIsSpherical⟩

end FusionFieldTheory
