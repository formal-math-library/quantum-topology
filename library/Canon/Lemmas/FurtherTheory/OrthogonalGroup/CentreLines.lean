/-
The simple objects of the centre of the vector spaces graded by a finite abelian group.
-/
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.CenterSMatrix
import Canon.Lemmas.TensorCat.VecG.TwistedCenterEquivalence
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# The group of simple objects of the centre of `Vec_A`

Let `A` be a finite commutative group whose order is not zero in an algebraically closed field.

* `FurtherTheory.isGroupOfSimples_centerLine`: the lines of the pairs of an element and a character
  form the group of simple objects of the centre of the `A`-graded vector spaces.
* `FurtherTheory.braiding_centerLine_self`: the line of `(a, χ)` braids with itself by `χ a`.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe u v

variable {k : Type u} [Field k] {A : Type v} [CommGroup A]

/-- The line of `(a, χ)` braids with itself by the value `χ a`. -/
theorem braiding_centerLine_self (p : A × (A →* kˣ)) :
    (β_ (VecG.centerLine p) (VecG.centerLine p)).hom =
      (p.2 p.1 : k) • 𝟙 (VecG.centerLine p ⊗ VecG.centerLine p) := by
  apply DrinfeldCenter.hom_ext
  rw [DrinfeldCenter.forget_map_smul, CategoryTheory.Functor.map_id]
  change (VecG.liftBraidingIso VecG.centerLineHom VecG.centerLinePairing _
    (VecG.pushObj (1 : mulCocycles₃ A kˣ) VecG.centerLineHom.toMonoidHom
      (VecG.single k (1 : mulCocycles₃ (A × (A →* kˣ)) kˣ) p))).hom = _
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [VecG.liftBraidingIso_hom]
  refine (VecG.mat_mono_apply _ _ _ _ _).trans ((if_pos rfl).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t : k => (p.2 p.1 : k) * t) (VecG.mat_id_apply_self _ _).symm)
  exact (mul_one _).symm

variable [IsAlgClosed k] [Finite A]

/-- A finite commutative group has as many characters as elements. -/
theorem card_character (hA : (Nat.card A : k) ≠ 0) : Nat.card (A →* kˣ) = Nat.card A := by
  have : NeZero (Monoid.exponent A : k) := ⟨fun h => hA (by
    obtain ⟨m, hm⟩ := Group.exponent_dvd_nat_card (G := A)
    rw [hm, Nat.cast_mul, h, zero_mul])⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k

/-- The lines of the pairs of an element and a character form the group of simple objects of the
centre of the graded vector spaces. -/
theorem isGroupOfSimples_centerLine (hA : (Nat.card A : k) ≠ 0) :
    IsGroupOfSimples fun p : A × (A →* kˣ) => VecG.centerLine p := by
  have : Fintype A := Fintype.ofFinite A
  have hcard := card_character hA
  have : Finite (A →* kˣ) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  have : IsFusion k (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))) :=
    VecG.isFusion_drinfeldCenter (Nat.card_eq_fintype_card (α := A) ▸ hA)
  let F := VecG.centerLift (k := k) (G := A) VecG.centerLineHom VecG.centerLinePairing
  have : F.Full := VecG.centerLift_full _ _ fun p q h h' => Prod.ext h (MonoidHom.ext h')
  have : F.EssSurj := by
    refine essSurj_of_FPdimCat_le_rank k F ?_
    rw [DrinfeldCenter.FPdimCat_eq_sq k, VecG.FPdimCat_eq, VecG.rank_eq, Nat.card_prod, hcard, sq,
      Nat.cast_mul]
  have : F.IsEquivalence := { }
  exact (VecG.isGroupOfSimples_single k _).map_of_isEquivalence F

end FurtherTheory
