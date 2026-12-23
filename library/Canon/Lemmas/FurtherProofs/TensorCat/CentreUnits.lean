/-
An automorphism of the group of invertible objects of the centre that keeps the underlying objects.
-/
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.CentreLines

/-!
# Invertible objects of the centre with the same underlying object

Let `A` be a finite commutative group whose order is not zero in an algebraically closed field. The
invertible objects of the centre of the `A`-graded vector spaces are the lines of the pairs `(a, χ)`
of an element and a character. A pairing `φ` of `A` with itself gives the automorphism
`(a, χ) ↦ (a, χ * φ a)` of their group. It changes half-braidings, and no underlying object.

* `FurtherProofs.exists_mulEquiv_units_skeleton_centre`: this automorphism.
* `FurtherProofs.exists_pairing_ne_one`: a pairing of the group of order two with values `± 1`.
-/

namespace FurtherProofs

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe u v

/-- For every pairing of `A` with itself other than the trivial one there is an automorphism, not
the identity, of the group of classes of invertible objects of the centre of the `A`-graded vector
spaces that sends each class to one with an isomorphic underlying object. -/
theorem exists_mulEquiv_units_skeleton_centre {k : Type u} [Field k] [IsAlgClosed k] {A : Type v}
    [CommGroup A] [Finite A] (hA : (Nat.card A : k) ≠ 0) (φ : A →* A →* kˣ) (hφ : φ ≠ 1) :
    ∃ α : (Skeleton (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))))ˣ ≃*
        (Skeleton (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))))ˣ,
      α ≠ MulEquiv.refl _ ∧
        ∀ (z w : DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ)))
          (z' : (Skeleton (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))))ˣ),
          (z' : Skeleton (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ)))) = toSkeleton z →
          (α z' : Skeleton (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ)))) = toSkeleton w →
            Nonempty ((DrinfeldCenter.forget _).obj z ≅ (DrinfeldCenter.forget _).obj w) := by
  have hx := FurtherTheory.isGroupOfSimples_centerLine hA
  let E := MulEquiv.ofBijective _ (hx.toUnitsSkeleton_bijective hx.simple_unit)
  let s : A × (A →* kˣ) ≃* A × (A →* kˣ) :=
    { toFun := fun p => (p.1, p.2 * φ p.1)
      invFun := fun p => (p.1, p.2 * (φ p.1)⁻¹)
      left_inv := fun p => Prod.ext rfl (MonoidHom.ext fun x => by simp)
      right_inv := fun p => Prod.ext rfl (MonoidHom.ext fun x => by simp)
      map_mul' := fun p q => Prod.ext rfl (MonoidHom.ext fun x => by simp [mul_mul_mul_comm]) }
  refine ⟨(E.symm.trans s).trans E, fun h => hφ ?_, fun z w z' hz hw => ?_⟩
  · ext1 a
    have h1 := DFunLike.congr_fun h (E (a, 1))
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.refl_apply] at h1
    have h2 := congrArg Prod.snd (E.injective h1)
    exact MonoidHom.ext fun x => by simpa [s] using DFunLike.congr_fun h2 x
  · obtain ⟨p, rfl⟩ := E.surjective z'
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at hw
    obtain ⟨i⟩ := _root_.Quotient.exact (hz : toSkeleton (VecG.centerLine p) = toSkeleton z)
    obtain ⟨j⟩ := _root_.Quotient.exact (hw : toSkeleton (VecG.centerLine (s p)) = toSkeleton w)
    -- the lines of `(a, χ)` and `(a, χ * φ a)` have the same underlying object
    exact ⟨(DrinfeldCenter.forget _).mapIso (show z ≅ VecG.centerLine p from i.symm) ≪≫
      Iso.refl _ ≪≫ (DrinfeldCenter.forget _).mapIso
        (X := (VecG.centerLine (s p) : DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ)))) j⟩

/-- The group of order two has a pairing with itself other than the trivial one, with values in the
units of the complex numbers. -/
theorem exists_pairing_ne_one :
    ∃ φ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* ℂˣ, φ ≠ 1 := by
  let φ₀ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* ℤˣ :=
    { toFun := fun a =>
        { toFun := fun b => if a = 1 ∨ b = 1 then 1 else -1
          map_one' := by revert a; decide
          map_mul' := by revert a; decide }
      map_one' := by ext b; simp
      map_mul' := by
        intro a a'
        ext b
        revert a a' b
        decide }
  let ι : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ : ℤ →* ℂ)
  let φ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* ℂˣ :=
    { toFun := fun a => ι.comp (φ₀ a)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  refine ⟨φ, fun h => ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h1 : ((ι (φ₀ g g) : ℂˣ) : ℂ) = 1 :=
    congrArg Units.val (DFunLike.congr_fun (DFunLike.congr_fun h g) g)
  rw [show φ₀ g g = -1 by decide] at h1
  norm_num [ι] at h1

end FurtherProofs
