import Canon.Lemmas.Hopf.TwistLegs
import Canon.Lemmas.Hopf.KleinFour

/-!
# Cocycles from two group-like involutions

For group-like involutions `a`, `b` of a commutative Hopf algebra `A` over a ring `k` in which
`2` is invertible, the element `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a unit of `A ⊗ A`
(`Hopf.TwistLegs.bicharacterTwist`) and satisfies the cocycle condition
(`Hopf.TwistLegs.bicharacterTwist_cocycle`).

In the group algebra of `ℤˣ × ℤˣ`, with the generators `a = (-1, 1)` and `b = (1, -1)`, this
gives the unit `Hopf.TwistLegs.kleinTwist`; the unit `1 ⊗ a` (`Hopf.TwistLegs.oneTmulGenA`)
does not satisfy the cocycle condition.
-/

open TensorProduct

namespace Hopf.TwistLegs

section Bicharacter

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  [Invertible (2 : k)]

/-- For involutions `a`, `b`, the unit `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of `A ⊗ A`, which is
its own inverse. -/
def bicharacterTwist (a b : A) (ha : a * a = 1) (hb : b * b = 1) : (A ⊗[k] A)ˣ :=
  ⟨Bicharacter.rMatrix k a b, Bicharacter.rMatrix k a b, Bicharacter.rMatrix_mul_self a b ha hb,
    Bicharacter.rMatrix_mul_self a b ha hb⟩

variable {a b : A}

/-- The underlying element of the unit `bicharacterTwist a b` is `Bicharacter.rMatrix k a b`. -/
theorem bicharacterTwist_val (ha : a * a = 1) (hb : b * b = 1) :
    (bicharacterTwist (k := k) a b ha hb : A ⊗[k] A) = Bicharacter.rMatrix k a b := rfl

/-- The underlying element of the inverse of the unit `bicharacterTwist a b` is again
`Bicharacter.rMatrix k a b`. -/
theorem bicharacterTwist_inv_val (ha : a * a = 1) (hb : b * b = 1) :
    ((bicharacterTwist (k := k) a b ha hb)⁻¹ : (A ⊗[k] A)ˣ) = Bicharacter.rMatrix k a b := rfl

/-- `(Δ₀ ⊗ id)(φ) = φ₁₃ φ₂₃` for `φ = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`. -/
theorem d1_rMatrix (ha : IsGroupLikeElem k a) (hb : b * b = 1) :
    d1 k A (Bicharacter.rMatrix k a b) =
      i13 k A (Bicharacter.rMatrix k a b) * i23 k A (Bicharacter.rMatrix k a b) :=
  Bicharacter.rTensor_comul_rMatrix ha hb

/-- `(id ⊗ Δ₀)(φ) = φ₁₃ φ₁₂` for `φ = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`. -/
theorem d2_rMatrix (ha : a * a = 1) (hb : IsGroupLikeElem k b) :
    d2 k A (Bicharacter.rMatrix k a b) =
      i13 k A (Bicharacter.rMatrix k a b) * i12 k A (Bicharacter.rMatrix k a b) :=
  Bicharacter.lTensor_comul_rMatrix ha hb

/-- For group-like involutions `a`, `b` of a commutative Hopf algebra, the element
`½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` satisfies the cocycle condition. -/
theorem bicharacterTwist_cocycle (ha : a * a = 1) (hb : b * b = 1)
    (ha' : IsGroupLikeElem k a) (hb' : IsGroupLikeElem k b) :
    i12 k A (bicharacterTwist (k := k) a b ha hb : A ⊗[k] A) *
        d1 k A (bicharacterTwist (k := k) a b ha hb : A ⊗[k] A) =
      i23 k A (bicharacterTwist (k := k) a b ha hb : A ⊗[k] A) *
        d2 k A (bicharacterTwist (k := k) a b ha hb : A ⊗[k] A) := by
  rw [bicharacterTwist_val, d1_rMatrix ha' hb, d2_rMatrix ha hb']
  ring

/-- The element `φ₂₁ φ⁻¹` for `φ = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`. -/
theorem twistR_bicharacterTwist (ha : a * a = 1) (hb : b * b = 1) :
    twistR (bicharacterTwist (k := k) a b ha hb) =
      Bicharacter.rMatrix k b a * Bicharacter.rMatrix k a b := by
  rw [twistR, bicharacterTwist_inv_val, bicharacterTwist_val, τ_apply, Bicharacter.comm_rMatrix]

end Bicharacter

section Klein

variable (k : Type*) [CommRing k]

/-- The unit `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the second tensor power of the group
algebra of `ℤˣ × ℤˣ`, for the generators `a = (-1, 1)` and `b = (1, -1)`. -/
noncomputable def kleinTwist [Invertible (2 : k)] :
    (MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ))ˣ :=
  bicharacterTwist (KleinFour.genA k) (KleinFour.genB k) (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)

/-- The underlying element of the unit `kleinTwist k` is `Bicharacter.rMatrix k` of the two
generators of the four-group. -/
theorem kleinTwist_val [Invertible (2 : k)] :
    (kleinTwist k : MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ)) =
      Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k) := rfl

/-- The unit `kleinTwist k` satisfies the cocycle condition. -/
theorem kleinTwist_cocycle [Invertible (2 : k)] :
    i12 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (kleinTwist k) *
        d1 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (kleinTwist k) =
      i23 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (kleinTwist k) *
        d2 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (kleinTwist k) :=
  bicharacterTwist_cocycle _ _ (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.isGroupLikeElem_genB k)

/-- The element `φ₂₁ φ⁻¹` for `φ = kleinTwist k`. -/
theorem twistR_kleinTwist [Invertible (2 : k)] :
    twistR (kleinTwist k) = Bicharacter.rMatrix k (KleinFour.genB k) (KleinFour.genA k) *
      Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k) :=
  twistR_bicharacterTwist _ _

/-- The element `φ₂₁ φ⁻¹` for `φ = kleinTwist k` is not `1`. -/
theorem rMatrix_mul_rMatrix_ne_one [Invertible (2 : k)] [Nontrivial k] :
    Bicharacter.rMatrix k (KleinFour.genB k) (KleinFour.genA k) *
      Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k) ≠ 1 := by
  rw [← Bicharacter.comm_rMatrix]
  exact KleinFour.comm_rMatrix_mul_rMatrix_ne_one k

/-- The unit `1 ⊗ a` of the second tensor power of the group algebra of `ℤˣ × ℤˣ`, for the
generator `a = (-1, 1)`. -/
noncomputable def oneTmulGenA :
    (MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ))ˣ :=
  mapUnit (Algebra.TensorProduct.includeRight :
      MonoidAlgebra k (ℤˣ × ℤˣ) →ₐ[k] MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ))
    ⟨KleinFour.genA k, KleinFour.genA k, KleinFour.genA_mul_self k, KleinFour.genA_mul_self k⟩

/-- The underlying element of the unit `oneTmulGenA k` is `1 ⊗ₜ a`, with `a` the generator
`KleinFour.genA k`. -/
theorem oneTmulGenA_val :
    (oneTmulGenA k : MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ)) =
      1 ⊗ₜ KleinFour.genA k := rfl

/-- The generator `a` is not the unit of the group algebra. -/
theorem genA_ne_one [Nontrivial k] : KleinFour.genA k ≠ 1 := by
  intro h
  have h' := congrArg ((MonoidAlgebra.basis (ℤˣ × ℤˣ) k).coord (-1, 1)) h
  rw [KleinFour.genA, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    ← KleinFour.of_one_one, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)] at h'
  exact one_ne_zero h'

/-- The unit `1 ⊗ a` does not satisfy the cocycle condition. -/
theorem oneTmulGenA_not_cocycle [Nontrivial k] :
    i12 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (oneTmulGenA k) *
        d1 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (oneTmulGenA k) ≠
      i23 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (oneTmulGenA k) *
        d2 k (MonoidAlgebra k (ℤˣ × ℤˣ)) (oneTmulGenA k) := by
  intro h
  have h1 := e1_eq_algebraMap h
  rw [oneTmulGenA_val] at h1
  simp only [e1_tmul, e2_tmul, Bialgebra.counit_one, one_smul,
    (KleinFour.isGroupLikeElem_genA k).counit_eq_one, map_one] at h1
  exact genA_ne_one k h1

end Klein

end Hopf.TwistLegs
