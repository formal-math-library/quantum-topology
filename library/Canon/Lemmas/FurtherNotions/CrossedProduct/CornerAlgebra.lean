/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.CornerChange
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# The `C^*`-algebras of fixed matrices

Let a compact group act on a `C^*`-algebra `A` by automorphisms that respect the involution.  For
an invariant space of functions on the group the fixed matrices over `A` form a `C^*`-algebra, and
those for a space map to those for a larger one.

## Main definitions

* `FurtherNotions.CrossedProduct.fixedStar`: the `C^*`-algebra of the fixed matrices.
* `FurtherNotions.CrossedProduct.raise`: the map to the fixed matrices for a larger space.
-/

open KTheory KTheory.AlgAction Matrix

noncomputable section

namespace FurtherNotions.CrossedProduct

/-- The algebra of the fixed matrices is closed. -/
theorem isClosed_fixedMatrices {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {α : AlgAction G A} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix κ κ ℂ} (hπ : Continuous π) :
    IsClosed (fixedMatrices α π : Set (Matrix κ κ A)) := by
  have h : (fixedMatrices α π : Set (Matrix κ κ A)) = ⋂ g, {T | α.twist π π g T = T} := by
    ext T
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq
    (Continuous.uncurry_left (f := α.twist π π) g (continuous_twist hπ hπ)) continuous_id

/-- The product with two scalar matrices of which the second is a left inverse of the first, as a
homomorphism. -/
def sandwichHom {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {i : Matrix κ' κ ℂ} {q : Matrix κ κ' ℂ} (hqi : q * i = 1) :
    Matrix κ κ A →ₙₐ[ℂ] Matrix κ' κ' A where
  toFun T := sandwich i T q
  map_smul' c T := sandwich_smul c i T q
  map_zero' := by
    ext k l
    simp [sandwich_apply]
  map_add' T S := sandwich_add i T S q
  map_mul' T S := by rw [sandwich_mul_sandwich, hqi, sandwich_one]

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {A : Type*} [NonUnitalCStarAlgebra A] {α : AlgAction G A}
  (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a)) (V : InvariantSpace G)

/-- The fixed matrices for an invariant space, in the `C^*`-algebra of the matrices over `A`. -/
def fixedStar : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin V.dim) (Fin V.dim) A) where
  carrier := {T | CStarMatrix.ofMatrix.symm T ∈ fixedMatrices α V.rep}
  add_mem' {T S} h h' := (fixedMatrices α V.rep).add_mem' (a := CStarMatrix.ofMatrix.symm T)
    (b := CStarMatrix.ofMatrix.symm S) h h'
  zero_mem' := (fixedMatrices α V.rep).zero_mem'
  smul_mem' c T h := (fixedMatrices α V.rep).smul_mem' c (x := CStarMatrix.ofMatrix.symm T) h
  mul_mem' {T S} h h' := (fixedMatrices α V.rep).mul_mem' (a := CStarMatrix.ofMatrix.symm T)
    (b := CStarMatrix.ofMatrix.symm S) h h'
  star_mem' h := conjTranspose_mem_fixedMatrices V hα h

/-- The `C^*`-algebra of the fixed matrices is closed in that of the matrices. -/
theorem isClosed_fixedStar :
    IsClosed (fixedStar hα V : Set (CStarMatrix (Fin V.dim) (Fin V.dim) A)) :=
  (isClosed_fixedMatrices V.continuous_rep).preimage
    (CStarMatrix.ofMatrixL (A := A) (m := Fin V.dim) (n := Fin V.dim)).symm.continuous

/-- The `C^*`-algebra of the fixed matrices for an invariant space. -/
def FixedMatrix : Type _ := fixedStar hα V

instance : NonUnitalCStarAlgebra (FixedMatrix hα V) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (fixedStar hα V)
    (h_closed := isClosed_fixedStar hα V)

/-- The fixed matrices as matrices. -/
def fixedVal : FixedMatrix hα V →ₙₐ[ℂ] Matrix (Fin V.dim) (Fin V.dim) A where
  toFun := fun T : fixedStar hα V => CStarMatrix.ofMatrix.symm T.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The algebra is that of the fixed matrices. -/
theorem isFixedModel_fixedVal : IsFixedModel α V.rep (fixedVal hα V) where
  injective := fun (_ _ : fixedStar hα V) h => Subtype.ext h
  mem_iff T := ⟨fun h => ⟨(⟨CStarMatrix.ofMatrix T, h⟩ : fixedStar hα V), rfl⟩,
    fun ⟨(T' : fixedStar hα V), h⟩ => h ▸ T'.2⟩

variable {hα V}

/-- The matrix is fixed. -/
theorem fixedVal_mem (T : FixedMatrix hα V) : fixedVal hα V T ∈ fixedMatrices α V.rep :=
  ((isFixedModel_fixedVal hα V).mem_iff _).2 ⟨T, rfl⟩

/-- The matrix of an adjoint is the adjoint matrix. -/
theorem fixedVal_star (T : FixedMatrix hα V) : fixedVal hα V (star T) = (fixedVal hα V T)ᴴ := rfl

variable (hα) {V' : InvariantSpace G} (h : V ≤ V')

/-- The fixed matrices for an invariant space as fixed matrices for a larger one. -/
def raise : FixedMatrix hα V →ₙₐ[ℂ] FixedMatrix hα V' :=
  let φ := (sandwichHom (InvariantSpace.conjTranspose_inclusion_mul h)).comp (fixedVal hα V)
  { toFun := fun T => (⟨CStarMatrix.ofMatrix (φ T), sandwich_inclusion_mem V h (fixedVal_mem T)⟩ :
      fixedStar hα V')
    map_smul' := fun c T => Subtype.ext (map_smul φ c T)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' := fun T S => Subtype.ext (map_add φ T S)
    map_mul' := fun T S => Subtype.ext (map_mul φ T S) }

/-- The values of the map to the fixed matrices for a larger space. -/
theorem fixedVal_raise (T : FixedMatrix hα V) : fixedVal hα V' (raise hα h T) =
    sandwich (V.inclusion V') (fixedVal hα V T) (V.inclusion V')ᴴ := rfl

/-- The map is that of a direct summand of a representation. -/
theorem isSummandMap_raise : IsSummandMap V.rep V'.rep (fixedVal hα V) (fixedVal hα V')
    (V.inclusion V') (V.inclusion V')ᴴ (raise hα h) where
  mul_eq_one := InvariantSpace.conjTranspose_inclusion_mul h
  rep_mul_incl := InvariantSpace.rep_mul_inclusion h
  rep_mul_proj g := by
    have h₁ := congrArg conjTranspose (InvariantSpace.rep_mul_inclusion h g⁻¹)
    rw [conjTranspose_mul, conjTranspose_mul, V.rep_inv, V'.rep_inv, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at h₁
    exact h₁.symm
  map_eq := fixedVal_raise hα h

end FurtherNotions.CrossedProduct
