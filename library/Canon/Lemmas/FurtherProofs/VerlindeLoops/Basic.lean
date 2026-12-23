/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.Lemmas.ConformalBlock.Integrable.LocalExp
import Canon.Lemmas.ConformalBlock.Sugawara.Loops
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Loops with parameters on modules of the affine algebra

A loop `f ⊗ x` whose coefficients lie in a `ℂ`-algebra `R` acts on `R ⊗ V` for each smooth module
`V` of the affine algebra.  A list of root loops has a point of the loop group, the product of its
root points, and a vector of `R ⊗ V`, the product of the exponentials at the vacuum.

## Main definitions

* `LieAlgebra.AffineLaurent.seriesAction`: the action of the loops with coefficients in `R`.
* `LieAlgebra.AffineLaurent.vacua`: the linear forms killed by the loops with values in an algebra
  of series.
* `LieAlgebra.AffineLaurent.Covers`: an endomorphism of `R ⊗ V` over a point of the loop group.
* `HopfAlgebra.CellDatum.wordLoop`: the loop of a word in the root loops.
* `HopfAlgebra.CellDatum.wordVector`: its vector.
* `HopfAlgebra.CellDatum.IsTransition`: the unit by which two such vectors differ.
-/

noncomputable section

open WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ) {R : Type*} [CommRing R] [Algebra ℂ R]

include hρ in
/-- Only finitely many modes of a loop act on a vector of a smooth module. -/
theorem finite_support_tmul_modeMap (f : LaurentSeries R) (x : g) (v : V) :
    (Function.support fun n : ℤ => f.coeff n ⊗ₜ[ℂ] modeMap ρ n x v).Finite := by
  obtain ⟨N, hN⟩ := hρ v
  refine (Set.finite_Ico f.order N).subset fun n hn => ?_
  by_contra h
  rw [Set.mem_Ico, not_and_or, not_le, not_lt] at h
  refine hn (?_ : f.coeff n ⊗ₜ[ℂ] modeMap ρ n x v = 0)
  rcases h with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, TensorProduct.zero_tmul]
  · rw [show modeMap ρ n x v = 0 from
      hN _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega), TensorProduct.tmul_zero]

/-- The loop `f ⊗ x` with coefficients in `R`, from `V` to `R ⊗ V`. -/
def loopVec (f : LaurentSeries R) (x : g) : V →ₗ[ℂ] R ⊗[ℂ] V where
  toFun v := ∑ᶠ n : ℤ, f.coeff n ⊗ₜ[ℂ] modeMap ρ n x v
  map_add' v w := by
    rw [← finsum_add_distrib (finite_support_tmul_modeMap hρ f x v)
      (finite_support_tmul_modeMap hρ f x w)]
    exact finsum_congr fun n => by rw [map_add, TensorProduct.tmul_add]
  map_smul' c v := by
    rw [RingHom.id_apply, smul_finsum]
    exact finsum_congr fun n => by rw [map_smul, TensorProduct.tmul_smul]

/-- The values of `loopVec`. -/
theorem loopVec_apply (f : LaurentSeries R) (x : g) (v : V) :
    loopVec hρ f x v = ∑ᶠ n : ℤ, f.coeff n ⊗ₜ[ℂ] modeMap ρ n x v :=
  rfl

variable (R) in
/-- **The action of loops with coefficients in `R`** on `R ⊗ V`, for a smooth module `V` of the
affine algebra: `f ⊗ x` takes `1 ⊗ v` to the sum of the `fₙ ⊗ (tⁿ ⊗ x) v`. -/
def seriesAction : LaurentSeries R ⊗[ℂ] g →ₗ[ℂ] Module.End R (R ⊗[ℂ] V) :=
  ((LinearMap.liftBaseChangeEquiv R).toLinearMap.restrictScalars ℂ) ∘ₗ
    TensorProduct.lift (LinearMap.mk₂ ℂ (loopVec hρ)
      (fun f f' x => LinearMap.ext fun v => by
        rw [LinearMap.add_apply, loopVec_apply, loopVec_apply, loopVec_apply,
          ← finsum_add_distrib (finite_support_tmul_modeMap hρ f x v)
          (finite_support_tmul_modeMap hρ f' x v)]
        exact finsum_congr fun n => by rw [HahnSeries.coeff_add, TensorProduct.add_tmul])
      (fun c f x => LinearMap.ext fun v => by
        rw [LinearMap.smul_apply, loopVec_apply, loopVec_apply, smul_finsum]
        exact finsum_congr fun n => by rw [HahnSeries.coeff_smul, TensorProduct.smul_tmul'])
      (fun f x y => LinearMap.ext fun v => by
        rw [LinearMap.add_apply, loopVec_apply, loopVec_apply, loopVec_apply,
          ← finsum_add_distrib (finite_support_tmul_modeMap hρ f x v)
          (finite_support_tmul_modeMap hρ f y v)]
        exact finsum_congr fun n => by
          rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add])
      (fun c f x => LinearMap.ext fun v => by
        rw [LinearMap.smul_apply, loopVec_apply, loopVec_apply, smul_finsum]
        exact finsum_congr fun n => by
          rw [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul]))

/-- The action of a loop on a pure tensor. -/
theorem seriesAction_tmul (f : LaurentSeries R) (x : g) (r : R) (v : V) :
    seriesAction hρ R (f ⊗ₜ x) (r ⊗ₜ v) = r • ∑ᶠ n : ℤ, f.coeff n ⊗ₜ[ℂ] modeMap ρ n x v := by
  rw [← loopVec_apply hρ]
  rfl

variable (ρ) in
/-- The **vacua** of an algebra `A` of Laurent series: the linear forms on `V` killed by the loops
`f ⊗ x` with `f ∈ A`.  For the functions on a curve which are regular away from one point these
are the conformal blocks with `V` at that point. -/
def vacua (A : Subalgebra ℂ (LaurentSeries ℂ)) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {φ | ∀ f ∈ A, ∀ (x : g) (v : V), φ (ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v) = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' hφ hψ f hf x v := by rw [LinearMap.add_apply, hφ f hf x v, hψ f hf x v, add_zero]
  smul_mem' c φ hφ f hf x v := by rw [LinearMap.smul_apply, hφ f hf x v, smul_zero]

variable (R) in
/-- The Laurent series over `R` spanned by those of an algebra `A` of series over `ℂ`. -/
def extendSeries (A : Subalgebra ℂ (LaurentSeries ℂ)) : Submodule R (LaurentSeries R) :=
  Submodule.span R ((fun f : LaurentSeries ℂ => f.map (algebraMap ℂ R)) '' A)

variable (R) in
/-- The value of a linear form on `V` at the vectors of `R ⊗ V`. -/
def evalForm (φ : Module.Dual ℂ V) : R ⊗[ℂ] V →ₗ[R] R :=
  (Algebra.linearMap ℂ R ∘ₗ φ).liftBaseChange R

section Covers

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- A loop in the Lie algebra of `Spec H` as a linear map on `H`, the tangent vector at the unit
of the loop group. -/
def loopForm : LaurentSeries R ⊗[ℂ] HopfAlgebra.PointDerivation ℂ H →ₗ[ℂ]
    H →ₗ[ℂ] LaurentSeries R :=
  TensorProduct.lift (LinearMap.smulRightₗ ∘ₗ HopfAlgebra.PointDerivation.toForm ℂ H).flip

variable {κ : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (HopfAlgebra.PointDerivation ℂ H)} {hκs : κ.IsSymm}
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)

/-- The endomorphism `T` of `R ⊗ V` **covers** the point `g` of the loop group: it takes the
action of a loop `x` in the Lie algebra to that of `g x g⁻¹`, up to a scalar. -/
def Covers (g : HopfAlgebra.Points ℂ H (LaurentSeries R)) (T : Module.End R (R ⊗[ℂ] V)) : Prop :=
  ∀ x x' : LaurentSeries R ⊗[ℂ] HopfAlgebra.PointDerivation ℂ H,
    toConv (loopForm x') * g.toConvForm = g.toConvForm * toConv (loopForm x) →
      ∃ r : R, T * seriesAction hρ R x = seriesAction hρ R x' * T + r • T

end Covers

end LieAlgebra.AffineLaurent

namespace HopfAlgebra.CellDatum

open LieAlgebra.AffineLaurent

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)

/-- The values of a root homomorphism at zero. -/
theorem coeff_zero_root (i : ι) (a : H) :
    (D.root i a).coeff 0 = Coalgebra.counit (R := ℂ) a := by
  have h := congrArg (fun p => p.toAlgHom a) ((D.isRootHom i).rootPoint_zero (R := ℂ))
  simpa [rootPoint, Points.toAlgHom_ofAlgHom, Points.toAlgHom_one_apply,
    Polynomial.coeff_zero_eq_aeval_zero] using h

/-- The root vector of `i`, the derivative of its root homomorphism at zero. -/
def rootVector (i : ι) : PointDerivation ℂ H :=
  PointDerivation.mk (Polynomial.lcoeff ℂ 1 ∘ₗ (D.root i).toLinearMap) fun a b => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, Polynomial.lcoeff_apply,
      Polynomial.coeff_mul, ← D.coeff_zero_root i]
    rw [Finset.Nat.antidiagonal_succ]
    simp

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The loop of a word in the root loops: the product of the points `x_i(f)`. -/
def wordLoop (w : List (ι × LaurentSeries R)) : Points ℂ H (LaurentSeries R) :=
  (w.map fun p => D.x p.1 p.2).prod

/-- The vector of a word in the root loops: the product of the exponentials of the loops
`f ⊗ e_i` at the vector `v₀`. -/
def wordVector (v₀ : V) (w : List (ι × LaurentSeries R)) : R ⊗[ℂ] V :=
  w.foldr (fun p v => LieAlgebra.expSum (k := ℂ)
    ((seriesAction hρ R (p.2 ⊗ₜ D.rootVector p.1)).restrictScalars ℂ) v) (1 ⊗ₜ v₀)

variable (ρ) in
/-- An **integrable vacuum module**: it is generated by a non-zero vector killed by the loops
without pole, and the root loops act locally nilpotently. -/
structure IsVacuumModule (v₀ : V) : Prop where
  ne_zero : v₀ ≠ 0
  regular_apply : ∀ (f : LaurentSeries ℂ) (x : PointDerivation ℂ H), (∀ n < 0, f.coeff n = 0) →
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v₀ = 0
  eq_top : ∀ S : Submodule ℂ V, v₀ ∈ S → (∀ u, ∀ v ∈ S, ρ.toLieHom u v ∈ S) → S = ⊤
  exists_pow_apply_eq_zero : ∀ (i : ι) (n : ℤ) (v : V), ∃ k : ℕ,
    (ρ.toLieHom (loop hκ hκs (HahnSeries.single n 1 ⊗ₜ D.rootVector i)) ^ k) v = 0

/-- The unit `c` is the **transition** from the vector of the word `w` to that of the word `w'`
along the point `g` of the loop group: an endomorphism over `g` that preserves the vacua of `A`
takes the first vector to `c` times the second. -/
def IsTransition (v₀ : V) (A : Subalgebra ℂ (LaurentSeries ℂ))
    (g : Points ℂ H (LaurentSeries R)) (w w' : List (ι × LaurentSeries R)) (c : Rˣ) : Prop :=
  ∃ T : Module.End R (R ⊗[ℂ] V), Covers hρ g T ∧
    (∀ φ ∈ vacua ρ A, evalForm R φ ∘ₗ T = evalForm R φ) ∧
    T (D.wordVector hρ v₀ w) = c • D.wordVector hρ v₀ w'

end HopfAlgebra.CellDatum
