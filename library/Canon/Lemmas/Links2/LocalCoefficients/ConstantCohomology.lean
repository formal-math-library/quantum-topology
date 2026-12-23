import Canon.Lemmas.Links2.LocalCoefficients.Classes
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Relative cohomology with constant coefficients

The relative cohomology of a pair with coefficients in a constant system of local coefficients is
the relative singular cohomology with coefficients in the fibre.

## Main definitions

* `Published2.LocalCoefficients.ofConstant X A n`: the singular cochains with values in a module, as
  cochains with coefficients in the constant system.
* `Published2.LocalCoefficients.constantCohomology X A S n`: the isomorphism of the cohomology
  modules.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] (X : Type u) [TopologicalSpace X] (A : ModuleCat.{w} R)

/-- The singular cochains with values in a module are the cochains with coefficients in the constant
system. -/
def ofConstant (n : ℕ) : singularCochain X A n ≃ₗ[R] Cochain (constant X A) n :=
  LinearEquiv.funCongrLeft R A ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm

variable {X A}

/-- The coboundaries are the same. -/
theorem coboundary_ofConstant {n : ℕ} (φ : singularCochain X A n) :
    coboundary (constant X A) n (ofConstant X A n φ) =
      ofConstant X A (n + 1) (singularCoboundary R X A n φ) := by
  refine funext fun σ => ?_
  rw [coboundary, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- The relative cochains are the same. -/
theorem ofConstant_mem_relativeCochains {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    ofConstant X A n φ ∈ relativeCochains (constant X A) S n ↔
      φ ∈ AlgebraicTopology.relativeCochains R X A S n := by
  rw [mem_relativeCochains_iff_forall]
  refine ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm.forall_congr fun σ => ?_
  exact imp_congr Set.range_subset_iff Iff.rfl

/-- The relative cocycles are the same. -/
theorem ofConstant_mem_relativeCocycles {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    ofConstant X A n φ ∈ relativeCocycles (constant X A) S n ↔
      φ ∈ AlgebraicTopology.relativeCocycles R X A S n := by
  refine and_congr ofConstant_mem_relativeCochains ?_
  rw [SetLike.mem_coe, SetLike.mem_coe, LinearMap.mem_ker, coboundary_ofConstant,
    LinearEquiv.map_eq_zero_iff]
  rfl

variable (X A)

/-- The class, with coefficients in the constant system, of a relative cocycle with values in a
module. -/
private def toCohomology (S : Set X) (n : ℕ) :
    AlgebraicTopology.relativeCocycles R X A S n →ₗ[R] relativeCohomology (constant X A) S n :=
  relativeCocycleClass (constant X A) S n ∘ₗ
    (ofConstant X A n).toLinearMap.restrict fun _ => ofConstant_mem_relativeCocycles.2

private theorem surjective_toCohomology (S : Set X) (n : ℕ) :
    Function.Surjective (toCohomology X A S n) := by
  intro y
  obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass (constant X A) S n y
  obtain ⟨φ, hφ⟩ := (ofConstant X A n).surjective c.1
  exact ⟨⟨φ, ofConstant_mem_relativeCocycles.1 (hφ ▸ c.2)⟩,
    congrArg (relativeCocycleClass (constant X A) S n) (Subtype.ext hφ)⟩

private theorem ker_toCohomology (S : Set X) (n : ℕ) :
    (AlgebraicTopology.relativeCoboundaries R X A S n).submoduleOf
      (AlgebraicTopology.relativeCocycles R X A S n) = LinearMap.ker (toCohomology X A S n) := by
  ext φ
  cases n with
  | zero =>
    refine Iff.trans ?_ (relativeCocycleClass_zero_eq_zero_iff (constant X A) S _).symm
    exact (LinearEquiv.map_eq_zero_iff (ofConstant X A 0)).symm
  | succ n =>
    refine Iff.trans ?_ (relativeCocycleClass_succ_eq_zero_iff (constant X A) S _).symm
    refine ((ofConstant X A n).surjective.exists.trans (exists_congr fun ψ => ?_)).symm
    refine and_congr ofConstant_mem_relativeCochains ?_
    rw [coboundary_ofConstant]
    exact (ofConstant X A (n + 1)).injective.eq_iff

/-- The relative cohomology with coefficients in a constant system is the relative singular
cohomology with coefficients in the fibre. -/
def constantCohomology (S : Set X) (n : ℕ) :
    AlgebraicTopology.relativeCohomology R X A S n ≃ₗ[R] relativeCohomology (constant X A) S n :=
  (Submodule.quotEquivOfEq _ _ (ker_toCohomology X A S n)).trans
    ((toCohomology X A S n).quotKerEquivOfSurjective (surjective_toCohomology X A S n))

/-- The isomorphism carries the class of a cocycle to the class of the same cocycle. -/
theorem constantCohomology_mk {S : Set X} {n : ℕ} (φ : AlgebraicTopology.relativeCocycles R X A S n) :
    constantCohomology X A S n (Submodule.Quotient.mk φ) = relativeCocycleClass (constant X A) S n
      ⟨ofConstant X A n φ, ofConstant_mem_relativeCocycles.2 φ.2⟩ :=
  rfl

end Published2.LocalCoefficients
