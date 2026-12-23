import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The cup product in the relative cohomology of a pair

The cup product of two singular cochains of a space `X` is a relative cochain of the pair
`(X, S)` as soon as one factor is: the front face and the back face of a singular simplex lying
in `S` lie in `S`.  So the relative cocycles of `(X, S)` are closed under the product, and the
product of a cocycle with a relative coboundary is a relative coboundary.  This gives the cup
product of relative cohomology classes of one pair, which is associative.

## Main definitions and statements

* `FurtherProofs.DInvariant.AlgebraicTopology.cochainCup_mem_relativeCocycles`,
  `FurtherProofs.DInvariant.AlgebraicTopology.cochainCup_mem_relativeCoboundaries_left`,
  `FurtherProofs.DInvariant.AlgebraicTopology.cochainCup_mem_relativeCoboundaries_right`: the cup
  product of cochains and the relative cochains of a pair.
* `AlgebraicTopology.relativeCupProduct m`: the cup product `H^p(X, S; A) →ₗ[R] H^q(X, S; B) →ₗ[R]
  H^(p+q)(X, S; C)` of relative cohomology classes, for a bilinear pairing `m` of the coefficient
  modules. -/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-! ### The cup product and relative cochains -/

/-- A product of two cochains whose first factor is a relative cochain of `(X, S)` is a relative
cochain of `(X, S)`: the front face of a singular simplex lying in `S` lies in `S`. -/
theorem cochainCupAux_mem_relativeCochains_left (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCochains R X A S p) (q n : ℕ)
    (ψ : singularCochain X B q) :
    cochainCupAux m p q n φ ψ ∈ relativeCochains R X C S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hφ ⊢
  funext s
  have h := congrFun hφ
    ((TopCat.toSSet.obj (TopCat.of ↥S)).map (frontFace p n).op s)
  simp only [singularCochainMap, LinearMap.funLeft_apply, Pi.zero_apply] at h ⊢
  rw [cochainCupAux_apply, ← NatTrans.naturality_apply, h, map_zero, LinearMap.zero_apply]

/-- A product of two cochains whose second factor is a relative cochain of `(X, S)` is a relative
cochain of `(X, S)`: the back face of a singular simplex lying in `S` lies in `S`. -/
theorem cochainCupAux_mem_relativeCochains_right (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {q : ℕ}
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCochains R X B S q) (p n : ℕ)
    (φ : singularCochain X A p) :
    cochainCupAux m p q n φ ψ ∈ relativeCochains R X C S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hψ ⊢
  funext s
  have h := congrFun hψ
    ((TopCat.toSSet.obj (TopCat.of ↥S)).map (backFace q n).op s)
  simp only [singularCochainMap, LinearMap.funLeft_apply, Pi.zero_apply] at h ⊢
  rw [cochainCupAux_apply, ← NatTrans.naturality_apply (F := TopCat.toSSet.obj (TopCat.of ↥S)) _
    (backFace q n).op, h, map_zero]

/-- The cup product of two relative cocycles of `(X, S)` is a relative cocycle of `(X, S)`. -/
theorem cochainCup_mem_relativeCocycles (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCocycles R X B S q) :
    cochainCup m p q φ ψ ∈ relativeCocycles R X C S (p + q) :=
  ⟨cochainCupAux_mem_relativeCochains_left m hφ.1 q (p + q) ψ,
    cochainCup_mem_singularCocycles m hφ.2 hψ.2⟩

/-- A product landing in a degree that is a successor, whose first factor is the coboundary of a
relative cochain of `(X, S)` and whose second factor is a cocycle, is a relative coboundary. -/
theorem cochainCupAux_singularCoboundary_left_mem_relativeCoboundaries
    (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ} {χ : singularCochain X A p}
    (hχ : χ ∈ relativeCochains R X A S p) {ψ : singularCochain X B q}
    (hψ : ψ ∈ singularCocyclesB R X B q) (N : ℕ) (hN : N = p + q + 1) :
    cochainCupAux m (p + 1) q N (singularCoboundary R X A p χ) ψ ∈
      relativeCoboundaries R X C S N := by
  subst hN
  rw [mem_singularCocycles] at hψ
  refine ⟨cochainCupAux m p q (p + q) χ ψ,
    cochainCupAux_mem_relativeCochains_left m hχ q (p + q) ψ, ?_⟩
  rw [singularCoboundary_cochainCupAux, hψ]
  simp

/-- The cup product of a relative coboundary of `(X, S)` and a cocycle is a relative
coboundary. -/
theorem cochainCup_mem_relativeCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCoboundaries R X A S p) (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ relativeCoboundaries R X C S (p + q) := by
  cases p with
  | zero =>
    have h0 : φ = 0 := hφ
    rw [h0]
    simp
  | succ p =>
    obtain ⟨χ, hχ, rfl⟩ := hφ
    exact cochainCupAux_singularCoboundary_left_mem_relativeCoboundaries m hχ hψ _ (by omega)

/-- The cup product of a cocycle and a relative coboundary of `(X, S)` is a relative
coboundary. -/
theorem cochainCup_mem_relativeCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ singularCocyclesB R X A p) (hψ : ψ ∈ relativeCoboundaries R X B S q) :
    cochainCup m p q φ ψ ∈ relativeCoboundaries R X C S (p + q) := by
  cases q with
  | zero =>
    have h0 : ψ = 0 := hψ
    rw [h0]
    simp
  | succ q =>
    obtain ⟨χ, hχ, rfl⟩ := hψ
    rw [mem_singularCocycles] at hφ
    refine ⟨(-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ,
      Submodule.smul_of_tower_mem _ _ (cochainCupAux_mem_relativeCochains_right m hχ p (p + q) φ),
      ?_⟩
    show singularCoboundary R X C (p + q) ((-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ) =
      cochainCupAux m p (q + 1) (p + q + 1) φ (singularCoboundary R X B q χ)
    rw [map_zsmul, singularCoboundary_cochainCupAux, hφ, smul_add, smul_smul, ← pow_add,
      ← two_mul, pow_mul]
    simp

/-! ### The relative cup product -/

/-- The relative cohomology class of the cup product of two relative cocycles of the pair
`(X, S)`, as a bilinear map on relative cocycles. -/
noncomputable def relativeCocycleCup (m : A →ₗ[R] B →ₗ[R] C) (S : Set X) (p q : ℕ) :
    relativeCocycles R X A S p →ₗ[R] relativeCocycles R X B S q →ₗ[R]
      relativeCohomology R X C S (p + q) :=
  LinearMap.mk₂ R
    (fun φ ψ => Submodule.Quotient.mk
      ⟨cochainCup (m := m) p q φ.1 ψ.1, cochainCup_mem_relativeCocycles _ φ.2 ψ.2⟩)
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))

/-- The **relative cup product** `H^p(X, S; A) × H^q(X, S; B) → H^(p+q)(X, S; C)` of the pair
formed by a topological space `X` and a subset `S`, with respect to a bilinear pairing
`m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules: the `R`-bilinear map sending the classes of
relative cocycles `φ` and `ψ` to the class of the cochain `cochainCup m p q φ ψ`, whose value on
a singular `(p + q)`-simplex is `m` of the value of `φ` on its front `p`-face and the value of
`ψ` on its back `q`-face.  This cochain vanishes on the singular simplices of `S` because `φ`
does, and it is the coboundary of a cochain vanishing on them when `φ` or `ψ` is. -/
noncomputable def relativeCupProduct (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ} :
    relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B S q →ₗ[R]
      relativeCohomology R X C S (p + q) :=
  LinearMap.liftQ₂ _ _ (relativeCocycleCup (m := m) S p q)
    (fun _ hφ => LinearMap.ext fun ψ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_relativeCoboundaries_left _ hφ ψ.2.2))
    (fun _ hψ => LinearMap.ext fun φ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_relativeCoboundaries_right _ φ.2.2 hψ))

end FurtherProofs.DInvariant.AlgebraicTopology
