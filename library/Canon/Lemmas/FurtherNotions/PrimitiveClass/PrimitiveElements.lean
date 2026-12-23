/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.PrimitiveClass.ClassFunctionals
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Cocommutative
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Coproducts
import Canon.Lemmas.FurtherNotions.PrimitiveClass.FiniteType
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ReachesSum

/-!
# The Hopf algebra `H*(Gr)` of a semisimple group and its primitive elements

For a connected semisimple group the cohomology of the affine Grassmannian, with the cup product, is
a graded Hopf algebra, commutative and cocommutative: its coproducts are those that the monoidal
structure of cohomology reads off on convolutions, and the primitive classes are its primitive
elements.

## Main results

* `FurtherNotions.PrimitiveClass.exists_hopfAlgebra_of_monoidal`: for any monoidal structure by
  convolution
* `FurtherNotions.PrimitiveClass.exists_hopfAlgebra_isPrimitiveClass_iff`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SatakeTheory WithConv
  LanglandsSatake
open scoped DirectSum TensorProduct

namespace FurtherNotions.PrimitiveClass

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  (hss : ∀ l : X →+ ℤ, (∀ α ∈ P.positiveRoots, l α = 0) → l = 0) {O : Type u} [CommRing O]
  [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O)
  {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} (hj : ρ.IsAdjointRepresentation j)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))

section Monoidal

variable [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]
  (hconv : ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B))
  (hwtmon : ∀ wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ),
    (∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l) → wt.IsMonoidal)
  (hder : ∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
    (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ)))
  (hswap : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
    Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
        (ρ.cohomology P.toBorelTorus γ).map s =
      (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A)
  (hcomm : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
    ∀ A B : ρ.SatakeCategory P.toBorelTorus,
      (Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫ η.app (A ⊗ B) ≫
          Functor.OplaxMonoidal.δ (ρ.cohomology P.toBorelTorus γ) A B) ≫
        ((ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)).app A ▷
          (ρ.cohomology P.toBorelTorus γ).obj B) =
      ((ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)).app A ▷
          (ρ.cohomology P.toBorelTorus γ).obj B) ≫
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫ η.app (A ⊗ B) ≫
          Functor.OplaxMonoidal.δ (ρ.cohomology P.toBorelTorus γ) A B)

include hG hss hGd hdual hj hγ hconv hwtmon hder hswap hcomm in
/-- **The Hopf algebra `H*(Gr)`** for a monoidal structure on cohomology by convolution: its
coproducts are those of `SatakeTheory.IsCoproduct`, and the primitive classes are its primitive
elements. It is commutative, and its coproduct respects the degrees. -/
theorem exists_hopfAlgebra_of_monoidal :
    ∃ (φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k))
      (h : IsFiniteDual (A := TotalCohomology ρ γ) φ),
      let _ : Coalgebra k (TotalCohomology ρ γ) := h.hopfAlgebra.toCoalgebra
      let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a
      (∀ (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ),
        IsCoproduct ρ γ P.toBorelTorus y t ↔ Coalgebra.comul (R := k) y = t) ∧
      (∀ (a : ℕ) (x : LevelClasses ρ a), IsPrimitiveClass ρ γ P.toBorelTorus x ↔
        ∃ y : SatakeTheory.grassmannianCohomology ρ γ a, y.1 = x ∧
          Coalgebra.comul (R := k) (lof a y) = lof a y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] lof a y) ∧
      (∀ x y : TotalCohomology ρ γ, x * y = y * x) ∧
      ∀ (a : ℕ) (y : SatakeTheory.grassmannianCohomology ρ γ a), Coalgebra.comul (R := k) (lof a y) ∈
        ⨆ (p : ℕ) (q : ℕ) (_ : p + q = a), LinearMap.range (TensorProduct.map (lof p) (lof q)) := by
  obtain ⟨sym, hbr, ⟨S, _, β, hS, hIC⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
    γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
    (hwtmon _ fun _ _ => rfl) hder hswap
  let _ : (ρ.cohomology P.toBorelTorus γ).Braided := { braided := hbr }
  obtain ⟨act, hact⟩ := exists_forall_isActionOf (P := P.toBorelTorus) hG hγ
  obtain ⟨φ, hφ⟩ := exists_functionals hγ hact β
  have := finite_grassmannianCohomology (ρ := ρ) hG P.toBorelTorus hγ hss
  have := hS.isMonoidal
  have := hS.isEquivalence
  have h := isFiniteDual_functionals (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd hdual hγ
    (fun _ _ => rfl) hS (fun a x η hη A B => hcomm a x η hη A B) hIC
    (reachesSchubert_add_of_isDual hG hGd hdual hj hγ) hact hφ
  have := hGd.1
  obtain ⟨ι, _, R, b, hR, hdeg⟩ := exists_dualBasedRootDatum_evalDegree_eq hG hdual
  have hcent (a : ℕ) (x) := isCentralising_functional (wt := weightGrading ρ P.toBorelTorus γ hG hγ)
    hG hγ (fun _ _ => rfl) hS (fun a x η hη A B => hcomm a x η hη A B) hdeg (hact a x)
    fun V => hφ _ V
  exact ⟨φ, h, isCoproduct_iff_eq_comul hγ hconv hact hφ h,
    fun a x => isPrimitiveClass_iff_comul hγ hconv hact hφ h x,
    mul_comm_of_isCentralising hGd hR h.injective hcent, fun a y => h.comul_lof_mem hcent y⟩

end Monoidal

include hG hss hGd hdual hj hγ in
/-- **Primitive classes are the primitive elements of the Hopf algebra `H*(Gr)`.** Let `G` be a
connected semisimple group: only the zero cocharacter is orthogonal to the positive roots. The
Satake category has a monoidal structure by convolution, with one on cohomology, for which `H*(Gr)`
with the cup product is a Hopf algebra of functionals on the dual group. Its coproducts are the ones
of `SatakeTheory.IsCoproduct`, and a class `x` is primitive exactly when `Δ x = x ⊗ 1 + 1 ⊗ x`. The
Hopf algebra is commutative, cocommutative and graded. -/
theorem exists_hopfAlgebra_isPrimitiveClass_iff :
    ∃ (_ : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : (ρ.cohomology P.toBorelTorus γ).Monoidal)
      (φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k))
      (h : IsFiniteDual (A := TotalCohomology ρ γ) φ),
      let _ : Coalgebra k (TotalCohomology ρ γ) := h.hopfAlgebra.toCoalgebra
      let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a
      ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) ∧
      (∀ (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ),
        IsCoproduct ρ γ P.toBorelTorus y t ↔ Coalgebra.comul (R := k) y = t) ∧
      (∀ (a : ℕ) (x : LevelClasses ρ a), IsPrimitiveClass ρ γ P.toBorelTorus x ↔
        ∃ y : SatakeTheory.grassmannianCohomology ρ γ a, y.1 = x ∧
          Coalgebra.comul (R := k) (lof a y) = lof a y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] lof a y) ∧
      (∀ x y : TotalCohomology ρ γ, x * y = y * x) ∧
      Coalgebra.IsCocomm k (TotalCohomology ρ γ) ∧
      ∀ (a : ℕ) (y : SatakeTheory.grassmannianCohomology ρ γ a), Coalgebra.comul (R := k) (lof a y) ∈
        ⨆ (p : ℕ) (q : ℕ) (_ : p + q = a), LinearMap.range (TensorProduct.map (lof p) (lof q)) := by
  obtain ⟨M, -, hconv, μ, -, hwtmon, hder, hswap, hpair⟩ :=
    exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨φ, h, hco, hprim, hmul, hgr⟩ := exists_hopfAlgebra_of_monoidal hG hss hGd hdual hj hγ
    hconv hwtmon hder hswap fun a x η hη A B => (hpair j a x η hη A B).1
  exact ⟨M, μ, φ, h, hconv, hco, hprim, hmul, h.isCocomm, hgr⟩

end FurtherNotions.PrimitiveClass

end
