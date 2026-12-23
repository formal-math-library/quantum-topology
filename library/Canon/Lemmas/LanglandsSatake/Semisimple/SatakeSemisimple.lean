/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.Fibre.CohomologyLinear
import Canon.Lemmas.LanglandsSatake.Fibre.CommutesWithCup
import Canon.Lemmas.LanglandsSatake.Fibre.CupWeights
import Canon.Lemmas.LanglandsSatake.Pinning.LowestWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.Assembly
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact
import Canon.Lemmas.LanglandsSatake.Semisimple.SystemWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact

/-!
# The Satake category is semisimple through cohomology

For fundamental classes cohomology is exact, faithful and finite, and its weights on the objects
`IC` are known without semisimplicity. So a monoidal structure for which the weights add, the cups
with the determinant classes are derivations and the exchange lifts makes the category semisimple:
the cups detect the lowest weights. The realisation is arbitrary: no place with the adjoint
representation is used.

## Main results

* `LanglandsSatake.exists_gradedFibreData_cohomology`: the data of the criterion.
* `LanglandsSatake.isSemisimpleCategory_of_monoidal_cohomology`: the theorem.
* `LanglandsSatake.isSemisimpleCategory_of_forall_monoidal`: from monoidal structures on the
  cohomology of all families of fundamental classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

section Monoidal

variable (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
  (hwt : (weightGrading ρ P γ hG hγ).IsMonoidal)
  (hder : ∀ j, (ρ.cohomology P γ).IsMonoidalDerivation
    (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)))
  (hswap : ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
    Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
      (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A)

include hwt hder hswap

open Classical in
/-- **The data of the criterion given by cohomology**, for any realisation. -/
theorem exists_gradedFibreData_cohomology [IsNormalMonoCategory (ρ.SatakeCategory P)]
    [IsNormalEpiCategory (ρ.SatakeCategory P)] [HasFiniteProducts (ρ.SatakeCategory P)]
    [HasKernels (ρ.SatakeCategory P)] [HasCokernels (ρ.SatakeCategory P)] :
    letI : Abelian (ρ.SatakeCategory P) := {}
    ∃ (I : Type u) (_ : Fintype I) (S : WeightSystem I (X →+ ℤ))
      (D : GradedFibreData S (ρ.cohomology P γ)),
      S.cone = AddSubmonoid.closure P.positiveCoroots ∧ (∀ l, l ∈ S.dominant ↔ P.IsDominant l) ∧
        (∀ l, P.IsDominant l → ρ.IsIntersectionCohomologySystem P l (D.simpleObject l)) ∧
          ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) := by
  have := faithful_cohomology hG P ρ γ hγ
  have := finite_cohomology hG P ρ γ hγ
  have := (exact_cohomology hG P ρ γ hγ).1
  exact exists_gradedFibreData hG P ρ (ρ.cohomology P γ) (weightGrading ρ P γ hG hγ) hwt
    _ hder
    (determinantCup_mem_biSup_twoRho ρ P _ fun A e => biSup_closureWeightPart_eq ρ P γ hG hγ A e)
    (fun m l A hm hA hl => mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ hm hA hl)
    (fun m A hm hA => closureWeightPart_self_ne_bot hG P ρ γ hγ hm hA)
    (fun c A hc hA => finrank_closureWeightPart_le_one hG P ρ γ hγ hc hA)
    (fun l A hl hne' hA => exists_two_closureWeightPart_ne_bot hG P ρ γ hγ hl hne' hA)
    (exists_place_cohomologyCupMap_ne_zero hG P ρ hγ) hswap

/-- **The Satake category is semisimple through cohomology**, for any realisation. -/
theorem isSemisimpleCategory_of_monoidal_cohomology :
    IsSemisimpleCategory (ρ.SatakeCategory P) := by
  classical
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := additive_cohomology ρ P γ
  have := linear_cohomology ρ P γ
  have := faithful_cohomology hG P ρ γ hγ
  have := finite_cohomology hG P ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hG P ρ γ hγ
  obtain ⟨_, _, _, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) := {}
  obtain ⟨_, _, _, D, -⟩ := exists_gradedFibreData_cohomology hG P ρ γ hγ hwt hder hswap
  exact D.isSemisimpleCategory

end Monoidal

/-- **The Satake category is semisimple** when cohomology of each family of fundamental classes has
a monoidal structure that adds weights, with the cups as derivations and lifts of the exchange. -/
theorem isSemisimpleCategory_of_forall_monoidal (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    (hmon : ∀ [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
      [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] (d : ℕ → ℕ)
      (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (structureModule (ρ.latticeAmbient n k))) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
      ∃ (_ : MonoidalCategory (ρ.SatakeCategory P)) (_ : (ρ.cohomology P γ).Monoidal),
        (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
          (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
        (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
          (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
        ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
          Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
            (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) :
    IsSemisimpleCategory (ρ.SatakeCategory P) := by
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨_, _, hwt, hder, hswap⟩ := hmon d γ hγ
  exact isSemisimpleCategory_of_monoidal_cohomology hG P ρ γ hγ
    (hwt (weightGrading ρ P γ hG hγ) fun _ _ => rfl) hder hswap

end LanglandsSatake

end
