/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.FibreCochain
import Canon.Lemmas.KTheory.Transgression.FibreInjective
import Canon.Lemmas.KTheory.Transgression.PathFibre
import Canon.Lemmas.KTheory.Transgression.UniversalTorsor

/-!
# The transgression is onto for a two-connected group

## Main results

* `Supplements.exists_transgression_eq`: every class of degree three of a two-connected group
  acting on itself by conjugation is the transgression of a class of the classifying space.
-/

open AlgebraicTopology CategoryTheory TopGSpace

noncomputable section

namespace Supplements

attribute [local instance] pointAction continuousSMul_point

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {EG : TopGSpace G}

/-- **The transgression is onto** in degree three for a group whose first homotopy groups vanish. -/
theorem exists_transgression_eq [PathConnectedSpace G] (hEG : IsUniversalFree G EG)
    (hG : ∀ k < 3, FillsBoundary G k)
    (c : singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ 3) :
    ∃ lam, transgression EG hEG 3 lam = c := by
  obtain ⟨ω, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨R⟩ := nonempty_pathToTranslate EG hEG
  have : ContractibleSpace EG.obj.V := hEG.2
  obtain ⟨e⟩ : Nonempty EG.obj.V := inferInstance
  have hp := isSimplexTorsor_orbitProjection hEG
  obtain ⟨S⟩ := hp.nonempty_simplexSection 3 hG
  let w := singularCocycleMap ℤ ℤ 3 (conjugationFibre EG e) ω
  obtain ⟨β, Λ, hβ, hw⟩ := hp.exists_fibreCochain S w
  have h₁ := prismCochain_orbitPath_fibre R Λ.1 β hβ e
  let ψ : singularCocyclesB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ 3 :=
    ⟨prismCochain R.orbitPath 3 Λ.1,
      prismCochain_mem_singularCocycles R.homotopySlice_orbitPath 3 Λ.2⟩
  refine ⟨Submodule.Quotient.mk Λ, (transgression_eq_prismCohomology hEG 3 R _).trans ?_⟩
  change Submodule.Quotient.mk ψ = Submodule.Quotient.mk ω
  refine singularCohomologyB.mk_eq_mk_iff.2 ?_
  -- the value on constant simplices vanishes
  have h₂ : singularCochainMap ℤ ℤ 3 (ContinuousMap.const G e) β = 0 := by
    have h₃ : ∀ τ, singularCochainMap ℤ ℤ 3 (ContinuousMap.const G e) β τ =
        β (SingularSimplex.ofMap (.const _ e)) := fun τ => congrArg β
      (SingularSimplex.ext_toMap fun z => by
        rw [SingularSimplex.toMap_ofMap]
        rfl)
    have h₄ : singularCoboundary ℤ G ℤ 3
        (singularCochainMap ℤ ℤ 3 (ContinuousMap.const G e) β) = 0 := by
      have e₁ : (orbitProj EG).comp (ContinuousMap.const G e) = (orbitProj EG).comp (orbitOf G e) :=
        ContinuousMap.ext fun g => (orbitProj_eq_iff EG).2 ⟨g, rfl⟩
      have e₂ : ∀ f : C(G, EG.obj.V), singularCoboundary ℤ G ℤ 3 (singularCochainMap ℤ ℤ 3 f β) =
          singularCochainMap ℤ ℤ 4 ((orbitProj EG).comp f) Λ.1 := fun f => by
        rw [← singularCochainMap_singularCoboundary]
        exact congrArg (singularCochainMap ℤ ℤ 4 f) hβ
      have e₃ : singularCochainMap ℤ ℤ 3 (orbitOf G e) β ∈ singularCocyclesB ℤ G ℤ 3 := by
        have := add_mem (mem_singularCocycles_of_mem_singularCoboundaries ℤ G ℤ 3 (hw e)) w.2
        rwa [sub_add_cancel] at this
      rw [e₂, e₁, ← e₂]
      exact mem_singularCocycles_iff.1 e₃
    funext τ
    have h₅ := congrFun h₄ (SingularSimplex.ofMap (.const _ 1))
    rw [singularCoboundary_apply_eq_sum] at h₅
    simp only [h₃] at h₅ ⊢
    simpa [Fin.sum_univ_succ] using h₅
  have h₃ := mem_singularCoboundaries_of_fibre hp (isSimplexTorsor_borelBase hEG (conjugation G))
    (q := R.start) (R.start_mk) (n := 2) S (ψ - ω) e
  refine h₃ ?_
  have h₄ := add_mem h₁ (hw e)
  rw [h₂, sub_zero] at h₄
  refine (congrArg (· ∈ singularCoboundariesB ℤ G ℤ 3) ?_).mp h₄
  refine (sub_add_sub_cancel _ (singularCochainMap ℤ ℤ 3 (orbitOf G e) β) w.1).trans ?_
  exact (map_sub (singularCochainMap ℤ ℤ 3 (conjugationFibre EG e)) ψ.1 ω.1).symm

end Supplements
