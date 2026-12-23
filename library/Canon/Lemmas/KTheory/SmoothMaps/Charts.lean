/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Bundles
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Charts of total spaces

## Main definitions

* `KTheory.HasChart`: the space is locally `ℝᵈ` near a point.

## Main results

* `KTheory.EquivariantVectorBundle.hasChart`: the total space of a vector bundle has charts.
-/

noncomputable section

open Bundle Module Set Topology

namespace KTheory

/-- The space is homeomorphic to an open set in `ℝᵈ` near the point `p`. -/
def HasChart {A : Type*} [TopologicalSpace A] (d : ℕ) (p : A) : Prop :=
  ∃ φ : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin d)), p ∈ φ.source

namespace HasChart

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {d e : ℕ} {p : A} {q : B}

/-- A product has the products of charts. -/
theorem prod (hp : HasChart d p) (hq : HasChart e q) : HasChart (d + e) (p, q) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  let i : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + e)) := .ofFinrankEq (by simp)
  exact ⟨(φ.prod ψ).transHomeomorph i.toHomeomorph, hφ, hψ⟩

/-- A finite-dimensional vector space has charts. -/
theorem of_finiteDimensional {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (v : V) :
    HasChart (finrank ℝ V) v :=
  let i : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := .ofFinrankEq (by simp)
  ⟨i.toHomeomorph.toOpenPartialHomeomorph, trivial⟩

/-- An open subset has the restrictions of charts. -/
theorem subtype {U : Set A} (hU : IsOpen U) {p : U} (hp : HasChart d (p : A)) : HasChart d p :=
  let ⟨φ, hφ⟩ := hp
  ⟨φ.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩, by simpa using hφ⟩

/-- A map to a space with charts near the point is pulled back. -/
theorem comp {φ : OpenPartialHomeomorph A B} (hp : p ∈ φ.source) (h : HasChart d (φ p)) :
    HasChart d p :=
  let ⟨ψ, hψ⟩ := h
  ⟨φ.trans ψ, by simpa using ⟨hp, hψ⟩⟩

end HasChart

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- The total space of a vector bundle has charts if the base has. -/
theorem hasChart {d : ℕ} (v : E.Total) (h : HasChart d v.1) :
    HasChart (d + finrank ℝ (E.Fibre v.1)) v := by
  obtain ⟨n, c, hx⟩ := E.exists_coordinates v.1
  have hn : finrank ℝ (E.Fibre v.1) = n :=
    (LinearEquiv.ofLinearMap (c.coord v.1) (c.vec v.1) (LinearMap.ext (c.coord_vec v.1 hx))
      (LinearMap.ext (c.vec_coord v.1 hx))).finrank_eq.trans (finrank_fin_fun ℝ)
  refine HasChart.comp (φ := (c.trivialization E.continuous_proj).toOpenPartialHomeomorph) hx ?_
  have h1 := h.prod (HasChart.of_finiteDimensional (c.coord v.1 v.2))
  rw [finrank_fin_fun] at h1
  rw [hn]
  exact h1

end EquivariantVectorBundle

end KTheory
