/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianSameSource

/-!
# Left fibrations over a coCartesian fibration

The composite of a left fibration with a coCartesian fibration is a coCartesian fibration, whose
coCartesian edges are those with coCartesian image.

## Main results

* `InfinityCat.isCoCartesianFibration_comp_of_leftFibrations`
* `InfinityCat.isCoCartesianEdge_comp_iff_of_leftFibrations`
-/

universe u

open CategoryTheory SSet Simplicial MorphismProperty

namespace InfinityCat

variable {A M S : SSet.{u}} {j : A ⟶ M} {p : M ⟶ S}

/-- **A left fibration followed by a coCartesian fibration** is a coCartesian fibration. -/
theorem isCoCartesianFibration_comp_of_leftFibrations (hj : leftFibrations j)
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration (j ≫ p) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (leftFibrations.innerFibration hj).mem hp.1.mem⟩,
    fun x f hf ↦ ?_⟩
  obtain ⟨e₁, he₁, hpe₁, hco₁⟩ := hp.2 (j.app _ x) f hf
  obtain ⟨e, he, hje, hco⟩ := (isCoCartesianFibration_of_leftFibrations hj).2 x e₁ he₁
  exact ⟨e, he, (congrArg (fun y ↦ p.app _ y) hje).trans hpe₁, hco.comp_of_app (hje ▸ hco₁)⟩

/-- The coCartesian edges for the composite are those with coCartesian image. -/
theorem isCoCartesianEdge_comp_iff_of_leftFibrations [Quasicategory S] (hj : leftFibrations j)
    (hp : IsCoCartesianFibration p) {e : A _⦋1⦌} :
    IsCoCartesianEdge (j ≫ p) e ↔ IsCoCartesianEdge p (j.app _ e) := by
  have hc := CatTransfer.isCoCartesianEdge_of_leftFibrations hj
  refine ⟨fun he ↦ ?_, (hc e).comp_of_app⟩
  obtain ⟨e₁, he₁, hpe₁, hco₁⟩ := hp.2 (j.app _ (A.δ 1 e)) (p.app _ (j.app _ e)) (by
    rw [← δ_naturality_apply, ← δ_naturality_apply])
  obtain ⟨e₀, he₀, hje₀, -⟩ := (isCoCartesianFibration_of_leftFibrations hj).2 (A.δ 1 e) e₁ he₁
  subst hje₀
  exact he.app_of_same_source (isCoCartesianFibration_comp_of_leftFibrations hj hp).1 hp.1 j
    ((hc e₀).comp_of_app hco₁) he₀.symm hpe₁ hco₁

end InfinityCat
