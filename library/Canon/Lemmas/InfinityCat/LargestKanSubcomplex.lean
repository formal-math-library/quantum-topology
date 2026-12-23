/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.ComplementaryLemmas.InftyCat.RetractSegal
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# The core of a quasicategory as its largest Kan complex

The simplices of a quasicategory with invertible edges form the largest Kan complex in it, and
those whose vertices have a given property the largest one among the Kan complexes with such
vertices.

## Main results

* `FurtherNotions.isGreatest_isoSubcomplex`: the core is the largest Kan complex.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FurtherNotions

variable (X : SSet.{u}) [Quasicategory X]

/-- The simplices with invertible edges and with vertices in `P`. -/
theorem isoSubcomplex_eq_inf (P : X _⦋0⦌ → Prop) :
    X.isoSubcomplex P = core X ⊓ InfinityCat.fullSubcomplex X {x | P x} := by
  ext U σ
  have h : ∀ e : X _⦋1⦌, X.IsInvertibleEdge e ↔ InfinityCat.IsInvertibleEdge (Edge.mk' e) :=
    fun e => ⟨fun ⟨I⟩ => CoreKan.isInvertibleEdge_of_invStruct I, fun h => h.nonempty_invStruct⟩
  refine ⟨fun hσ => ⟨fun e => (h _).1 (hσ e).2, fun v => ?_⟩, fun hσ f => ⟨?_, (h _).2 (hσ.1 f)⟩⟩
  · have h₁ := (hσ (SimplexCategory.σ 0 ≫ v)).1
    rwa [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
      SimplexCategory.δ_comp_σ_succ' (by rfl), Category.id_comp] at h₁
  · have h₁ := hσ.2 (SimplexCategory.δ 1 ≫ f)
    rwa [op_comp, Functor.map_comp_apply] at h₁

/-- **The core of a quasicategory is the largest Kan complex in it**, with a property `P` of the
vertices: take `P` always true for the whole core. -/
theorem isGreatest_isoSubcomplex (P : X _⦋0⦌ → Prop) :
    IsGreatest (.ofPred fun A : X.Subcomplex =>
      KanComplex (A : SSet.{u}) ∧ ∀ x ∈ A.obj (op ⦋0⦌), P x) (X.isoSubcomplex P) := by
  rw [isoSubcomplex_eq_inf]
  refine ⟨⟨?_, fun x hx => ?_⟩, fun A ⟨hA, hP⟩ U σ hσ => ⟨fun e => ?_, fun v => ?_⟩⟩
  · have := kanComplex_core_of_innerHorns X
    let B := InfinityCat.fullSubcomplex (core X : SSet.{u}) {x | P x.1}
    refine ComplementaryLemmas.InftyCat.kanComplex_of_retract (B := B)
      ⟨Subcomplex.lift (Subcomplex.homOfLE inf_le_left) ?_,
        Subcomplex.lift (B.ι ≫ (core X).ι) ?_, ?_⟩ (kanComplex_fullSubcomplex _)
    · rintro U _ ⟨σ, rfl⟩ v
      exact σ.2.2 v
    · rintro U _ ⟨σ, rfl⟩
      exact ⟨σ.1.2, fun v => σ.2 v⟩
    · rfl
  · have h := hx.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  · have h := (isInvertibleEdge_of_kanComplex (Edge.mk' ((A : SSet.{u}).map e.op ⟨σ, hσ⟩))).map A.ι
    exact isInvertibleEdge_of_edge_eq rfl h
  · exact hP _ (A.map v.op hσ)

end FurtherNotions
