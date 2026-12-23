/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.CutExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.BordismRefl
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisected
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.BisectionRefinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cancel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.SharedBeads

/-!
# Common refinements of coloured graphs

Two refinements of a coloured upright graph between coloured surfaces are related by refinements of
graphs each of whose arcs meets a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.exists_common`: these refinements.
* `FurtherTheorems.GraphHQFT.CutBordism.eq_of_refinement`: a function of graphs with cut arcs that does
  not change when such a graph is refined is the same for all refinements of a coloured graph.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ}

/-- **Two refinements of a coloured graph** have refinements that refine the same tied graph. -/
theorem UprightBordism.Refinement.exists_common {P P₀ P₁ : UprightBordism M N}
    (F₀ : P₀.Refinement P) (F₁ : P₁.Refinement P) :
    ∃ Q C₀ C₁ : UprightBordism M N, Q.graph.IsTied ∧ Nonempty (C₀.Refinement P₀) ∧
      Nonempty (C₀.Refinement Q) ∧ Nonempty (C₁.Refinement Q) ∧ Nonempty (C₁.Refinement P₁) := by
  obtain ⟨a₀, ha₀, hd₀, h₀⟩ :=
    UprightCobordism.exists_bisection_of_lt F₀.refines F₀.place_eq F₀.isPreserving
  obtain ⟨a₁, ha₁, hd₁, h₁⟩ :=
    UprightCobordism.exists_bisection_of_lt F₁.refines F₁.place_eq F₁.isPreserving
  have hO : ∀ {P' : UprightBordism M N} (F : P'.Refinement P),
      IsOpen {w | ∀ c, F.toDiffeomorph w ∉ P'.graph.coupon c '' box} := fun {P'} F => by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun c => (isClosed_image_of_isThick (P'.graph.isThick_coupon c)
      isCompact_box.isClosed Subset.rfl).isOpen_compl.preimage F.toDiffeomorph.continuous
  have h₀₁ : ∀ r, max (a₀ r) (a₁ r) ∈ Ico (0 : ℝ) 1 := fun r =>
    ⟨(ha₀ r).1.trans (le_max_left _ _), max_lt (ha₀ r).2 (ha₁ r).2⟩
  choose m hm hm' using fun r => exists_between (h₀₁ r).2
  obtain ⟨b, hb⟩ := P.graph.exists_bisection (b := fun _ => 1)
    (fun r => ⟨(h₀₁ r).1.trans_lt (hm r), hm' r⟩) hm hm' (fun _ => (hO F₀).inter (hO F₁))
    fun r => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨fun c => (hd₀ r _ ⟨(le_max_left _ _).trans_lt (hm r), hm' r⟩ c).notMem_of_mem_left
        ⟨p, hp, rfl⟩, fun c => (hd₁ r _ ⟨(le_max_right _ _).trans_lt (hm r), hm' r⟩
          c).notMem_of_mem_left ⟨p, hp, rfl⟩⟩
  obtain ⟨b₀, hb₀⟩ := h₀ b (fun r p hp => (le_max_left _ _).trans_lt ((hb r).2 p hp).1)
    fun r c => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact ((hb r).1 ⟨p, hp, rfl⟩).1 c)
  obtain ⟨b₁, hb₁⟩ := h₁ b (fun r p hp => (le_max_right _ _).trans_lt ((hb r).2 p hp).1)
    fun r c => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact ((hb r).1 ⟨p, hp, rfl⟩).2 c)
  have key : ∀ {P' : UprightBordism M N} (F : P'.Refinement P) (b' : P'.graph.Bisection),
      (∀ r, ∃ r', b'.bead r' = F.toDiffeomorph ∘ b.bead r) →
        Nonempty ((P'.bisected b').Refinement (P.bisected b)) := fun {P'} F b' h => by
    obtain ⟨R⟩ := b.exists_refinement (b'.refinement.comp F.refines) fun r =>
      (h r).imp' .inr fun _ e p _ => congrFun e p
    exact (UprightBordism.Refinement.exists_cancel ((P'.bisectedRefinement b').comp F)
      (P.bisectedRefinement b) F.toDiffeomorph F.isPreserving (fun _ => rfl) R).nonempty
  exact ⟨P.bisected b, P₀.bisected b₀, P₁.bisected b₁, b.isTied, ⟨P₀.bisectedRefinement b₀⟩,
    key F₀ b₀ hb₀, key F₁ b₁ hb₁, ⟨P₁.bisectedRefinement b₁⟩⟩

/-- **A function of graphs with cut arcs** that is the same for all refinements of any tied graph is
the same for all refinements of any graph. -/
theorem CutBordism.eq_of_refinement {α : Type*} (v : CutBordism M N → α)
    (hv : ∀ {P : UprightBordism M N} {D D' : CutBordism M N}, P.graph.IsTied →
      D.upright.Refinement P → D'.upright.Refinement P → v D' = v D)
    {P : UprightBordism M N} {D D' : CutBordism M N} (F : D.upright.Refinement P)
    (F' : D'.upright.Refinement P) : v D' = v D := by
  have key : ∀ {D E : CutBordism M N} {C : UprightBordism M N}, C.Refinement D.upright →
      E.upright.Refinement C → v E = v D := fun {D _ _} R R' =>
    hv D.graph.isTied_toUpright (.refl D.upright) (R'.comp R)
  obtain ⟨Q, C, C', hQ, ⟨R⟩, ⟨RQ⟩, ⟨RQ'⟩, ⟨R'⟩⟩ := F.exists_common F'
  obtain ⟨E, ⟨T⟩⟩ := C.exists_cutBordism
  obtain ⟨E', ⟨T'⟩⟩ := C'.exists_cutBordism
  exact (key R' T').symm.trans ((hv hQ (T.comp RQ) (T'.comp RQ')).trans (key R T))

end FurtherTheorems.GraphHQFT

end
