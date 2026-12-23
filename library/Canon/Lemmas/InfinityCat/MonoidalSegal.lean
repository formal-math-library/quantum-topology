/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Point
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.InfinityCat.CoCartesianLiftImage
import Canon.Lemmas.InfinityCat.MarkedDescent.SplitSteps

/-!
# Monoidal infinity-categories over an infinity-operad by their fibres

Let `pO : O ⟶ N(Fin_*)` be an infinity-operad and `p : C ⟶ O` a coCartesian fibration.  The inert
edges over the projections `⟨n⟩ ⟶ ⟨1⟩` out of an object `x` of `O` give functors from the fibre of
`p` over `x` to the fibres over their ends.  These exhibit the fibre as a product for all `x`
exactly if `p` is an `O`-monoidal infinity-category.

See more: Lurie, *Higher algebra*, Proposition 2.1.2.12.

## Main results

* `InfinityCat.isOMonoidal_iff_splitsFibreOver`: **monoidal infinity-categories by their fibres**.
* `InfinityCat.isOMonoidal_of_isPullback`: base change along a map of infinity-operads.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open FurtherTheory.InertLifts (isCocartesianEdge_iff)
open InfinityCat.SegalFiller

namespace InfinityCat

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- The edges `ρ i` out of `x` are inert edges over the projections `⟨n⟩ ⟶ ⟨1⟩`. -/
def AreEntries (pO : O ⟶ finPointedNerve.{u}) {n : ℕ} {x : O _⦋0⦌} {X : Fin n → O _⦋0⦌}
    (ρ : ∀ i, Edge x (X i)) : Prop :=
  pO.app _ x = finStarVertex n ∧ ∀ i, pO.app _ (ρ i).edge = finStarEdge (FinPointed.proj n i) ∧
    IsCocartesianEdge pO (ρ i).edge

/-- An edge is inert over a coCartesian fibration of an infinity-operad exactly if it is coCartesian
over an inert edge. -/
theorem isInertOver_comp_iff (hO : SSet.IsInfinityOperad pO) (hp : IsCoCartesianFibration p)
    (e : C _⦋1⦌) : IsInertOver (p ≫ pO) e ↔ IsInertOver pO (p.app _ e) ∧ IsCoCartesianEdge p e := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO hO.1
  have := quasicategory_of_innerFibrations_finPointedNerve.{u} (𝟙 _) (MorphismProperty.id_mem _ _)
  have := hp.1
  have : InnerFibration pO := (innerFibration_iff pO).2 hO.1
  have : InnerFibration (p ≫ pO) := (innerFibration_iff _).2
    (MorphismProperty.comp_mem _ _ _ ((innerFibration_iff p).1 hp.1) hO.1)
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ⟨h₁.1, (isCocartesianEdge_iff _ _).2
    (h₂.comp_of_app ((isCocartesianEdge_iff _ _).1 h₁.2))⟩⟩
  have he := (isCocartesianEdge_iff _ _).1 h.2
  obtain ⟨f, hf₁, hf, hfc⟩ := hO.2.1 (p.app _ (C.δ 1 e)) _ h.1
    (by rw [← δ_naturality_apply, NatTrans.comp_app_apply])
  obtain ⟨e₀, h₁, rfl, h₂⟩ := hp.2 (C.δ 1 e) f hf₁
  have hi := (isCocartesianEdge_iff _ _).1 hfc
  have key := isCoCartesianEdge_app_of_lift (q := pO) p he (h₂.comp_of_app hi) hi h₁.symm hf
  exact ⟨⟨h.1, (isCocartesianEdge_iff _ _).2 key⟩, he.of_comp hp.1 key⟩

/-- **A coCartesian fibration over an infinity-operad is monoidal** if inert edges over the
projections exhibit its fibres as products. -/
theorem isOMonoidal_of_splitsFibreOver (hO : SSet.IsInfinityOperad pO)
    (hp : IsCoCartesianFibration p) (h : ∀ {n : ℕ} {x : O _⦋0⦌} {X : Fin n → O _⦋0⦌}
      (ρ : ∀ i, Edge x (X i)), AreEntries pO ρ → SplitsFibreOver p ρ) : IsOMonoidal pO p := by
  have := quasicategory_of_innerFibrations_finPointedNerve pO hO.1
  have := hp.1
  refine ⟨hO, (ComplementaryLemmas.isCocartesianFibration_iff p).2 hp,
    ⟨MorphismProperty.comp_mem _ _ _ ((innerFibration_iff p).1 hp.1) hO.1,
      fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩,
    fun e he => ((isInertOver_comp_iff hO hp e).1 he).1⟩
  · obtain ⟨f, hf₁, rfl, hf₂⟩ := hO.2.1 (p.app _ x) g hg hx
    obtain ⟨e, he₁, rfl, he₂⟩ := hp.2 x f hf₁
    exact ⟨e, he₁, rfl, ((isInertOver_comp_iff hO hp e).2 ⟨⟨hg, hf₂⟩, he₂⟩).2⟩
  · have he₂ (i : Fin n) := (isInertOver_comp_iff hO hp (e i)).1
      ⟨(he i).2.1 ▸ FinPointed.inert_proj n i, (he i).2.2⟩
    let ρ (i : Fin n) : Edge (p.app _ x) (p.app _ (C.δ 0 (e i))) :=
      (Edge.mk (e i) (he i).1 rfl).map p
    obtain ⟨G, hG, hE⟩ := h ρ ⟨hx, fun i => ⟨(he i).2.1, (he₂ i).1.2⟩⟩
    intro k ω₀ σ τ₀ τ hlast hedge hσ h₀ hτ hδ
    obtain ⟨v, hv₁, hv₂, hT⟩ := hO.2.2.1 n (p.app _ x) (fun i => p.app _ (e i)) hx
      (fun i => ⟨(ρ i).src_eq, (he i).2.1, (he₂ i).1.2⟩)
      k (ω₀ ≫ p) (fun i => σ i ≫ p) τ₀ τ (fun v hv => congrArg (p.app _) (hlast v hv))
      (fun i => congrArg (p.app _) (hedge i))
      (fun i m s t hst => congrArg (p.app m) (hσ i m s t hst))
      (h₀.trans (Category.assoc _ _ _).symm) (fun i => (hτ i).trans (Category.assoc _ _ _).symm) hδ
    choose T hT₁ hT₂ hT₃ using hT
    obtain ⟨ω, Θ, h₁, h₂, h₃⟩ := exists_filler_of_isEquivalence_pi_lift hp
      (fun i : ULift.{u} (Fin n) => ρ i.down) (fun i => G i.down) (fun i => hG i.down)
      (KanExtension.isEquivalence_pi_lift_equiv Equiv.ulift hE) ω₀ v (fun i => σ i.down)
      (fun i => T i.down) hv₁.symm (fun i => (hT₁ i.down).symm) (fun i => hT₃ i.down)
      (fun i => by ext d s; exact hσ i.down d s _ rfl)
      (fun i => (hedge i.down).symm ▸ (he₂ i.down).2)
      (fun i => (congrArg (fun φ => φ.app (op ⦋1⦌) (lastEdge k)) (hT₁ i.down)).trans
        (congrArg (p.app _) (hedge i.down)))
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex k (Fin.last (k + 1)))) hv₁).trans
        (congrArg (p.app _) (hlast (boundaryVertex k _) rfl)))
    exact ⟨ω, h₁, by rw [← Category.assoc, h₂, hv₂], fun i => ⟨Θ ⟨i⟩, (h₃ ⟨i⟩).1,
      by rw [← Category.assoc, (h₃ ⟨i⟩).2.2, hT₂], (h₃ ⟨i⟩).2.1⟩⟩
  · obtain ⟨z, f, hz, hf⟩ := hO.2.2.2 n (fun i => p.app _ (c i)) hc
    let ρ (i : Fin n) : Edge z (p.app _ (c i)) := Edge.mk (f i) (hf i).1 (hf i).2.1
    obtain ⟨G, hG, hE⟩ := h ρ ⟨hz, fun i => (hf i).2.2⟩
    obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_isEquivalence_pi_lift hp
      (fun i : ULift.{u} (Fin n) => ρ i.down) (fun i => G i.down)
      (fun i => hG i.down) (KanExtension.isEquivalence_pi_lift_equiv Equiv.ulift hE)
      (fun i => c i.down) fun i => rfl
    choose e he₁ he₂ using he
    have hi (i : Fin n) : pO.app _ (p.app _ (e ⟨i⟩).edge) = finStarEdge (FinPointed.proj n i) := by
      rw [he₂]
      exact (hf i).2.2.1
    refine ⟨x, fun i => (e ⟨i⟩).edge, by rw [NatTrans.comp_app_apply, hx, hz], fun i =>
      ⟨(e ⟨i⟩).src_eq, (e ⟨i⟩).tgt_eq, hi i, ((isInertOver_comp_iff hO hp _).2
        ⟨⟨hi i ▸ FinPointed.inert_proj n i, ?_⟩, he₁ ⟨i⟩⟩).2⟩⟩
    rw [he₂]
    exact (hf i).2.2.2

/-- **Monoidal infinity-categories by their fibres** (Lurie, *Higher algebra*, Proposition
2.1.2.12). -/
theorem isOMonoidal_iff_splitsFibreOver (hO : SSet.IsInfinityOperad pO) :
    IsOMonoidal pO p ↔ IsCoCartesianFibration p ∧ ∀ {n : ℕ} {x : O _⦋0⦌} {X : Fin n → O _⦋0⦌}
      (ρ : ∀ i, Edge x (X i)), AreEntries pO ρ → SplitsFibreOver p ρ :=
  ⟨fun h => ⟨ComplementaryLemmas.TensorFunctor.isCoCartesianFibration h, fun {n _ _} ρ hρ =>
    ComplementaryLemmas.TensorFunctor.exists_isEquivalence_pi_lift h hρ.1 fun i =>
      ⟨⟨(hρ.2 i).1 ▸ FinPointed.inert_proj n i, (hρ.2 i).2⟩, (ρ i).src_eq, (ρ i).tgt_eq,
        (hρ.2 i).1⟩⟩, fun h => isOMonoidal_of_splitsFibreOver hO h.1 h.2⟩

/-- **The base change of a monoidal infinity-category** along a map of infinity-operads is
monoidal. -/
theorem isOMonoidal_of_isPullback {O' C' : SSet.{u}} {pO' : O' ⟶ finPointedNerve.{u}} {f : O' ⟶ O}
    {t : C' ⟶ C} {p' : C' ⟶ O'} (h : IsOMonoidal pO p) (hO' : SSet.IsInfinityOperad pO')
    (hf : f ≫ pO = pO') (hi : ∀ e, IsInertOver pO' e → IsInertOver pO (f.app _ e))
    (sq : IsPullback t p' p f) : IsOMonoidal pO' p' := by
  obtain ⟨hp, hs⟩ := (isOMonoidal_iff_splitsFibreOver h.operad).1 h
  refine isOMonoidal_of_splitsFibreOver hO' (hp.of_isPullback sq) fun {n _ _} ρ hρ =>
    .of_isPullback sq (hs _ ⟨?_, fun i => ⟨?_, (hi _ ⟨?_, (hρ.2 i).2⟩).2⟩⟩)
  · rw [← NatTrans.comp_app_apply, hf, hρ.1]
  · exact (NatTrans.comp_app_apply ..).symm.trans
      ((congrArg (fun g : O' ⟶ _ => g.app _ (ρ i).edge) hf).trans (hρ.2 i).1)
  · exact (hρ.2 i).1 ▸ FinPointed.inert_proj n i

end InfinityCat
