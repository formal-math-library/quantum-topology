import Canon.Lemmas.Links2.Proofs.MarkedDiagram.NeatMoves

/-!
# The first move of marked diagrams

## Main results

* `Published2.Links.MarkedDiagram.addsCurl_of_addsKink`,
  `Published2.Links.MarkedDiagram.exists_addsKink_of_addsCurl`
-/

open Set Function Filter
open scoped Real Manifold ContDiff Topology

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc eq_of_arcSelfMeet_eq_empty)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem eq_of_sameParam_of_mem_Icc)
open Published2.Links.PlaneDiagram hiding toPeriodOne arcMeet_eq_image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] {n n' m : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D : Diagram.MarkedDiagram J F n}
  {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- A set of increasing pairs which, with the exchanged pairs, consists of one pair and the
exchanged pair has one element. -/
private theorem encard_eq_one_of_union_swap {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.1 < p.2) {x : ℝ × ℝ}
    (h : S ∪ Prod.swap '' S = {x, x.swap}) : S.encard = 1 := by
  have hx : x ∈ S ∨ x.swap ∈ S := by
    rcases h.symm ▸ mem_insert x {x.swap} with hx | ⟨y, hy, rfl⟩
    exacts [.inl hx, .inr (by rwa [Prod.swap_swap])]
  have key : ∀ y ∈ S, ∀ z ∈ S, y = z := by
    intro y hy z hz
    have hy' : y ∈ ({x, x.swap} : Set (ℝ × ℝ)) := h ▸ mem_union_left (Prod.swap '' S) hy
    have hz' : z ∈ ({x, x.swap} : Set (ℝ × ℝ)) := h ▸ mem_union_left (Prod.swap '' S) hz
    have hy₁ := hS y hy
    have hz₁ := hS z hz
    rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
    exacts [rfl, absurd hz₁ hy₁.not_gt, absurd hy₁ hz₁.not_gt, rfl]
  rcases hx with hx | hx
  exacts [encard_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => key _ hy _ hx⟩⟩,
    encard_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => key _ hy _ hx⟩⟩]

/-- **Adding a kink** officially, to a diagram with its components renumbered, is adding a curl in
the proofs. -/
theorem addsCurl_of_addsKink {i : Fin n} {a b s t : ℝ} (h : D.AddsKink (G.reindex σ) e i a b s t) :
    (toPeriodOne D).AddsCurl (toPeriodOne G) σ := by
  have hd := isDiscChange_of_isLayeredMove h.isLayeredMove
  obtain ⟨-, -, -, -, h₁, h₂⟩ := h
  obtain ⟨e', lo', hi', h', hN, hN', htar, harc⟩ := hd.exists_neat_arcs
    (hd.injective_ends (fun _ => h₁) fun κ μ hκμ => absurd (Subsingleton.elim κ μ) hκμ)
  have c₁ := (harc D (.inl rfl)).1 0
  have c₂ := (harc _ (.inr rfl)).1 0
  rw [h'.arcSelfMeet_eq hN', h₂] at c₂
  refine ⟨chartWindow e', h'.arcs, isLocalChange_of_isDiscChange htar h' hN hN',
    h'.selfCrossings_eq_empty hN (c₁.trans h₁), ?_⟩
  refine encard_eq_one_of_union_swap (S := (toPeriodOne (G.reindex σ)).selfCrossings (h'.arcs 0))
    (x := scalePair.symm (s, t)) (fun p hp => hp.2.1) ?_
  rw [← scalePair.symm_image_image (_ ∪ _), c₂, image_pair]
  rfl

/-- **Adding a curl** in the proofs is adding a kink officially, up to opposite marked corners. -/
theorem exists_addsKink_of_addsCurl (h : (toPeriodOne D).AddsCurl (toPeriodOne G) σ) :
    ∃ X, (G.reindex σ).FlipEquivalent X ∧ ∃ e i a b s t, D.AddsKink X e i a b s t := by
  obtain ⟨φ, arc, h, h₁, h₂⟩ := h
  obtain ⟨e, he, htar, rfl⟩ := exists_chartWindow_eq D.finrank_eq_two' h.1.1
  obtain ⟨X, hX, hd, hN, hN'⟩ := exists_isDiscChange_of_isLocalChange he htar h
  obtain ⟨x, hx⟩ := encard_eq_one.1 h₂
  have hex : ∀ {P : Fin 1 → Prop}, (∃ κ, P κ) ↔ P 0 := fun {P} => by simp
  refine ⟨X, hX, e, _, _, _, (scalePair x).1, (scalePair x).2, he,
    fun j u hu => hd.eq_off j u fun κ => Subsingleton.elim 0 κ ▸ hu,
    fun j u => (hd.mem_disc_iff j u).trans hex, fun j u => (hd.mem_disc_iff' j u).trans hex, ?_, ?_⟩
  · refine (arcSelfMeet_eq_image (hN.sameParam 0)).trans ?_
    rw [image_eq_empty, union_empty_iff]
    exact ⟨h₁, image_eq_empty.2 h₁⟩
  · refine (arcSelfMeet_eq_image (hN'.sameParam 0)).trans ?_
    have hx' := (selfCrossings_eq_of_flipEquivalent hX (arc 0)).trans hx
    refine (congrArg (fun S => scalePair '' (S ∪ Prod.swap '' S)) hx').trans ?_
    rw [image_singleton, singleton_union, image_pair]
    rfl

end Published2.Links.MarkedDiagram
