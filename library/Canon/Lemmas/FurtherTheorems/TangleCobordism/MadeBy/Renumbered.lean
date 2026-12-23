/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneReindex
import Canon.Lemmas.Diagram.TriangleSigns
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Transport

/-!
# Links that agree after renumbering their components

At the end of a family of links the components may be numbered otherwise than in the last frame.
If the family rests off a region, the marked links before and after agree there, and matched marks
lie on parts of the two codes that are related by a step which follows the family.

## Main results

* `FurtherTheorems.TangleCobordism.exists_renumbered`: a move, with renumbered components.
* `FurtherTheorems.TangleCobordism.MarksAgreeOff.markedLinksAgreeOff_of_forall`
* `FurtherTheorems.TangleCobordism.locationFollows_of_tracksFamily`
-/

open scoped Manifold ContDiff
open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

/-- If the components of a link are renumbered, a move from or to its diagram is such a move with
renumbered components. -/
theorem exists_renumbered {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') {e : Fin n ≃ Fin m}
    (hL : ∀ i θ, L i θ = L' (e i) θ) (D₀ : PlaneDiagram n) : ∃ D₁ : PlaneDiagram m,
      (∀ {c r i a b s t}, D₀.AddsKink D c r i a b s t → D₁.AddsKink D' c r (e i) a b s t) ∧
      (∀ {c r i a b s t}, D.AddsKink D₀ c r i a b s t → D'.AddsKink D₁ c r (e i) a b s t) ∧
      (∀ {c r i j a b a' b' p q}, D₀.AddsBigon D c r i j a b a' b' p q →
        D₁.AddsBigon D' c r (e i) (e j) a b a' b' p q) ∧
      (∀ {c r i j a b a' b' p q}, D.AddsBigon D₀ c r i j a b a' b' p q →
        D'.AddsBigon D₁ c r (e i) (e j) a b a' b' p q) ∧
      ∀ {c r i j k a b a' b' a'' b'' x y z x' y' z'},
        D₀.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z' →
          D₁.SlidesTriangle D' c r (e i) (e j) (e k) a b a' b' a'' b'' x y z x' y' z' := by
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl : D' = D.reindex e.symm := hD'.diagram_eq (by
    convert hD.reindex e.symm using 1
    exact Knot.Link.ext fun i θ => by
      show _ = L (e.symm i) θ
      rw [hL, Equiv.apply_symm_apply])
  exact ⟨D₀.reindex e.symm, fun h => h.reindex e.symm, fun h => h.reindex e.symm,
    fun h => h.reindex e.symm, fun h => h.reindex e.symm, fun h => h.reindex e.symm⟩

/-- A Reidemeister move keeps a diagram off the open disc of the move. -/
theorem eq_of_move {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : (∃ i a b u v, D.AddsKink D' c r i a b u v ∨ D'.AddsKink D c r i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon D' c r i j a b a' b' p q ∨
        D'.AddsBigon D c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (∀ j u, D j u ∉ Metric.ball c r → D' j u = D j u) ∧
      ∀ j u, D j u ∈ Metric.ball c r → D' j u ∈ Metric.ball c r := by
  have key : ∀ {C O}, D.ChangedInDisc D' c r C O →
      (∀ j u, D j u ∉ Metric.ball c r → D' j u = D j u) ∧
        ∀ j u, D j u ∈ Metric.ball c r → D' j u ∈ Metric.ball c r := fun h =>
    ⟨fun j u hu => (h.1 j u fun hO => hu ((h.2.1.2 j u).2 hO)).1,
      fun j u hu => (h.2.2.2 j u).2 ((h.2.1.2 j u).1 hu)⟩
  have key' : ∀ {C O}, D'.ChangedInDisc D c r C O → D.ChangedInDisc D' c r C O := fun h =>
    ⟨fun j u hO => ⟨(h.1 j u hO).1.symm, (h.1 j u hO).2.symm⟩, h.2.2, h.2.1⟩
  rcases h with ⟨i, a, b, u, v, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  exacts [key h.1, key (key' h.1), key h.1, key (key' h.1), key h.changedInDisc]

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}
  {e : Fin F.n ≃ Fin G.n} {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- Links with renumbered components that have the same parametrisation off a region. -/
theorem linksAgreeOff_of_forall (hU : IsClosed U)
    (h : ∀ i θ, F.diagram i θ ∉ U → G.link (e i) θ = F.link i θ)
    (h' : ∀ i θ, F.diagram i θ ∈ U → G.diagram (e i) θ ∈ U) : LinksAgreeOff F G U where
  exists_eq i s hs := by
    refine ⟨e i, s, h i s hs, ?_⟩
    have h1 : F.link i =ᶠ[nhds s] G.link (e i) :=
      Filter.mem_of_superset ((hU.isOpen_compl.preimage (F.diagram.contDiff i).continuous).mem_nhds
        hs) fun θ hθ => (h i θ hθ).symm
    rw [h1.deriv_eq]
  exists_eq' j t ht := by
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, t, (h i t fun hi => ht (h' i t hi)).symm⟩

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {s : Knot.MovieStep X Y}

/-- A mark that is matched is at the same point of the renumbered components. -/
theorem MarksMatchedOff.mark_eq (h : MarksMatchedOff M M' τ V)
    (h1 : ∀ i θ, F.diagram i θ ∉ V → G.diagram (e i) θ = F.diagram i θ)
    {x : M.linkMarking.MarkVar} {x' : M'.linkMarking.MarkVar} (hx : x' ∈ τ x) {i : Fin F.n} {θ : ℝ}
    (hi : circlePoint i θ = M.mark (M.linkIndex x)) :
    circlePoint (e i) θ = M'.mark (M'.linkIndex x') := by
  obtain ⟨h2, h3⟩ := (h.mem_iff x x').1 hx
  refine (eq_of_planePoint_eq G (fun ⟨d, hd⟩ => M'.ne_dart _ d hd.symm) ?_).symm
  rw [← h2, ← hi, planePoint_circlePoint, planePoint_circlePoint, h1]
  rwa [← planePoint_circlePoint, hi]

/-- Two links with renumbered components that agree off a region, with marks that agree there. -/
theorem MarksAgreeOff.markedLinksAgreeOff_of_forall (h : MarksAgreeOff M M' τ U V)
    (hL : LinksAgreeOff F G U) (hU : IsClosed U) (hV : IsOpen V) (hVU : V ⊆ U)
    (h1 : ∀ i θ, F.diagram i θ ∉ V → G.diagram (e i) θ = F.diagram i θ)
    (h2 : ∀ i θ, F.diagram i θ ∈ V → G.diagram (e i) θ ∈ V) : MarkedLinksAgreeOff M M' τ U V := by
  refine ⟨h.toMarksMatchedOff, hL, hU, hV, hVU, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, θ, rfl⟩ := exists_circlePoint_eq x
    exact h.exists_mark i θ (planePoint_circlePoint F i θ ▸ hx)
  · obtain ⟨j, θ, rfl⟩ := exists_circlePoint_eq x
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [planePoint_circlePoint] at hx
    have h3 : F.diagram i θ ∉ V := fun h3 => hx.2 (h2 i θ h3)
    rw [h1 i θ h3] at hx
    obtain ⟨k, hk⟩ := h.exists_mark i θ hx
    obtain ⟨y, rfl⟩ := M.linkIndex.surjective k
    obtain ⟨y', hy⟩ := h.exists_mem y (by rwa [hk, planePoint_circlePoint])
    exact ⟨_, (h.mark_eq h1 hy hk.symm).symm⟩

/-- Marks that are matched lie on parts of the two codes that a step which follows a family of links
relates. -/
theorem locationFollows_of_tracksFamily
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    (hT : Knot.TracksFamily F G Φ e s) {x : M.linkMarking.MarkVar} {x' : M'.linkMarking.MarkVar}
    (hx : (M'.mark (M'.linkIndex x')).1 = e (M.mark (M.linkIndex x)).1) :
    DiscMatching.LocationFollows s (M.linkMarking.markLocation x)
      (M'.linkMarking.markLocation x') := by
  have key : ∀ {n : ℕ} {S : Set (CirclePoint n)} {x y}, Runs S x y → y.1 = x.1 := by
    rintro n S x _ ⟨δ, -, rfl, -⟩
    rfl
  obtain ⟨-, h1, h2, h3⟩ := hT
  rcases h : M.linkMarking.markLocation x with d | j <;>
    rcases h' : M'.linkMarking.markLocation x' with d' | j'
  · trivial
  · rw [M.markLocation_eq_inl_iff] at h
    rw [M'.markLocation_eq_inr_iff] at h'
    exact Or.inl ((h3 d j').2 (by rw [← h', hx, key h.2]; rfl))
  · rw [M.markLocation_eq_inr_iff] at h
    rw [M'.markLocation_eq_inl_iff] at h'
    exact Or.inl ((h2 j d').2 (by rw [← h, ← hx, key h'.2]; rfl))
  · rw [M.markLocation_eq_inr_iff] at h
    rw [M'.markLocation_eq_inr_iff] at h'
    exact Or.inl ((h1 j j').2 (by rw [← h', hx, h]))

end FurtherTheorems.TangleCobordism
