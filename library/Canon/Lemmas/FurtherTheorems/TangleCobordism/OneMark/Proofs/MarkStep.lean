/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.ClosedStep
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Proofs.Erasing
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Proofs.Rest
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleAdding

/-!
# The maps of a step that erases or adds a mark

A step of a movie of tangles that only erases or adds a mark leaves the tangle at rest.  The maps
assigned to it, tensored with the identity of the closure, have the class of the closed part of the
cobordism: with the marks before the change on both closed frames the identity has this class, and
on one closed frame erasing or adding the mark has the class of the identity.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isAssignedMap_none`: there are such maps.
* `FurtherTheorems.TangleCobordism.areMapsOf_none`: they are maps of the closed part of the cobordism.
-/

open AlgebraicTopology (eulerCharacteristic)
open CategoryTheory KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε} {A : Set ((ℝ × ℝ × ℝ) × ℝ)}
  {r t : ℝ} {R : G.diagram.Mark → H.diagram.Mark → Prop}

/-- The end points of two marked diagrams are matched. -/
theorem isMarkMatching_boundary {D D' : MarkedCode ε} :
    IsMarkMatching fun (x : D.Mark) (y : D'.Mark) =>
      ∃ p, x = D.marking.boundaryMark _ p ∧ y = D'.marking.boundaryMark _ p where
  right_unique := by
    rintro y z z' ⟨p, rfl, rfl⟩ ⟨q, h, rfl⟩
    rw [Sum.inl_injective h]
  left_unique := by
    rintro y y' z ⟨p, rfl, rfl⟩ ⟨q, rfl, h⟩
    rw [Sum.inl_injective h]
  boundary q := ⟨q, rfl, rfl⟩

section Frames

variable (hw : H.tangle.width = G.tangle.width) (hh : H.tangle.height = G.tangle.height)
include hw hh

/-- A map that erases a mark of a frame is a morphism and has a section that adds the mark. -/
theorem isMorphism_of_isErasure (hR : IsErasure A G H r t R)
    {f : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n} (hf : IsErasing R n f) :
    IsMorphism 0 0 f ∧ ∃ g, TangleMovie.IsInsideMap (fun x y => ∃ p,
      x = H.diagram.marking.boundaryMark _ p ∧ y = G.diagram.marking.boundaryMark _ p) n 0 0 g ∧
        f ∘ₗ g = LinearMap.id := by
  obtain ⟨E, γ₀, -, rfl⟩ := exists_eq_erase hw hh hR hf
  exact ⟨E.isMorphism_erase γ₀, E.exists_isInsideMap_boundary (fun _ _ e => ends_injective H e) γ₀⟩

/-- A map over the end points that adds a mark is a morphism. -/
theorem isMorphism_of_isInsideMap_boundary (hR : IsErasure A G H r t R)
    {e : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n} (he : IsErasing R n e)
    {g : H.diagram.Chain n →ₗ[ℚ] G.diagram.Chain n} (hg : TangleMovie.IsInsideMap (fun x y => ∃ p,
      x = H.diagram.marking.boundaryMark _ p ∧ y = G.diagram.marking.boundaryMark _ p) n 0 0 g) :
    IsMorphism 0 0 g := by
  obtain ⟨E, -⟩ := exists_eq_erase hw hh hR he
  have h := isMorphism_of_isInsideMap isMarkMatching_boundary hg
  rwa [zero_add, E.numCrossings_eq, CharTwo.add_self_eq_zero] at h

/-- There are maps that erase a mark. -/
theorem exists_isErasing_of_isErasure (hR : IsErasure A G H r t R) :
    ∃ f : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n, IsErasing R n f := by
  obtain ⟨j, hj, hj'⟩ := exists_arc_of_isErasure hR
  obtain ⟨E, -, hE⟩ := exists_erasedArc_of_isErasure hw hh hR hj hj'
  have h0 : ∀ s : H.diagram.Position, H.diagram.ends s ≠ [] := ends_ne_nil H.isPlaced.2.2.1
  obtain ⟨γ₀, hγ₀⟩ := exists_isBase_tangle (n := n) h0
  exact ⟨_, E.isErasing_erase hE (ends_ne_nil G.isPlaced.2.2.1) h0
    (fun _ _ e => ends_injective H e) hγ₀⟩

end Frames

section OneFrame

variable {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement K) ι}
  {M' : PlacedMarks (framePlacement K) ι'} {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram H.diagram M'.linkMarking}

/-- When a mark is erased, every mark of the first frame becomes one mark at most. -/
theorem eq_of_isErasure (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hR : IsErasure A G H r t R) {x : G.diagram.Mark} {y y' : H.diagram.Mark} (hy : R x y)
    (hy' : R x y') : y = y' := by
  obtain ⟨ρ, -, -, -, hρ⟩ := exists_erasesMark h h' hR
  exact c'.mark₁_injective (((hρ _ _).1 (.inr ⟨x, y, hy, rfl, rfl⟩)).symm.trans
    ((hρ _ _).1 (.inr ⟨x, y', hy', rfl, rfl⟩)))

/-- No mark is added when one is erased. -/
theorem not_isErasing_flip (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hR : IsErasure A G H r t R) (f : H.diagram.Chain n →ₗ[ℚ] G.diagram.Chain n) :
    ¬ IsErasing (flip R) n f := fun ⟨_, _, hj, ⟨_, h1, h2⟩, _⟩ => hj (eq_of_isErasure h h' hR h1 h2)

variable (hw : H.tangle.width = G.tangle.width) (hh : H.tangle.height = G.tangle.height)
include hw hh

/-- On one closed frame the maps that erase or add a mark have the class of the identity. -/
theorem exists_extends_hasClass_id (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    {f : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n}
    (hR : IsErasure A G H r t R ∨ IsErasure A H G r t (flip R)) (hf : IsAssignedMap R n none f) :
    IsMorphism 0 0 f ∧ ∃ g, c.Extends c' f g ∧ HasClass g (𝟙 (homologyObject n X)) := by
  rcases hR with hR | hR <;> rcases hf with hf | ⟨hf, e, he, hef⟩
  · obtain ⟨hf', g, hg, hfg⟩ := isMorphism_of_isErasure hw hh hR hf
    have hg := isMorphism_of_isInsideMap_boundary hw hh hR hf hg
    obtain ⟨F', hF⟩ := c.exists_extends c' f hf'.linear
    obtain ⟨G', hG⟩ := c'.exists_extends c g hg.linear
    exact ⟨hf', F', hF, (hasClass_id_of_isErasure hw hh h h' hR hf hg hfg hF hG).1⟩
  · exact (not_isErasing_flip h h' hR e he).elim
  · exact (not_isErasing_flip h' h hR f hf).elim
  · have hf := isMorphism_of_isInsideMap_boundary hw.symm hh.symm hR he hf
    obtain ⟨he', -⟩ := isMorphism_of_isErasure hw.symm hh.symm hR he
    obtain ⟨F', hF⟩ := c.exists_extends c' f hf.linear
    obtain ⟨G', hG⟩ := c'.exists_extends c e he'.linear
    exact ⟨hf, F', hF, (hasClass_id_of_isErasure hw.symm hh.symm h' h hR he hf hef hG hF).2⟩

end OneFrame

/-- There are maps that erase or add a mark. -/
theorem exists_isAssignedMap_none (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height)
    (hR : IsErasure A G H r t R ∨ IsErasure A H G r t (flip R)) :
    ∃ f : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n, IsAssignedMap R n none f := by
  rcases hR with hR | hR
  · exact (exists_isErasing_of_isErasure hw hh hR).imp fun _ => .inl
  · obtain ⟨e, he⟩ := exists_isErasing_of_isErasure (n := n) hw.symm hh.symm hR
    obtain ⟨-, f, hf, hef⟩ := isMorphism_of_isErasure hw.symm hh.symm hR he
    exact ⟨f, .inr ⟨hf, e, he, hef⟩⟩

variable {k l : ℕ} {T₁ : TangleB k l} {S : TangleCobordism F.tangle T₁}
  {u v : Fin G.numArcs ≃ Fin F.numArcs} {u' v' : Fin H.numArcs ≃ Fin F.numArcs}
  {he : EndsAgree F.tangle G.tangle u v} {he' : EndsAgree F.tangle H.tangle u' v'}
  {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}

/-- **The maps assigned to erasing or adding a mark** are maps of the closed part of the cobordism
that shows it, and its Euler characteristic is zero. -/
theorem areMapsOf_none (hn : 0 < n) (hs : S.Shows G H none R r t)
    (hE : IsClosedPart F.tangle S.carrier r t E) :
    AreMapsOf hn he he' E {f | IsAssignedMap R n none f} ∧
      eulerCharacteristic E.surface = 0 := by
  obtain ⟨hrt, hr, ht, hm⟩ := hs
  obtain ⟨hw₁, hh₁, -⟩ := hr.self_of_nhds
  obtain ⟨hw₂, hh₂, -⟩ := ht.self_of_nhds
  have hw := hw₂.trans hw₁.symm
  have hh := hh₂.trans hh₁.symm
  have hT : H.IsTangle G.tangle := hm.elim (fun h => h.2.1) fun ⟨_, ⟨e, h⟩, _⟩ =>
    ⟨e.symm, fun i => by rw [h, Equiv.apply_symm_apply]⟩
  obtain ⟨M, c, h⟩ := exists_isClosedMarks_of_isTangle he' hT hw hh
  have h₁ := isClosedMarks_closedDatum he
  have h₂ := isClosedMarks_closedDatum he'
  have h₃ : IsMovedBy (closedFrame he) (closedFrame he') E id := isMovedBy_id_of_isErasure
    (h₀ := hasRays F.isPlaced.1) (hab := he) (hab' := he') (hF := hasRays G.isPlaced.1)
    (hG := hasRays H.isPlaced.1) hw₁ hrt hm hE (RunsLike.refl _) (RunsLike.refl _)
  have h₄ : eulerCharacteristic E.surface = 0 := by
    obtain ⟨Φ, _, _, h₄, h₅, -⟩ := h₃
    exact E.eulerCharacteristic_of_traced Φ h₄.contDiff h₅
  obtain ⟨g₁, hg₁, h₅⟩ := exists_extends_id_of_isMovedBy hn h₁ h h₃
  refine ⟨⟨exists_isAssignedMap_none hw hh hm, fun f hf => ?_, fun f hf => ?_⟩, h₄⟩
  · rw [h₄, mul_zero, Int.cast_zero, add_assoc, numCrossings_add_eq_zero c (closedDatum he') rfl,
      add_zero]
    exact (exists_extends_hasClass_id hw hh h h₂ hm hf).1
  · obtain ⟨-, g₂, hg₂, h₆⟩ := exists_extends_hasClass_id hw hh h h₂ hm hf
    refine ⟨g₂ ∘ₗ g₁, fun γ q v => hg₂.comp hg₁ γ q v, ?_⟩
    rw [← Category.comp_id (linkClass hn E)]
    exact h₅.comp h₆

end FurtherTheorems.TangleCobordism
