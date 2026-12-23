/-
Drawings of one link joined by maps of planar isotopies.
-/
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Joined drawings of a link

Two drawings of one parametrized link are joined when chains of maps of planar isotopies along
which the link rests lead from each to the other.  Joining is an equivalence relation.  Drawings are
joined by a pair of planar isotopies of their diagrams that keep the link at rest, and by changes of
the placement through placements of the same diagram.

## Main definitions

* `FloerLinks.SameLink.Drawing`: a diagram drawn on a given link.
* `FloerLinks.SameLink.Drawing.Step`: a map of an isotopy along which the link rests.
* `FloerLinks.SameLink.Drawing.IsJoined`: the relation.

## Main results

* `FloerLinks.SameLink.Drawing.isJoined_of_family`: placements joined by a family.
-/

open Set GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {n : ℕ}

/-- An uncoloured diagram, crossings apart, drawn on the link `L`. -/
structure Drawing (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The diagram. -/
  diagram : DrawnDiagram
  /-- The placement. -/
  chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  /-- All colours are one. -/
  uncoloured : diagram.IsUncoloured
  /-- The crossings are apart. -/
  apart : CrossingsApart diagram
  /-- The diagram is drawn on the link. -/
  draws : Draws diagram L chart

namespace Drawing

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A drawing as a drawn link. -/
abbrev toDrawnLink (a : Drawing L) : DrawnLink where
  diagram := a.diagram
  uncoloured := a.uncoloured
  apart := a.apart
  numComponents := n
  link := L
  chart := a.chart
  draws := a.draws

variable (N : ℕ)

/-- Some isotopy of the plane has a map from the first diagram to the second, and placements of
the first lead from its own to that of the second after the isotopy. -/
def Step (a b : Drawing L) : Prop :=
  ∃ (ψ : PlaneIsotopy) (σ : Fin a.diagram.numCrossings ≃ Fin b.diagram.numCrossings)
    (F : GradedChainMap N a.diagram b.diagram 0) (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
    IsTracingMap ψ σ F ∧ Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Draws a.diagram L (H t)) ∧
      EqOn (H 0) a.chart (diagramSupport a.diagram) ∧
      EqOn (H 1) (fun x => b.chart (ψ.toFun 1 x)) (markedSupport a.diagram)

/-- Chains of steps lead from each drawing to the other. -/
def IsJoined (a b : Drawing L) : Prop :=
  Relation.ReflTransGen (Step N) a b ∧ Relation.ReflTransGen (Step N) b a

variable {N} {a b c : Drawing L}

/-- A drawing is joined to itself. -/
theorem IsJoined.refl (a : Drawing L) : IsJoined N a a := ⟨.refl, .refl⟩

/-- Joining is symmetric. -/
theorem IsJoined.symm (h : IsJoined N a b) : IsJoined N b a := ⟨h.2, h.1⟩

/-- Joining is transitive. -/
theorem IsJoined.trans (h : IsJoined N a b) (h' : IsJoined N b c) : IsJoined N a c :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- The marked points lie on the diagram. -/
theorem markedSupport_subset (D : DrawnDiagram) : markedSupport D ⊆ diagramSupport D := by
  rintro x (⟨e, rfl⟩ | hx)
  · exact mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
  · obtain ⟨e, -, he⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨e, he⟩

/-- Placements of one diagram that a continuous family of placements joins give joined
drawings. -/
theorem isJoined_of_family {D : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : D.IsUncoloured}
    {ha : CrossingsApart D} {hd : Draws D L h} {hd' : Draws D L h'}
    (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws D L (H t))
    (h₀ : EqOn (H 0) h (diagramSupport D)) (h₁ : EqOn (H 1) h' (diagramSupport D)) :
    IsJoined N ⟨D, h, hu, ha, hd⟩ (⟨D, h', hu, ha, hd'⟩ : Drawing L) := by
  obtain ⟨F, hF, -⟩ := exists_isotopyMap_refl (N := N) hu
  refine ⟨.single ⟨_, _, F, H, hF, hH, hdraw, h₀, fun x hx => h₁ (markedSupport_subset D hx)⟩,
    .single ⟨_, _, F, fun t => H (1 - t), hF,
      (hH.comp (((continuous_const (y := (1 : ℝ))).sub continuous_fst).prodMk continuous_snd) :),
      fun t ht => hdraw _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_, fun x hx => ?_⟩⟩
  · intro x hx
    show H (1 - 0) x = h' x
    rw [sub_zero]
    exact h₁ hx
  · show H (1 - 1) x = h x
    rw [sub_self]
    exact h₀ (markedSupport_subset D hx)

/-- A drawing is joined to the drawing of the same diagram by a placement that agrees on it. -/
theorem isJoined_of_eqOn {D : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : D.IsUncoloured}
    {ha : CrossingsApart D} {hd : Draws D L h} {hd' : Draws D L h'}
    (he : EqOn h h' (diagramSupport D)) :
    IsJoined N ⟨D, h, hu, ha, hd⟩ (⟨D, h', hu, ha, hd'⟩ : Drawing L) :=
  isJoined_of_family (fun _ => h) (h.continuous.comp continuous_snd) (fun _ _ => hd)
    (fun _ _ => rfl) he

end Drawing

end FloerLinks.SameLink
