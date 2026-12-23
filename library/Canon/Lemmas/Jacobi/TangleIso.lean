import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Identification of Jacobi diagrams on a skeleton

The relation `Jacobi.TangleDiagram.Iso` is an equivalence relation, and it can be checked on the
pairings of half-edges.
-/

namespace Jacobi

namespace SiteKind

variable {α β : Type*} {c : SiteKind} {l l' l'' : List α}

theorem SameLegs.refl (c : SiteKind) (l : List α) : c.SameLegs l l := by
  cases c
  · exact rfl
  · exact List.IsRotated.refl l
  · exact List.Perm.refl l
  · exact List.Perm.refl l

theorem SameLegs.of_eq (c : SiteKind) (h : l = l') : c.SameLegs l l' :=
  h ▸ SameLegs.refl c l

theorem SameLegs.symm (h : c.SameLegs l l') : c.SameLegs l' l := by
  cases c
  · exact Eq.symm h
  · exact List.IsRotated.symm h
  · exact List.Perm.symm h
  · exact List.Perm.symm h

theorem SameLegs.trans (h : c.SameLegs l l') (h' : c.SameLegs l' l'') : c.SameLegs l l'' := by
  cases c
  · exact Eq.trans h h'
  · exact List.IsRotated.trans h h'
  · exact List.Perm.trans h h'
  · exact List.Perm.trans h h'

theorem SameLegs.map (f : α → β) (h : c.SameLegs l l') : c.SameLegs (l.map f) (l'.map f) := by
  cases c
  · exact congrArg (List.map f) h
  · exact List.IsRotated.map h f
  · exact List.Perm.map f h
  · exact List.Perm.map f h

/-- Lists that place the legs in the same way have the same members. -/
theorem SameLegs.perm (h : c.SameLegs l l') : l.Perm l' := by
  cases c
  · exact List.Perm.of_eq h
  · exact List.IsRotated.perm h
  · exact h
  · exact h

theorem SameLegs.append_left (hc : c ≠ SiteKind.circle) (l₀ : List α) (h : c.SameLegs l l') :
    c.SameLegs (l₀ ++ l) (l₀ ++ l') := by
  cases c
  · exact congrArg (l₀ ++ ·) h
  · exact absurd rfl hc
  · exact List.Perm.append_left l₀ h
  · exact List.Perm.append_left l₀ h

theorem SameLegs.append_right (hc : c ≠ SiteKind.circle) (l₀ : List α) (h : c.SameLegs l l') :
    c.SameLegs (l ++ l₀) (l' ++ l₀) := by
  cases c
  · exact congrArg (· ++ l₀) h
  · exact absurd rfl hc
  · exact List.Perm.append_right l₀ h
  · exact List.Perm.append_right l₀ h

end SiteKind

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- The bijection of half-edges given by bijections of the trivalent vertices and of the legs. -/
abbrev halfEdgeEquiv {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) : HalfEdge V L ≃ HalfEdge W M :=
  Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g

/-- Two diagrams are identified as soon as bijections of their vertices and legs commute with the
pairings and carry the lists of legs to lists placing the legs in the same way. -/
theorem Iso.of_pair {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) : Iso κ D E := by
  refine ⟨f, g, ?_, hlegs⟩
  ext y
  obtain ⟨x, rfl⟩ := (halfEdgeEquiv f g).surjective y
  rw [hpair, Diagram.map_pair_apply]

/-- The pairings of identified diagrams correspond. -/
theorem Iso.pair_eq {D E : TangleDiagram S} {f : D.V ≃ E.V} {g : D.L ≃ E.L}
    (h : E.graph = D.graph.map (halfEdgeEquiv f g)) (x : HalfEdge D.V D.L) :
    E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x) := by
  rw [h, Diagram.map_pair_apply]

theorem halfEdgeEquiv_refl (V L : Type*) :
    halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) = Equiv.refl _ := by
  ext x; rcases x with ⟨v, i⟩ | l <;> rfl

theorem Iso.refl (κ : S → SiteKind) (D : TangleDiagram S) : Iso κ D D :=
  Iso.of_pair (Equiv.refl _) (Equiv.refl _)
    (fun x => by rw [halfEdgeEquiv_refl]; rfl)
    (fun s => SiteKind.SameLegs.of_eq _ (by simp))

theorem Iso.symm {D E : TangleDiagram S} (h : Iso κ D E) : Iso κ E D := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine Iso.of_pair f.symm g.symm (fun y => ?_) (fun s => ?_)
  · obtain ⟨x, rfl⟩ := (halfEdgeEquiv f g).surjective y
    rw [Iso.pair_eq hg]
    have e : ∀ z, halfEdgeEquiv f.symm g.symm (halfEdgeEquiv f g z) = z := by
      intro z; rcases z with ⟨v, i⟩ | l <;> simp [halfEdgeEquiv]
    rw [e, e]
  · have := ((hl s).map g.symm).symm
    simpa using this

theorem Iso.trans {D E F : TangleDiagram S} (h : Iso κ D E) (h' : Iso κ E F) : Iso κ D F := by
  obtain ⟨f, g, hg, hl⟩ := h
  obtain ⟨f', g', hg', hl'⟩ := h'
  refine Iso.of_pair (f.trans f') (g.trans g') (fun x => ?_) (fun s => ?_)
  · have e : ∀ z, halfEdgeEquiv (f.trans f') (g.trans g') z
        = halfEdgeEquiv f' g' (halfEdgeEquiv f g z) := by
      intro z; rcases z with ⟨v, i⟩ | l <;> rfl
    rw [e, e, Iso.pair_eq hg', Iso.pair_eq hg]
  · have := (hl' s).trans ((hl s).map g')
    simpa using this

/-- Diagrams on the same vertices and legs with equal graphs and equal lists are identified. -/
theorem Iso.of_same {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {G G' : Diagram V L} {legs legs' : S → List L} (hG : G' = G) (hlegs : ∀ s, legs' s = legs s)
    (h1 h2 h3 h4 h1' h2' h3' h4') :
    Iso κ ⟨V, L, G, legs, h1, h2, h3, h4⟩ ⟨V, L, G', legs', h1', h2', h3', h4'⟩ := by
  subst hG
  obtain rfl : legs' = legs := funext hlegs
  exact Iso.refl κ _

end TangleDiagram

end Jacobi
