import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.Linked

/-!
# Identified diagrams: trees and tree tensors

An identification of diagrams is a bijection of the trivalent vertices and of the legs that carries
the graph to the graph (slots kept) and, at every site, the legs to the legs; so it carries walks
to walks, Lie words to Lie words and the site of a leg to the site of its image. Hence identified
diagrams are trees together and have the same tree tensor.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- The bijection of half-edges induced by bijections of the trivalent vertices and of the legs,
the three slots of every vertex kept in place. -/
abbrev isoEquiv (f : V ≃ W) (g : L ≃ M) : HalfEdge V L ≃ HalfEdge W M :=
  Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g

/-- A renaming of the vertices and legs carries the vertex of a half-edge to the vertex of its
image. -/
theorem vertexOf_isoEquiv (f : V ≃ W) (g : L ≃ M) (x : HalfEdge V L) :
    vertexOf (isoEquiv f g x) = Sum.map f g (vertexOf x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A renaming of the vertices and legs keeps apart the half-edges at different vertices. -/
theorem vertexOf_isoEquiv_eq_iff (f : V ≃ W) (g : L ≃ M) (x y : HalfEdge V L) :
    vertexOf (isoEquiv f g x) = vertexOf (isoEquiv f g y) ↔ vertexOf x = vertexOf y := by
  rw [vertexOf_isoEquiv, vertexOf_isoEquiv]
  exact (Sum.map_injective.mpr ⟨f.injective, g.injective⟩).eq_iff

/-- A renaming of the vertices and legs carries the steps of a walk to steps. -/
theorem step_map_isoEquiv_iff (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) (x y : HalfEdge V L) :
    (D.map (isoEquiv f g)).Step (isoEquiv f g x) (isoEquiv f g y) ↔ D.Step x y := by
  unfold Step
  rw [map_pair_apply, vertexOf_isoEquiv_eq_iff, (isoEquiv f g).injective.ne_iff]

/-- A renaming of the vertices and legs carries walks to walks. -/
theorem transGen_step_map_isoEquiv (D : Diagram V L) (f : V ≃ W) (g : L ≃ M)
    {x y : HalfEdge V L} (h : Relation.TransGen D.Step x y) :
    Relation.TransGen (D.map (isoEquiv f g)).Step (isoEquiv f g x) (isoEquiv f g y) :=
  Relation.TransGen.lift (isoEquiv f g)
    (fun a b hab => (D.step_map_isoEquiv_iff f g a b).mpr hab) x y h

/-- A graph and its image under a renaming of the vertices and legs have a cycle together. -/
theorem hasCycle_map_isoEquiv_iff (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    (D.map (isoEquiv f g)).HasCycle ↔ D.HasCycle := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(isoEquiv f g).symm x, ?_⟩
    exact Relation.TransGen.lift (isoEquiv f g).symm
      (r := (D.map (isoEquiv f g)).Step) (p := D.Step) (fun a b hab => by
        show D.Step ((isoEquiv f g).symm a) ((isoEquiv f g).symm b)
        rw [← D.step_map_isoEquiv_iff f g, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab) x x hx
  · rintro ⟨x, hx⟩
    exact ⟨isoEquiv f g x, D.transGen_step_map_isoEquiv f g hx⟩

/-- A renaming of the vertices and legs carries components into components. -/
theorem linked_map_isoEquiv (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) {a b : V ⊕ L}
    (h : D.Linked a b) : (D.map (isoEquiv f g)).Linked (Sum.map f g a) (Sum.map f g b) := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← vertexOf_isoEquiv, ← vertexOf_isoEquiv]
  refine Linked.map (isoEquiv f g) (fun z => map_pair_apply _ _ _) (fun z z' hz => ?_) h x y
    rfl rfl
  exact Linked.of_eq ((vertexOf_isoEquiv_eq_iff f g z z').mpr hz)

/-- The renaming back undoes a renaming of the vertices and legs. -/
theorem map_isoEquiv_symm (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    (D.map (isoEquiv f g)).map (isoEquiv f.symm g.symm) = D := by
  rw [map_map]
  have : (isoEquiv f g).trans (isoEquiv f.symm g.symm) = Equiv.refl _ := by
    ext x; rcases x with ⟨v, i⟩ | l <;> simp
  rw [this, map_refl]

/-- The image of a connected graph under a renaming of the vertices and legs is connected. -/
theorem Connected.map_isoEquiv {D : Diagram V L} (h : D.Connected) (f : V ≃ W) (g : L ≃ M) :
    (D.map (isoEquiv f g)).Connected := by
  obtain ⟨hne, hl⟩ := h
  refine ⟨hne.map (Sum.map f g), fun a b => ?_⟩
  have ha : Sum.map f g (Sum.map f.symm g.symm a) = a := by rcases a with v | l <;> simp
  have hb : Sum.map f g (Sum.map f.symm g.symm b) = b := by rcases b with v | l <;> simp
  rw [← ha, ← hb]
  exact D.linked_map_isoEquiv f g (hl _ _)

/-- A graph and its image under a renaming of the vertices and legs are connected together. -/
theorem connected_map_isoEquiv_iff (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    (D.map (isoEquiv f g)).Connected ↔ D.Connected := by
  refine ⟨fun h => ?_, fun h => h.map_isoEquiv f g⟩
  have := h.map_isoEquiv f.symm g.symm
  rwa [map_isoEquiv_symm] at this

/-- A renaming of the vertices and legs that carries a colouring of the legs to a colouring
carries the Lie words to the Lie words. -/
theorem lieWord_map_isoEquiv (R : Type*) [CommRing R] {X : Type*} (D : Diagram V L) (f : V ≃ W)
    (g : L ≃ M) (c : L → X) (c' : M → X) (hc : ∀ l, c' (g l) = c l) (n : ℕ)
    (x : HalfEdge V L) :
    (D.map (isoEquiv f g)).lieWord R c' n (isoEquiv f g x) = D.lieWord R c n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hp : (D.map (isoEquiv f g)).pair (isoEquiv f g x) = isoEquiv f g (D.pair x) :=
      map_pair_apply _ _ _
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [hx] at hp
      have e1 : (D.map (isoEquiv f g)).lieWord R c' (n + 1) (isoEquiv f g x) =
          ⁅(D.map (isoEquiv f g)).lieWord R c' n (Sum.inl (f v, i + 2)),
            (D.map (isoEquiv f g)).lieWord R c' n (Sum.inl (f v, i + 1))⁆ := by
        rw [lieWord]
        have : (D.map (isoEquiv f g)).pair (isoEquiv f g x) = Sum.inl (f v, i) := hp
        rw [this]
      have e2 : D.lieWord R c (n + 1) x =
          ⁅D.lieWord R c n (Sum.inl (v, i + 2)), D.lieWord R c n (Sum.inl (v, i + 1))⁆ := by
        rw [lieWord, hx]
      rw [e1, e2, ← ih (Sum.inl (v, i + 1)), ← ih (Sum.inl (v, i + 2))]
      rfl
    · rw [hx] at hp
      have e1 : (D.map (isoEquiv f g)).lieWord R c' (n + 1) (isoEquiv f g x) =
          FreeLieAlgebra.of R (c' (g l)) := by
        rw [lieWord]
        have : (D.map (isoEquiv f g)).pair (isoEquiv f g x) = Sum.inr (g l) := hp
        rw [this]
      have e2 : D.lieWord R c (n + 1) x = FreeLieAlgebra.of R (c l) := by
        rw [lieWord, hx]
      rw [e1, e2, hc]

end Diagram

/-- Lists that place the legs in the same way at a site have the same members. -/
theorem SiteKind.SameLegs.mem_iff {α : Type*} {c : SiteKind} {l l' : List α}
    (h : c.SameLegs l l') (a : α) : a ∈ l ↔ a ∈ l' := by
  cases c
  · exact (show l = l' from h) ▸ Iff.rfl
  · exact List.IsRotated.mem_iff h
  · exact List.Perm.mem_iff h
  · exact List.Perm.mem_iff h

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- A leg sits at the site in whose list it occurs. -/
theorem site_eq_of_mem (D : TangleDiagram S) {l : D.L} {s : S} (h : l ∈ D.legs s) :
    D.site l = s := by
  by_contra hne
  exact D.legs_disjoint _ _ hne (Classical.choose_spec (D.legs_cover l)) h

/-- A leg occurs in the list of its site. -/
theorem mem_legs_site (D : TangleDiagram S) (l : D.L) : l ∈ D.legs (D.site l) :=
  Classical.choose_spec (D.legs_cover l)

/-- An identification of diagrams carries the site of a leg to the site of its image. -/
theorem site_of_iso {D E : TangleDiagram S} (g : D.L ≃ E.L)
    (hl : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) (l : D.L) :
    E.site (g l) = D.site l :=
  E.site_eq_of_mem (((hl (D.site l)).mem_iff (g l)).mpr
    (List.mem_map.mpr ⟨l, D.mem_legs_site l, rfl⟩))

/-- Identified diagrams are trees together. -/
theorem Iso.isTree_iff {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) :
    E.IsTree ↔ D.IsTree := by
  obtain ⟨f, g, hE, -⟩ := h
  unfold IsTree
  rw [hE]
  exact and_congr (D.graph.connected_map_isoEquiv_iff f g)
    (not_congr (D.graph.hasCycle_map_isoEquiv_iff f g))

/-- Identified diagrams have the same tree tensor. -/
theorem Iso.treeTensor_eq {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) (R : Type*)
    [CommRing R] : E.treeTensor R = D.treeTensor R := by
  obtain ⟨f, g, hE, hl⟩ := h
  unfold treeTensor
  have hcard : Fintype.card (HalfEdge E.V E.L) = Fintype.card (HalfEdge D.V D.L) :=
    Fintype.card_congr (Diagram.isoEquiv f g).symm
  rw [hcard]
  refine (Fintype.sum_equiv g _ _ fun l => ?_).symm
  rw [site_of_iso g hl l, hE]
  exact congrArg _ (D.graph.lieWord_map_isoEquiv R f g D.site E.site (site_of_iso g hl) _
    (Sum.inr l)).symm

end TangleDiagram

end Jacobi

end
