/-
Quotients and finite cores of the trees of the proofs.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Core
import Canon.Lemmas.Links2.Proofs.Graph.FreeTree
import Canon.Published2.Graph.Quotient
import Canon.Published2.Graph.Subtree

/-!
# Quotients and finite cores of the trees of the proofs

A subgroup acts without inversions on a tree of the proofs.  The classes of the ends of an edge, as
in the proofs, are the ends of its orbit in the quotient graph, and the cores of the proofs are the
subtrees on which the subgroup acts cocompactly.

## Main statements

* `Published2.Links.Graph.edgeClassEquiv`: the oriented edges of the quotient graph.
* `Published2.Links.Graph.target_edgeClassEquiv`: the ends of the edges of the quotient graph.
* `Published2.Links.Graph.coreEquiv`: the cores are the cocompact subtrees.
-/

namespace Published2.Links.Graph

open Published2.Graph TreeSpelling NormalSurfaces.Haken MulAction

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] (T : FreeTree G E V)
  (H : Subgroup G)

/-- The action of a group on edges with a direction. -/
theorem smul_dartEquiv (g : G) (s : E × Bool) :
    g • dartEquiv E s = dartEquiv E (moveDart g s) := by
  obtain ⟨e, _ | _⟩ := s <;> rfl

/-- A subgroup acts without inversions on a tree of the proofs. -/
theorem actsWithoutInversions : ActsWithoutInversions H (ofEnds T.ends) where
  target_smul h e := by cases e <;> exact T.ends_smul (h : G) _ _
  reverse_smul h e := by cases e <;> rfl
  smul_ne_reverse h e := by cases e <;> simp [ofEnds]

/-- **The oriented edges of the quotient graph** are the classes of edges of the proofs with a
direction. -/
def edgeClassEquiv : EdgeClass H E × Bool ≃ orbitRel.Quotient H (E ⊕ E) where
  toFun p := Quotient.liftOn' p.1 (fun e => Quotient.mk'' (dartEquiv E (e, p.2)))
    fun _ e ⟨h, he⟩ => Quotient.sound' ⟨h, he ▸ smul_dartEquiv (h : G) (e, p.2)⟩
  invFun q := Quotient.liftOn' q
    (fun k => (cls H ((dartEquiv E).symm k).1, ((dartEquiv E).symm k).2)) fun k l ⟨h, hk⟩ => by
      obtain ⟨s, rfl⟩ := (dartEquiv E).surjective l
      obtain rfl : dartEquiv E (moveDart (h : G) s) = k := (smul_dartEquiv (h : G) s).symm.trans hk
      simp only [Equiv.symm_apply_apply, moveDart_fst, moveDart_snd, cls_smul h.2]
  left_inv := by
    rintro ⟨⟨e⟩, b⟩
    exact congrArg (fun s : E × Bool => (cls H s.1, s.2)) ((dartEquiv E).symm_apply_apply (e, b))
  right_inv := by
    rintro ⟨k⟩
    exact congrArg Quotient.mk'' ((dartEquiv E).apply_symm_apply k)

/-- **The ends of the edges of the quotient graph** are the classes of ends of the proofs. -/
theorem target_edgeClassEquiv (q : EdgeClass H E) (b : Bool) :
    (quotient (actsWithoutInversions T H)).target (edgeClassEquiv H (q, b)) = T.endClass H q b := by
  obtain ⟨e⟩ := q
  exact congrArg Quotient.mk'' (target_dartEquiv (e, b))

/-- The reverse of an oriented edge of the quotient graph is the same class with the other
direction. -/
theorem reverse_edgeClassEquiv (q : EdgeClass H E) (b : Bool) :
    (quotient (actsWithoutInversions T H)).reverse (edgeClassEquiv H (q, b)) =
      edgeClassEquiv H (q, !b) := by
  obtain ⟨e⟩ := q
  exact congrArg Quotient.mk'' (reverse_dartEquiv (e, b))

/-! ### Cores -/

variable {T H}

/-- The oriented edges of the tree whose classes belong to a core. -/
def coreEdges (C : Core T H) : Set (E ⊕ E) :=
  {k | cls H ((dartEquiv E).symm k).1 ∈ C.edges}

theorem mem_coreEdges {C : Core T H} {s : E × Bool} :
    dartEquiv E s ∈ coreEdges C ↔ cls H s.1 ∈ C.edges := by
  simp [coreEdges]

/-- The edges of a core form a subtree on which the subgroup acts cocompactly. -/
theorem isCocompactSubtree_coreEdges (C : Core T H) :
    IsCocompactSubtree H (ofEnds T.ends) (coreEdges C) := by
  obtain ⟨⟨e₀⟩, he₀⟩ := C.nonempty
  have : Nonempty V := ⟨T.ends e₀ true⟩
  exact
  { toIsTree := (isEdgeFreeTree T).toIsTree
    toIsAction := (actsWithoutInversions T H).toIsAction
    nonempty_edges := ⟨dartEquiv E (e₀, true), mem_coreEdges.2 he₀⟩
    isSubgraph := fun k hk => by
      obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
      rw [reverse_dartEquiv]
      exact mem_coreEdges.2 (mem_coreEdges.1 hk :)
    exists_path := fun k hk l hl => by
      obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
      obtain ⟨t, rfl⟩ := (dartEquiv E).surjective l
      rw [target_dartEquiv, target_dartEquiv]
      refine ⟨_, isEdgePath_map_dartEquiv.2 (T.path_walk _ _), fun f hf => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
      exact mem_coreEdges.2 (C.convex _ _ (C.ends_mem_verts (mem_coreEdges.1 hk) _)
        (C.ends_mem_verts (mem_coreEdges.1 hl) _) _ (List.mem_map_of_mem hu))
    smul_mem := fun h k hk => by
      obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
      have := mem_coreEdges.1 hk
      rw [← cls_smul h.2] at this
      exact (smul_dartEquiv (h : G) s) ▸ mem_coreEdges.2 this
    finite := by
      refine ((C.edges ×ˢ Finset.univ).finite_toSet.image (edgeClassEquiv H)).subset ?_
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
      exact ⟨(cls H s.1, s.2), by simpa using mem_coreEdges.1 hk, rfl⟩ }

/-- Every subtree on which the subgroup acts cocompactly is given by a core. -/
theorem exists_coreEdges_eq {S : Set (E ⊕ E)} (h : IsCocompactSubtree H (ofEnds T.ends) S) :
    ∃ C : Core T H, coreEdges C = S := by
  have hflip : ∀ s, dartEquiv E s ∈ S → ∀ b, dartEquiv E (s.1, b) ∈ S := by
    rintro ⟨e, c⟩ hs b
    rcases eq_or_ne b c with rfl | hb
    · exact hs
    · obtain rfl : b = !c := Bool.eq_not.2 hb
      exact reverse_dartEquiv (ends := T.ends) (e, c) ▸ h.isSubgraph _ hs
  have hfin : {q : EdgeClass H E | ∃ s, dartEquiv E s ∈ S ∧ cls H s.1 = q}.Finite := by
    refine (h.finite.image fun q => ((edgeClassEquiv H).symm q).1).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨_, hs, rfl⟩,
      congrArg Prod.fst ((edgeClassEquiv H).symm_apply_apply (cls H s.1, s.2))⟩
  have hS : ∀ s, cls H s.1 ∈ hfin.toFinset ↔ dartEquiv E s ∈ S := by
    rintro ⟨e, b⟩
    refine hfin.mem_toFinset.trans ⟨fun ⟨⟨f, c⟩, hf, he⟩ => ?_, fun hs => ⟨_, hs, rfl⟩⟩
    obtain ⟨g, hg, rfl⟩ := cls_eq_iff.1 he.symm
    have := h.smul_mem ⟨g, hg⟩ _ (hflip _ hf b)
    exact (smul_dartEquiv g (f, b)) ▸ this
  have hend : ∀ x, cls H x ∈ T.classVerts H hfin.toFinset →
      ∃ k ∈ S, (ofEnds T.ends).target k = x := by
    intro x hx
    obtain ⟨e, b, he, hex⟩ := T.mem_classVerts.1 hx
    obtain ⟨g, hg, rfl⟩ := cls_eq_iff.1 hex.symm
    refine ⟨dartEquiv E (g • e, b), (hS (g • e, b)).1 ((cls_smul hg e).symm ▸ he), ?_⟩
    rw [target_dartEquiv, T.ends_smul]
  obtain ⟨k, hk⟩ := h.nonempty_edges
  obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
  refine ⟨⟨hfin.toFinset, ⟨_, (hS s).2 hk⟩, fun x y hx hy e he => ?_⟩, Set.ext fun k => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hend x hx
    obtain ⟨l, hl, rfl⟩ := hend y hy
    obtain ⟨p, hp, hpS⟩ := h.exists_path k hk l hl
    obtain ⟨p, rfl⟩ := (List.map_surjective_iff.2 (dartEquiv E).surjective) p
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (T.mem_of_mem_path (isEdgePath_map_dartEquiv.1 hp) he)
    exact (hS s).2 (hpS _ (List.mem_map_of_mem hs))
  · obtain ⟨s, rfl⟩ := (dartEquiv E).surjective k
    exact mem_coreEdges.trans (hS s)

/-- **Cores**: the cores of the proofs are the subtrees on which the subgroup acts cocompactly. -/
noncomputable def coreEquiv : Core T H ≃ {S // IsCocompactSubtree H (ofEnds T.ends) S} :=
  .ofBijective (fun C => ⟨coreEdges C, isCocompactSubtree_coreEdges C⟩)
    ⟨fun C C' h => by
      have h : C.edges = C'.edges := by
        ext ⟨e⟩
        exact mem_coreEdges.symm.trans
          ((Set.ext_iff.1 (congrArg Subtype.val h) (dartEquiv E (e, true))).trans mem_coreEdges)
      cases C
      cases C'
      cases h
      rfl,
    fun S => (exists_coreEdges_eq S.2).imp fun _ => Subtype.ext⟩

end Published2.Links.Graph
