/-
The presentation of the edge-path group of a simplicial complex.
-/
import Canon.Lemmas.Links2.SimplicialPath.Moves
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The presentation of the edge-path group

For a maximal tree `T` in the graph of a connected simplicial complex `K`, the relators
`SimplicialPath.relators K T` present the edge-path group of the two-skeleton of `K`.

## Main results

* `Published2.SimplicialPath.presentation`: the isomorphism.
* `Published2.SimplicialPath.presentation_of`: the generator of an oriented edge goes to the class
  of the closed path that reaches the edge along the tree, runs along it and returns along the tree.
-/

open SimpleGraph

namespace Published2

/-- In a graph that contains a graph without cycles, walks along the latter with the same ends are
homotopic without any cells. -/
theorem walkHomotopic_mapLe_of_isAcyclic {V : Type*} {G T : SimpleGraph V}
    {F : ∀ u, Set (G.Walk u u)} (hT : T ≤ G) (hT' : T.IsAcyclic) {u v : V} (p q : T.Walk u v) :
    WalkHomotopic F (p.mapLe hT) (q.mapLe hT) := by
  classical
  have key : ∀ {u v : V} (p : T.Walk u v), ∃ p' : T.Walk u v, p'.IsPath ∧
      WalkHomotopic F (p.mapLe hT) (p'.mapLe hT) := by
    intro u v p
    induction p with
    | nil => exact ⟨.nil, .nil, .refl _⟩
    | @cons u w v h p ih =>
      obtain ⟨p', hp', hpp'⟩ := ih
      by_cases hu : u ∈ p'.support
      · have h1 : p'.takeUntil u hu = .cons h.symm .nil :=
          congrArg Subtype.val ((hT'.subsingleton_path _ _).elim ⟨_, hp'.takeUntil hu⟩
            ⟨.cons h.symm .nil, by simp [h.ne']⟩)
        refine ⟨p'.dropUntil u hu, hp'.dropUntil hu, ?_⟩
        have h2 : p' = .cons h.symm (p'.dropUntil u hu) := by
          conv_lhs => rw [← p'.take_spec hu, h1]
          rfl
        have h3 := hpp'.cons (hT h)
        rw [h2] at h3
        exact h3.trans (.backtrack .nil (hT h) _)
      · exact ⟨.cons h p', hp'.cons hu, hpp'.cons (hT h)⟩
  obtain ⟨p', hp', hpp'⟩ := key p
  obtain ⟨q', hq', hqq'⟩ := key q
  obtain rfl : p' = q' := 
    congrArg Subtype.val ((hT'.subsingleton_path _ _).elim ⟨p', hp'⟩ ⟨q', hq'⟩)
  exact hpp'.trans hqq'.symm

namespace SimplicialPath

variable {V : Type*} {K : AbstractSimplicialComplex V} {T : SimpleGraph V} {u v w : V}

/-! ### The presented group -/

section Relations

variable {K : PreAbstractSimplicialComplex V}

/-- The triangle relation in the presented group. -/
theorem of_mul_of {s : Finset V} (hs : s ∈ K) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (PresentedGroup.of ⟨u, v, s, hs, hu, hv⟩ * .of ⟨v, w, s, hs, hv, hw⟩ :
      PresentedGroup (relators K T)) = .of ⟨u, w, s, hs, hu, hw⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (.inr ⟨s, hs, u, v, w, hu, hv, hw, rfl⟩)

/-- An edge from a vertex to itself is trivial in the presented group. -/
theorem of_self (h : ∃ s ∈ K, v ∈ s ∧ v ∈ s) :
    (PresentedGroup.of ⟨v, v, h⟩ : PresentedGroup (relators K T)) = 1 := by
  obtain ⟨s, hs, hv, -⟩ := h
  exact mul_eq_left.1 (of_mul_of hs hv hv hv)

/-- An edge of the tree is trivial in the presented group. -/
theorem of_tree (e : OrientedEdge K) (he : T.Adj e.source e.target) :
    (PresentedGroup.of e : PresentedGroup (relators K T)) = 1 :=
  PresentedGroup.one_of_mem (.inl ⟨e, he, rfl⟩)

end Relations

/-! ### From edge paths to the presented group -/

/-- The word of an edge path in the presented group. -/
def word (K : AbstractSimplicialComplex V) (T : SimpleGraph V) :
    ∀ {u v : V}, (twoSkeleton K).Walk u v →
      PresentedGroup (relators K.toPreAbstractSimplicialComplex T)
  | _, _, .nil => 1
  | u, _, @Walk.cons _ _ _ w _ h p => .of ⟨u, w, h.2⟩ * word K T p

theorem word_append (p : (twoSkeleton K).Walk u v) (q : (twoSkeleton K).Walk v w) :
    word K T (p.append q) = word K T p * word K T q := by
  induction p with
  | nil => rw [Walk.nil_append, word, one_mul]
  | cons h p ih => rw [Walk.cons_append, word, ih, word, mul_assoc]

theorem word_eq_of_walkHomotopic {p q : (twoSkeleton K).Walk u v}
    (h : WalkHomotopic (twoSkeleton K).cells p q) : word K T p = word K T q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    obtain ⟨-, s, hs, ha, hb⟩ := id h
    rw [word_append, word_append, word, word, ← mul_assoc (PresentedGroup.of _),
      of_mul_of hs ha hb ha, of_self, one_mul]
  | @cell a _ p c hc q =>
    obtain ⟨h3, s, hs, hmem⟩ := mem_cells_iff.1 hc
    cases c with
    | nil => simp at h3
    | @cons _ b _ h1 c =>
    cases c with
    | nil => simp at h3
    | @cons _ d _ h2 c =>
    cases c with
    | nil => simp at h3
    | @cons _ e _ h4 c =>
    cases c with
    | cons _ _ => simp at h3
    | nil =>
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hd := hmem d (by simp)
    rw [word_append, word_append, word_append, word, word, word, word, mul_one,
      ← mul_assoc (PresentedGroup.of _) (PresentedGroup.of _), of_mul_of hs ha hb hd,
      of_mul_of hs ha hd ha, of_self, one_mul]

/-- Along the tree the word is trivial. -/
theorem word_mapLe (hT : T ≤ (twoSkeleton K).toSimpleGraph) (p : T.Walk u v) :
    word K T (p.mapLe hT) = 1 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.mapLe, Walk.map_cons, word, of_tree _ h, one_mul]
    exact ih

/-- The word of a class of edge paths in the presented group. -/
def wordClass (T : SimpleGraph V) :
    EdgePathClass (twoSkeleton K) u v →
      PresentedGroup (relators K.toPreAbstractSimplicialComplex T) :=
  Quot.lift (word K T) fun _ _ => word_eq_of_walkHomotopic

theorem wordClass_comp (c : EdgePathClass (twoSkeleton K) u v)
    (d : EdgePathClass (twoSkeleton K) v w) :
    wordClass T (c.comp d) = wordClass T c * wordClass T d := by
  obtain ⟨p⟩ := c
  obtain ⟨q⟩ := d
  exact word_append p q

theorem wordClass_inv (c : EdgePathClass (twoSkeleton K) u v) :
    wordClass T c.inv = (wordClass T c)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← wordClass_comp, EdgePathClass.inv_comp]; rfl

/-! ### From the presented group to edge paths -/

open Classical in
/-- The class of an oriented edge, as an edge path. -/
noncomputable def edgeClass (e : OrientedEdge K.toPreAbstractSimplicialComplex) :
    EdgePathClass (twoSkeleton K) e.source e.target :=
  if h : e.source = e.target then h ▸ .mk .nil
  else .mk (Adj.toWalk (G := (twoSkeleton K).toSimpleGraph) ⟨h, e.exists_mem⟩)

theorem step_eq (e : OrientedEdge K.toPreAbstractSimplicialComplex) :
    step K e.source e.target = some (edgeClass e) := by
  unfold step edgeClass
  split_ifs with h h1
  · rfl
  · rfl
  · exact absurd ⟨h, e.exists_mem⟩ h1

theorem edgeClass_comp {s : Finset V} (hs : s ∈ K) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (edgeClass ⟨u, v, s, hs, hu, hv⟩).comp (edgeClass ⟨v, w, s, hs, hv, hw⟩) =
      edgeClass ⟨u, w, s, hs, hu, hw⟩ := by
  obtain ⟨c, d, hc, hd, h⟩ := exists_step hs hu hv hw
  have h1 := step_eq ⟨u, v, s, hs, hu, hv⟩
  have h2 := step_eq ⟨v, w, s, hs, hv, hw⟩
  have h3 := step_eq ⟨u, w, s, hs, hu, hw⟩
  rw [hc] at h1
  rw [hd] at h2
  rw [h] at h3
  rw [← Option.some.inj h1, ← Option.some.inj h2, ← Option.some.inj h3]

theorem edgeClass_of_adj (h : (twoSkeleton K).Adj u w) : edgeClass ⟨u, w, h.2⟩ = .mk h.toWalk := by
  simp [edgeClass, h.1]

theorem wordClass_edgeClass (e : OrientedEdge K.toPreAbstractSimplicialComplex) :
    wordClass T (edgeClass e) = .of e := by
  obtain ⟨u, w, h⟩ := e
  by_cases huw : u = w
  · subst huw
    rw [of_self]
    simp only [edgeClass, dite_true]
    rfl
  · rw [edgeClass_of_adj ⟨huw, h⟩]
    exact mul_one _

/-- The class of the walk along the tree from one vertex to another. -/
noncomputable def treeClass (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (u v : V) :
    EdgePathClass (twoSkeleton K) u v :=
  .mk ((hT'.connected.preconnected u v).some.mapLe hT)

theorem treeClass_eq (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (p : T.Walk u v) :
    treeClass hT hT' u v = .mk (p.mapLe hT) :=
  Quot.sound (walkHomotopic_mapLe_of_isAcyclic hT hT'.isAcyclic _ _)

theorem wordClass_treeClass (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (u v : V) :
    wordClass T (treeClass hT hT' u v) = 1 :=
  word_mapLe hT _

/-- The closed path at `v₀` of a class of edge paths from `u` to `v`: out along the tree and back
along the tree. -/
noncomputable def closeUp (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V)
    (c : EdgePathClass (twoSkeleton K) u v) : EdgePathGroup (twoSkeleton K) v₀ :=
  (treeClass hT hT' v₀ u).comp (c.comp (treeClass hT hT' v₀ v).inv)

theorem closeUp_comp (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V)
    (c : EdgePathClass (twoSkeleton K) u v) (d : EdgePathClass (twoSkeleton K) v w) :
    closeUp hT hT' v₀ (c.comp d) = closeUp hT hT' v₀ c * closeUp hT hT' v₀ d := by
  change _ = EdgePathClass.comp (closeUp hT hT' v₀ c) (closeUp hT hT' v₀ d)
  unfold closeUp
  rw [EdgePathClass.comp_assoc, EdgePathClass.comp_assoc, EdgePathClass.comp_assoc,
    ← EdgePathClass.comp_assoc (treeClass hT hT' v₀ v).inv, EdgePathClass.inv_comp,
    EdgePathClass.nil_comp]

theorem closeUp_nil (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ v : V) :
    closeUp hT hT' v₀ (.mk (.nil : (twoSkeleton K).Walk v v)) = 1 := by
  unfold closeUp
  rw [EdgePathClass.nil_comp, EdgePathClass.comp_inv]
  rfl

theorem closeUp_mapLe (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V)
    (p : T.Walk u v) : closeUp hT hT' v₀ (.mk (p.mapLe hT)) = 1 := by
  obtain ⟨q⟩ := hT'.connected.preconnected v₀ u
  have h : (treeClass hT hT' v₀ u).comp (.mk (p.mapLe hT)) = treeClass hT hT' v₀ v := by
    rw [treeClass_eq hT hT' q, treeClass_eq hT hT' (q.append p)]
    exact congrArg EdgePathClass.mk (Walk.map_append _ q p).symm
  unfold closeUp
  rw [← EdgePathClass.comp_assoc, h, EdgePathClass.comp_inv]
  rfl

/-- The homomorphism from the presented group to the edge-path group. -/
noncomputable def ofPresented (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V) :
    PresentedGroup (relators K.toPreAbstractSimplicialComplex T) →*
      EdgePathGroup (twoSkeleton K) v₀ :=
  PresentedGroup.toGroup (f := fun e => closeUp hT hT' v₀ (edgeClass e)) <| by
    rintro _ (⟨e, he, rfl⟩ | ⟨s, hs, u, v, w, hu, hv, hw, rfl⟩)
    · rw [FreeGroup.lift_apply_of, edgeClass_of_adj (hT he)]
      exact closeUp_mapLe hT hT' v₀ he.toWalk
    · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, ← closeUp_comp, edgeClass_comp hs hu hv hw, mul_inv_cancel]

theorem ofPresented_word (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V)
    (p : (twoSkeleton K).Walk u v) :
    ofPresented hT hT' v₀ (word K T p) = closeUp hT hT' v₀ (.mk p) := by
  induction p with
  | nil => rw [word, map_one, closeUp_nil]
  | cons h p ih =>
    rw [word, map_mul, ih, ofPresented, PresentedGroup.toGroup.of, edgeClass_of_adj h,
      ← closeUp_comp]
    rfl

/-- **The presentation of the edge-path group** of a connected simplicial complex: the relators for
a maximal tree `T` present the edge-path group at any vertex. -/
noncomputable def presentation (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V) :
    PresentedGroup (relators K.toPreAbstractSimplicialComplex T) ≃*
      EdgePathGroup (twoSkeleton K) v₀ :=
  MonoidHom.toMulEquiv (ofPresented hT hT' v₀)
    { toFun := wordClass T
      map_one' := rfl
      map_mul' := wordClass_comp }
    (PresentedGroup.ext fun e => by
      change wordClass T (ofPresented hT hT' v₀ (.of e)) = .of e
      rw [ofPresented, PresentedGroup.toGroup.of, closeUp, wordClass_comp, wordClass_comp,
        wordClass_inv, wordClass_treeClass, wordClass_treeClass, wordClass_edgeClass, inv_one,
        mul_one, one_mul])
    (MonoidHom.ext <| by
      rintro ⟨p⟩
      refine (ofPresented_word hT hT' v₀ p).trans ?_
      unfold closeUp
      rw [treeClass_eq hT hT' (.nil : T.Walk v₀ v₀)]
      exact (EdgePathClass.nil_comp _).trans (EdgePathClass.comp_nil _))

/-- The generator of an oriented edge goes to the class of the closed path that reaches the edge
along the tree, runs along it and returns along the tree. -/
theorem presentation_of (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v₀ : V)
    (e : OrientedEdge K.toPreAbstractSimplicialComplex) :
    presentation hT hT' v₀ (.of e) = closeUp hT hT' v₀ (edgeClass e) := by
  change ofPresented hT hT' v₀ (.of e) = _
  rw [ofPresented, PresentedGroup.toGroup.of]

end SimplicialPath

end Published2
