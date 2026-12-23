import Canon.Lemmas.Jacobi.GlueMap
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Jacobi.Algebra
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Gluing one diagram into another

## Compatibility with the relations

The diagram `C.glueInto D φ` depends on the two diagrams through bijections of their half-edges
in a natural way. The first part of this file shows that renaming the vertices and legs of `C`
or of `D`, reversing the cyclic order at a vertex and the three terms of an IHX relation are
carried to the same operations on the glued diagram, and that the condition for the gluing to be
admissible is not affected. It follows that `Jacobi.TangleDiagram.diffOp` respects the relations
of the space of open diagrams in both arguments.

## Counting legs and vertices

The diagram obtained by gluing all legs of an open diagram `C` to legs of a diagram `D` has the
trivalent vertices of both and the legs of `D` that are not glued. Hence the operator `∂_C`
vanishes on diagrams with fewer legs than `C`, lowers the number of legs by the number of legs
of `C`, and preserves the degree when `C` has as many trivalent vertices as legs, as the wheels
and their products do. The operator of the empty diagram is the identity.

The second part also has the two facts that turn this into statements on series of diagrams: the
terms of an exponential stay in a multiplicative family of submodules that contains the terms of
the exponent, and a linear map that is the identity up to lower terms of an exhaustive filtration
is bijective.
-/

namespace Jacobi

namespace Diagram

section matching

variable {L M L' M' : Type*} [Fintype L] [DecidableEq M] [Fintype L'] [DecidableEq M']

/-- The matching along `φ` sends a leg of the first graph to its image. -/
theorem matching_inl (φ : L ↪ M) (l : L) : matching φ (Sum.inl l) = Sum.inr (φ l) :=
  rfl

/-- The matching along `φ` sends the image of a leg of the first graph back to it. -/
theorem matching_inr_apply (φ : L ↪ M) (l : L) : matching φ (Sum.inr (φ l)) = Sum.inl l := by
  have h : ∃ l', φ l' = φ l := ⟨l, rfl⟩
  rw [matching, dif_pos h]
  exact congrArg Sum.inl (φ.right_inv_of_invOfMemRange l)

/-- The matching along `φ` fixes the legs of the second graph outside the image of `φ`. -/
theorem matching_inr_of_not_exists (φ : L ↪ M) {y : M} (h : ¬ ∃ l, φ l = y) :
    matching φ (Sum.inr y) = Sum.inr y :=
  dif_neg h

/-- The matching along an injection is an involution. -/
theorem matching_matching (φ : L ↪ M) (x : L ⊕ M) : matching φ (matching φ x) = x := by
  rcases x with l | y
  · rw [matching_inl, matching_inr_apply]
  · by_cases h : ∃ l, φ l = y
    · obtain ⟨l, rfl⟩ := h
      rw [matching_inr_apply, matching_inl]
    · rw [matching_inr_of_not_exists φ h, matching_inr_of_not_exists φ h]

/-- The legs fixed by the matching along `φ` are the legs of the second graph outside the image
of `φ`. -/
theorem matching_eq_self_iff (φ : L ↪ M) (x : L ⊕ M) :
    matching φ x = x ↔ ∃ y, x = Sum.inr y ∧ ¬ ∃ l, φ l = y := by
  rcases x with l | y
  · simp [matching_inl]
  · by_cases h : ∃ l, φ l = y
    · obtain ⟨l, rfl⟩ := h
      simp [matching_inr_apply]
    · simp only [matching_inr_of_not_exists φ h, true_iff]
      exact ⟨y, rfl, h⟩

/-- Renaming the legs of both graphs carries the matching along `φ` to the matching along the
renamed injection. -/
theorem matching_sumCongr (g₁ : L ≃ L') (g₂ : M ≃ M') (φ : L ↪ M) (φ' : L' ↪ M')
    (h : ∀ l, φ' (g₁ l) = g₂ (φ l)) (x : L ⊕ M) :
    matching φ' (Equiv.sumCongr g₁ g₂ x) = Equiv.sumCongr g₁ g₂ (matching φ x) := by
  rcases x with l | y
  · change matching φ' (Sum.inl (g₁ l)) = Sum.inr (g₂ (φ l))
    rw [matching_inl, h]
  · by_cases hy : ∃ l, φ l = y
    · obtain ⟨l, rfl⟩ := hy
      change matching φ' (Sum.inr (g₂ (φ l))) = Equiv.sumCongr g₁ g₂ (matching φ (Sum.inr (φ l)))
      rw [← h, matching_inr_apply, matching_inr_apply]
      rfl
    · have hy' : ¬ ∃ l', φ' l' = g₂ y := by
        rintro ⟨l', hl'⟩
        apply hy
        refine ⟨g₁.symm l', g₂.injective ?_⟩
        rw [← h, g₁.apply_symm_apply, hl']
      change matching φ' (Sum.inr (g₂ y)) = Equiv.sumCongr g₁ g₂ (matching φ (Sum.inr y))
      rw [matching_inr_of_not_exists φ' hy', matching_inr_of_not_exists φ hy]
      rfl

end matching

section congr

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]

/-- Gluing equal graphs gives equal graphs. -/
theorem glue_congr {D E : Diagram V L} (hDE : D = E) {m : L → L} (h : D.GlueValid m)
    (h' : E.GlueValid m) : D.glue m h = E.glue m h' := by
  subst hDE
  rfl

/-- In the glued graph, an edge of the original graph between two half-edges at trivalent
vertices is kept. -/
theorem glue_pair_inl (D : Diagram V L) {m : L → L} (h : D.GlueValid m) {a b : V × Fin 3}
    (hab : D.pair (Sum.inl a) = Sum.inl b) : (D.glue m h).pair (Sum.inl a) = Sum.inl b := by
  apply glueIncl_injective m
  rw [glueIncl_glue_pair]
  change D.chase m (Fintype.card L) (D.pair (Sum.inl a)) = Sum.inl b
  rw [hab, D.chase_of_fixed m _ (legMap_inl m b)]

end congr

/-- Transport along a bijection and then along its inverse gives the graph back. -/
theorem map_map_symm {V L W M : Type*} (D : Diagram V L) (e : HalfEdge V L ≃ HalfEdge W M) :
    (D.map e).map e.symm = D := by
  rw [map_map, Equiv.self_trans_symm, map_refl]

section transport

variable {V L W M : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M]
  [Fintype L] [Fintype M]

variable {m : L → L} {m' : M → M} (e : HalfEdge V L ≃ HalfEdge W M)
  (he : ∀ x, legMap m' (e x) = e (legMap m x)) (hcard : Fintype.card L = Fintype.card M)

include he hcard

/-- A gluing is valid exactly when the gluing carried along a bijection of half-edges is. -/
theorem glueValid_map_iff (D : Diagram V L) : (D.map e).GlueValid m' ↔ D.GlueValid m := by
  refine ⟨fun h => ?_, fun h => h.map e he hcard⟩
  have := h.map e.symm (legMap_symm_apply e he) hcard.symm
  rwa [map_map_symm] at this

/-- A gluing is proper exactly when the gluing carried along a bijection of half-edges is. -/
theorem glueProper_map_iff (D : Diagram V L) : (D.map e).GlueProper m' ↔ D.GlueProper m := by
  refine ⟨fun h => ?_, fun h => h.map e he hcard⟩
  have := h.map e.symm (legMap_symm_apply e he) hcard.symm
  rwa [map_map_symm] at this

end transport

section linked

variable {V L W M : Type*}

/-- The vertex of a renamed half-edge is the renamed vertex. -/
theorem vertexOf_sumCongr (f : V ≃ W) (g : L ≃ M) (x : HalfEdge V L) :
    vertexOf (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g x)
      = Sum.map f g (vertexOf x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- Renaming the vertices and the legs carries components to components. -/
theorem Linked.map_sumCongr {D : Diagram V L} (f : V ≃ W) (g : L ≃ M) {a b : V ⊕ L}
    (h : D.Linked a b) :
    (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).Linked
      (Sum.map f g a) (Sum.map f g b) := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← vertexOf_sumCongr, ← vertexOf_sumCongr]
  refine Linked.map _ (fun z => map_pair_apply _ _ z) (fun z z' hz => ?_) h x y rfl rfl
  rw [vertexOf_sumCongr, vertexOf_sumCongr, hz]
  exact Linked.refl _ _

/-- Every trivalent vertex is joined to a leg exactly when this holds after renaming the vertices
and the legs. -/
theorem forall_exists_linked_map_iff (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    (∀ w : W, ∃ l' : M, (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).Linked
        (Sum.inl w) (Sum.inr l')) ↔ ∀ v : V, ∃ l : L, D.Linked (Sum.inl v) (Sum.inr l) := by
  constructor
  · intro h v
    obtain ⟨l', hl'⟩ := h (f v)
    have := Linked.map_sumCongr f.symm g.symm hl'
    have e : ((D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).map
        (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm)) = D :=
      map_map_symm D _
    rw [e] at this
    exact ⟨g.symm l', by simpa using this⟩
  · intro h w
    obtain ⟨l, hl⟩ := h (f.symm w)
    have := Linked.map_sumCongr f g hl
    exact ⟨g l, by simpa using this⟩

end linked

section swap

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Exchanging the partners of two half-edges twice gives the graph back. -/
theorem conj_swap_swap (G : Diagram V L) (a b : HalfEdge V L) :
    (G.conj (Equiv.swap a b)).conj (Equiv.swap a b) = G := by
  rw [← conj_mul, Equiv.swap_mul_self, conj_one]

/-- If the vertices of two half-edges lie in one component before and after the half-edges
exchange their partners, then the exchange does not change whether every trivalent vertex is
joined to a leg. -/
theorem forall_exists_linked_conj_swap_iff (G : Diagram V L) (a b : HalfEdge V L)
    (h1 : G.Linked (vertexOf a) (vertexOf b))
    (h2 : (G.conj (Equiv.swap a b)).Linked (vertexOf a) (vertexOf b)) :
    (∀ v : V, ∃ l : L, (G.conj (Equiv.swap a b)).Linked (Sum.inl v) (Sum.inr l)) ↔
      ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l) := by
  constructor
  · intro h v
    obtain ⟨l, hl⟩ := h v
    have := Linked.conj_swap (D := G.conj (Equiv.swap a b)) (a := a) (b := b)
      (by rwa [conj_swap_swap]) hl
    rw [conj_swap_swap] at this
    exact ⟨l, this⟩
  · intro h v
    obtain ⟨l, hl⟩ := h v
    exact ⟨l, Linked.conj_swap h2 hl⟩

variable [Fintype L]

/-- Gluing commutes with the exchange of the partners of two half-edges at trivalent vertices. -/
theorem glue_conj_swap (Γ : Diagram V L) {m : L → L} (p q : V × Fin 3) (h : Γ.GlueValid m)
    (h' : (Γ.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).GlueValid m) :
    (Γ.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).glue m h'
      = (Γ.glue m h).conj (Equiv.swap (Sum.inl p) (Sum.inl q)) := by
  rw [← glueEquiv_swap (m := m) p q]
  exact glue_map _ (legMap_swap_inl_inl p q) Γ rfl h h'

/-- The exchange of the partners of two half-edges at trivalent vertices does not change whether
a gluing gives a diagram with a leg in each component, provided that the two vertices lie in one
component of the glued graph before and after the exchange. -/
theorem glue_conj_swap_iff (Γ Γ' : Diagram V L) (m : L → L) (p q : V × Fin 3)
    (hΓ : Γ' = Γ.conj (Equiv.swap (Sum.inl p) (Sum.inl q)))
    (h1 : ∀ hv : Γ.GlueValid m, (Γ.glue m hv).Linked (Sum.inl p.1) (Sum.inl q.1))
    (h2 : ∀ hv : Γ.GlueValid m,
      ((Γ.glue m hv).conj (Equiv.swap (Sum.inl p) (Sum.inl q))).Linked
        (Sum.inl p.1) (Sum.inl q.1)) :
    (∃ h : Γ'.GlueValid m, Γ'.GlueProper m ∧
        ∀ v : V, ∃ l : {l : L // m l = l}, (Γ'.glue m h).Linked (Sum.inl v) (Sum.inr l)) ↔
      ∃ h : Γ.GlueValid m, Γ.GlueProper m ∧
        ∀ v : V, ∃ l : {l : L // m l = l}, (Γ.glue m h).Linked (Sum.inl v) (Sum.inr l) := by
  subst hΓ
  constructor
  · rintro ⟨hv', hp', hl'⟩
    have hv := (glueValid_map_iff _ (legMap_swap_inl_inl p q) rfl Γ).mp hv'
    refine ⟨hv, (glueProper_map_iff _ (legMap_swap_inl_inl p q) rfl Γ).mp hp', ?_⟩
    rw [glue_conj_swap Γ p q hv hv'] at hl'
    exact (forall_exists_linked_conj_swap_iff _ _ _ (h1 hv) (h2 hv)).mp hl'
  · rintro ⟨hv, hp, hl⟩
    have hv' := (glueValid_map_iff _ (legMap_swap_inl_inl p q) rfl Γ).mpr hv
    refine ⟨hv', (glueProper_map_iff _ (legMap_swap_inl_inl p q) rfl Γ).mpr hp, ?_⟩
    rw [glue_conj_swap Γ p q hv hv']
    exact (forall_exists_linked_conj_swap_iff _ _ _ (h1 hv) (h2 hv)).mpr hl

end swap

section rename

variable {V L W M : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M]
  [Fintype L] [Fintype M] {m : L → L} {m' : M → M} (f : V ≃ W) (g : L ≃ M)
  (hg : ∀ l, m' (g l) = g (m l))

include hg

/-- Gluing commutes with a renaming of the vertices and of the legs that commutes with the
matchings. -/
theorem glue_map_sumCongr (Γ : Diagram V L) (h : Γ.GlueValid m)
    (h' : (Γ.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).GlueValid m') :
    (Γ.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).glue m' h'
      = (Γ.glue m h).map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3)))
          (g.subtypeEquiv (fixed_iff_of_comm g hg))) := by
  rw [← glueEquiv_sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g hg]
  exact glue_map _ (legMap_sumCongr _ g hg) Γ (Fintype.card_congr g) h h'

/-- A renaming of the vertices and of the legs that commutes with the matchings does not change
whether a gluing gives a diagram with a leg in each component. -/
theorem glue_map_sumCongr_iff (Γ : Diagram V L) (Γ' : Diagram W M)
    (hΓ : Γ' = Γ.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) :
    (∃ h : Γ'.GlueValid m', Γ'.GlueProper m' ∧
        ∀ w : W, ∃ l : {l : M // m' l = l}, (Γ'.glue m' h).Linked (Sum.inl w) (Sum.inr l)) ↔
      ∃ h : Γ.GlueValid m, Γ.GlueProper m ∧
        ∀ v : V, ∃ l : {l : L // m l = l}, (Γ.glue m h).Linked (Sum.inl v) (Sum.inr l) := by
  subst hΓ
  have hcard := Fintype.card_congr g
  have he := legMap_sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g hg
  constructor
  · rintro ⟨hv', hp', hl'⟩
    have hv := (glueValid_map_iff _ he hcard Γ).mp hv'
    refine ⟨hv, (glueProper_map_iff _ he hcard Γ).mp hp', ?_⟩
    rw [glue_map_sumCongr f g hg Γ hv hv'] at hl'
    exact (forall_exists_linked_map_iff _ f _).mp hl'
  · rintro ⟨hv, hp, hl⟩
    have hv' := (glueValid_map_iff _ he hcard Γ).mpr hv
    refine ⟨hv', (glueProper_map_iff _ he hcard Γ).mpr hp, ?_⟩
    rw [glue_map_sumCongr f g hg Γ hv hv']
    exact (forall_exists_linked_map_iff _ f _).mpr hl

end rename

end Diagram

/-- Lists that differ by a rotation still do so after the entries are filtered and mapped. -/
theorem _root_.List.IsRotated.filterMap {α β : Type*} {l l' : List α} (h : l.IsRotated l')
    (f : α → Option β) : (l.filterMap f).IsRotated (l'.filterMap f) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  have h2 : l.filterMap f = (l.take (n % l.length)).filterMap f
      ++ (l.drop (n % l.length)).filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [h2]
  exact List.isRotated_append

/-- Lists that place the legs in the same way at a site still do so after the entries are
filtered and mapped. -/
theorem SiteKind.SameLegs.filterMap {α β : Type*} {c : SiteKind} {l l' : List α}
    (h : c.SameLegs l l') (f : α → Option β) : c.SameLegs (l.filterMap f) (l'.filterMap f) := by
  cases c
  · exact congrArg (List.filterMap f) h
  · exact List.IsRotated.filterMap h f
  · exact List.Perm.filterMap f h
  · exact List.Perm.filterMap f h

namespace TangleDiagram

variable {S : Type}

/-- Two diagrams with the same vertices, legs and lists of legs and with equal graphs are
equal. -/
theorem mk_eq_of_graph_eq {V L : Type} {iV : Fintype V} {dV : DecidableEq V} {iL : Fintype L}
    {dL : DecidableEq L} {G G' : Diagram V L} (h : G = G') (legs : S → List L)
    (h1 : ∀ s, (legs s).Nodup) (h2 : ∀ s t, s ≠ t → (legs s).Disjoint (legs t))
    (h3 : ∀ l, ∃ s, l ∈ legs s) (h4 : ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l))
    (h4' : ∀ v : V, ∃ l : L, G'.Linked (Sum.inl v) (Sum.inr l)) :
    (@TangleDiagram.mk S V L iV dV iL dL G legs h1 h2 h3 h4 : TangleDiagram S) =
      @TangleDiagram.mk S V L iV dV iL dL G' legs h1 h2 h3 h4' := by
  subst h
  rfl

/-- The diagram in which two half-edges at trivalent vertices have exchanged their partners;
reversing the cyclic order at a vertex and the terms of an IHX relation are of this form. -/
def conjSwap (D : TangleDiagram S) (p q : D.V × Fin 3)
    (hl : ∀ v : D.V, ∃ l : D.L,
      (D.graph.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).Linked (Sum.inl v) (Sum.inr l)) :
    TangleDiagram S :=
  { D with
    graph := D.graph.conj (Equiv.swap (Sum.inl p) (Sum.inl q))
    linked_leg := hl }

variable (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)

/-- Gluing the legs of one diagram to legs of another one is always valid. -/
theorem glueValid_matching : (C.graph.sum D.graph).GlueValid (Diagram.matching φ) :=
  Diagram.glueValid_of_involutive _ (Diagram.matching_matching φ)

section right

variable (p q : D.V × Fin 3)
  (hl : ∀ v : D.V, ∃ l : D.L,
    (D.graph.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).Linked (Sum.inl v) (Sum.inr l))

/-- An exchange of partners in the second diagram is an exchange of partners in the disjoint
union. -/
theorem sum_graph_conjSwap_right :
    C.graph.sum (D.conjSwap p q hl).graph = (C.graph.sum D.graph).conj
      (Equiv.swap (Sum.inl (Sum.inr p.1, p.2)) (Sum.inl (Sum.inr q.1, q.2))) :=
  Diagram.sum_conj_swap_right C.graph D.graph (Sum.inl p) (Sum.inl q)

/-- An exchange of partners in the second diagram does not change whether a gluing is
admissible, when the two vertices lie in one component of the glued graph before and after. -/
theorem glueAdmissible_conjSwap_right_iff
    (h1 : ∀ hv, ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).Linked
      (Sum.inl (Sum.inr p.1)) (Sum.inl (Sum.inr q.1)))
    (h2 : ∀ hv, (((C.graph.sum D.graph).glue (Diagram.matching φ) hv).conj
      (Equiv.swap (Sum.inl (Sum.inr p.1, p.2)) (Sum.inl (Sum.inr q.1, q.2)))).Linked
        (Sum.inl (Sum.inr p.1)) (Sum.inl (Sum.inr q.1))) :
    C.GlueAdmissible (D.conjSwap p q hl) φ ↔ C.GlueAdmissible D φ :=
  Diagram.glue_conj_swap_iff _ _ _ (Sum.inr p.1, p.2) (Sum.inr q.1, q.2)
    (sum_graph_conjSwap_right C D p q hl) h1 h2

/-- Gluing into a diagram after an exchange of partners is the exchange of partners in the glued
diagram. -/
theorem glueInto_conjSwap_right (h : C.GlueAdmissible D φ)
    (h' : C.GlueAdmissible (D.conjSwap p q hl) φ)
    (hl' : ∀ v : C.V ⊕ D.V, ∃ l : (C.glueInto D φ h).L,
      ((C.glueInto D φ h).graph.conj
        (Equiv.swap (Sum.inl (Sum.inr p.1, p.2)) (Sum.inl (Sum.inr q.1, q.2)))).Linked
          (Sum.inl v) (Sum.inr l)) :
    C.glueInto (D.conjSwap p q hl) φ h'
      = (C.glueInto D φ h).conjSwap (Sum.inr p.1, p.2) (Sum.inr q.1, q.2) hl' := by
  refine mk_eq_of_graph_eq ?_ ..
  have hv' : ((C.graph.sum D.graph).conj
      (Equiv.swap (Sum.inl (Sum.inr p.1, p.2)) (Sum.inl (Sum.inr q.1, q.2)))).GlueValid
        (Diagram.matching φ) := by
    rw [← sum_graph_conjSwap_right C D p q hl]
    exact h'.fst
  exact (Diagram.glue_congr (sum_graph_conjSwap_right C D p q hl) h'.fst hv').trans
    (Diagram.glue_conj_swap _ _ _ h.fst hv')

end right

section left

variable (p q : C.V × Fin 3)
  (hl : ∀ v : C.V, ∃ l : C.L,
    (C.graph.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).Linked (Sum.inl v) (Sum.inr l))

/-- An exchange of partners in the first diagram is an exchange of partners in the disjoint
union. -/
theorem sum_graph_conjSwap_left :
    (C.conjSwap p q hl).graph.sum D.graph = (C.graph.sum D.graph).conj
      (Equiv.swap (Sum.inl (Sum.inl p.1, p.2)) (Sum.inl (Sum.inl q.1, q.2))) :=
  Diagram.sum_conj_swap_left C.graph D.graph (Sum.inl p) (Sum.inl q)

/-- An exchange of partners in the first diagram does not change whether a gluing is admissible,
when the two vertices lie in one component of the glued graph before and after. -/
theorem glueAdmissible_conjSwap_left_iff
    (h1 : ∀ hv, ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).Linked
      (Sum.inl (Sum.inl p.1)) (Sum.inl (Sum.inl q.1)))
    (h2 : ∀ hv, (((C.graph.sum D.graph).glue (Diagram.matching φ) hv).conj
      (Equiv.swap (Sum.inl (Sum.inl p.1, p.2)) (Sum.inl (Sum.inl q.1, q.2)))).Linked
        (Sum.inl (Sum.inl p.1)) (Sum.inl (Sum.inl q.1))) :
    (C.conjSwap p q hl).GlueAdmissible D φ ↔ C.GlueAdmissible D φ :=
  Diagram.glue_conj_swap_iff _ _ _ (Sum.inl p.1, p.2) (Sum.inl q.1, q.2)
    (sum_graph_conjSwap_left C D p q hl) h1 h2

/-- Gluing a diagram after an exchange of partners in it is the exchange of partners in the
glued diagram. -/
theorem glueInto_conjSwap_left (h : C.GlueAdmissible D φ)
    (h' : (C.conjSwap p q hl).GlueAdmissible D φ)
    (hl' : ∀ v : C.V ⊕ D.V, ∃ l : (C.glueInto D φ h).L,
      ((C.glueInto D φ h).graph.conj
        (Equiv.swap (Sum.inl (Sum.inl p.1, p.2)) (Sum.inl (Sum.inl q.1, q.2)))).Linked
          (Sum.inl v) (Sum.inr l)) :
    (C.conjSwap p q hl).glueInto D φ h'
      = (C.glueInto D φ h).conjSwap (Sum.inl p.1, p.2) (Sum.inl q.1, q.2) hl' := by
  refine mk_eq_of_graph_eq ?_ ..
  have hv' : ((C.graph.sum D.graph).conj
      (Equiv.swap (Sum.inl (Sum.inl p.1, p.2)) (Sum.inl (Sum.inl q.1, q.2)))).GlueValid
        (Diagram.matching φ) := by
    rw [← sum_graph_conjSwap_left C D p q hl]
    exact h'.fst
  exact (Diagram.glue_congr (sum_graph_conjSwap_left C D p q hl) h'.fst hv').trans
    (Diagram.glue_conj_swap _ _ _ h.fst hv')

end left

section relations

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- Reversing the cyclic order at a vertex of the second diagram does not change whether a
gluing is admissible. -/
theorem glueAdmissible_swapSlots_right_iff (v : D.V) (i j : Fin 3) :
    C.GlueAdmissible (D.swapSlots v i j) φ ↔ C.GlueAdmissible D φ :=
  glueAdmissible_conjSwap_right_iff C D φ (v, i) (v, j) _
    (fun _ => Diagram.Linked.refl _ _) (fun _ => Diagram.Linked.refl _ _)

/-- Reversing the cyclic order at a vertex of the first diagram does not change whether a gluing
is admissible. -/
theorem glueAdmissible_swapSlots_left_iff (v : C.V) (i j : Fin 3) :
    (C.swapSlots v i j).GlueAdmissible D φ ↔ C.GlueAdmissible D φ :=
  glueAdmissible_conjSwap_left_iff C D φ (v, i) (v, j) _
    (fun _ => Diagram.Linked.refl _ _) (fun _ => Diagram.Linked.refl _ _)

/-- AS in the second diagram gives AS in the glued diagram. -/
theorem of_glueInto_swapSlots_right (v : D.V) {i j : Fin 3} (hij : i ≠ j)
    (h : C.GlueAdmissible D φ) (h' : C.GlueAdmissible (D.swapSlots v i j) φ) :
    TangleSpace.of k κ (C.glueInto (D.swapSlots v i j) φ h')
      = - TangleSpace.of k κ (C.glueInto D φ h) := by
  rw [← TangleSpace.of_swapSlots (C.glueInto D φ h) (Sum.inr v) hij]
  exact congrArg _ (glueInto_conjSwap_right C D φ (v, i) (v, j) _ h h' _)

/-- AS in the first diagram gives AS in the glued diagram. -/
theorem of_glueInto_swapSlots_left (v : C.V) {i j : Fin 3} (hij : i ≠ j)
    (h : C.GlueAdmissible D φ) (h' : (C.swapSlots v i j).GlueAdmissible D φ) :
    TangleSpace.of k κ ((C.swapSlots v i j).glueInto D φ h')
      = - TangleSpace.of k κ (C.glueInto D φ h) := by
  rw [← TangleSpace.of_swapSlots (C.glueInto D φ h) (Sum.inl v) hij]
  exact congrArg _ (glueInto_conjSwap_left C D φ (v, i) (v, j) _ h h' _)

/-- An edge of the second diagram between slots `0` of two vertices is kept by the gluing. -/
theorem glue_pair_right (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hv : (C.graph.sum D.graph).GlueValid (Diagram.matching φ)) :
    ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).pair (Sum.inl (Sum.inr v, 0))
      = Sum.inl (Sum.inr w, 0) := by
  apply Diagram.glue_pair_inl
  have := Diagram.sum_pair_inr C.graph D.graph (Sum.inl (v, 0))
  rw [hD] at this
  exact this

/-- An edge of the first diagram between slots `0` of two vertices is kept by the gluing. -/
theorem glue_pair_left (v w : C.V) (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hv : (C.graph.sum D.graph).GlueValid (Diagram.matching φ)) :
    ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).pair (Sum.inl (Sum.inl v, 0))
      = Sum.inl (Sum.inl w, 0) := by
  apply Diagram.glue_pair_inl
  have := Diagram.sum_pair_inl C.graph D.graph (Sum.inl (v, 0))
  rw [hC] at this
  exact this

/-- Passing to a term of an IHX relation in the second diagram does not change whether a gluing
is admissible. -/
theorem glueAdmissible_ihxSwap_right_iff (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    C.GlueAdmissible (D.ihxSwap v w j hD hj) φ ↔ C.GlueAdmissible D φ := by
  have h1 : ∀ hv, ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).Linked
      (Sum.inl (Sum.inr v)) (Sum.inl (Sum.inr w)) := by
    intro hv
    have := ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).linked_pair
      (Sum.inl (Sum.inr v, 0))
    rwa [glue_pair_right C D φ v w hD hv] at this
  exact glueAdmissible_conjSwap_right_iff C D φ (v, 2) (w, j) _ h1
    (fun hv => Diagram.Linked.conj_swap_ihx (glue_pair_right C D φ v w hD hv)
      (show (2 : Fin 3) ≠ 0 by decide) hj (h1 hv))

/-- Passing to a term of an IHX relation in the first diagram does not change whether a gluing
is admissible. -/
theorem glueAdmissible_ihxSwap_left_iff (v w : C.V) (j : Fin 3)
    (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (C.ihxSwap v w j hC hj).GlueAdmissible D φ ↔ C.GlueAdmissible D φ := by
  have h1 : ∀ hv, ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).Linked
      (Sum.inl (Sum.inl v)) (Sum.inl (Sum.inl w)) := by
    intro hv
    have := ((C.graph.sum D.graph).glue (Diagram.matching φ) hv).linked_pair
      (Sum.inl (Sum.inl v, 0))
    rwa [glue_pair_left C D φ v w hC hv] at this
  exact glueAdmissible_conjSwap_left_iff C D φ (v, 2) (w, j) _ h1
    (fun hv => Diagram.Linked.conj_swap_ihx (glue_pair_left C D φ v w hC hv)
      (show (2 : Fin 3) ≠ 0 by decide) hj (h1 hv))

/-- IHX in the second diagram gives IHX in the glued diagram. -/
theorem of_glueInto_ihx_right (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) (h : C.GlueAdmissible D φ)
    (h1 : C.GlueAdmissible (D.ihxSwap v w 1 hD (by decide)) φ)
    (h2 : C.GlueAdmissible (D.ihxSwap v w 2 hD (by decide)) φ) :
    TangleSpace.of k κ (C.glueInto D φ h)
      = TangleSpace.of k κ (C.glueInto (D.ihxSwap v w 1 hD (by decide)) φ h1)
        + TangleSpace.of k κ (C.glueInto (D.ihxSwap v w 2 hD (by decide)) φ h2) := by
  rw [TangleSpace.of_ihx (C.glueInto D φ h) (glue_pair_right C D φ v w hD h.fst)
    (fun e => hvw (Sum.inr_injective e))]
  congr 1
  · exact congrArg _ (glueInto_conjSwap_right C D φ (v, 2) (w, 1) _ h h1 _).symm
  · exact congrArg _ (glueInto_conjSwap_right C D φ (v, 2) (w, 2) _ h h2 _).symm

/-- IHX in the first diagram gives IHX in the glued diagram. -/
theorem of_glueInto_ihx_left (v w : C.V) (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) (h : C.GlueAdmissible D φ)
    (h1 : (C.ihxSwap v w 1 hC (by decide)).GlueAdmissible D φ)
    (h2 : (C.ihxSwap v w 2 hC (by decide)).GlueAdmissible D φ) :
    TangleSpace.of k κ (C.glueInto D φ h)
      = TangleSpace.of k κ ((C.ihxSwap v w 1 hC (by decide)).glueInto D φ h1)
        + TangleSpace.of k κ ((C.ihxSwap v w 2 hC (by decide)).glueInto D φ h2) := by
  rw [TangleSpace.of_ihx (C.glueInto D φ h) (glue_pair_left C D φ v w hC h.fst)
    (fun e => hvw (Sum.inl_injective e))]
  congr 1
  · exact congrArg _ (glueInto_conjSwap_left C D φ (v, 2) (w, 1) _ h h1 _).symm
  · exact congrArg _ (glueInto_conjSwap_left C D φ (v, 2) (w, 2) _ h h2 _).symm

end relations

section iso

variable {C C' : TangleDiagram Unit} {D E : TangleDiagram S}
  (f₁ : C.V ≃ C'.V) (g₁ : C.L ≃ C'.L)
  (hC : C'.graph = C.graph.map (Equiv.sumCongr (Equiv.prodCongr f₁ (Equiv.refl (Fin 3))) g₁))
  (f₂ : D.V ≃ E.V) (g₂ : D.L ≃ E.L)
  (hD : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f₂ (Equiv.refl (Fin 3))) g₂))
  (φ : C.L ↪ D.L) (φ' : C'.L ↪ E.L) (hφ : ∀ l, φ' (g₁ l) = g₂ (φ l))

include hC hD in
/-- Renaming the vertices and the legs of two diagrams renames those of their disjoint union. -/
theorem sum_graph_map :
    C'.graph.sum E.graph = (C.graph.sum D.graph).map
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumCongr f₁ f₂) (Equiv.refl (Fin 3)))
        (Equiv.sumCongr g₁ g₂)) := by
  rw [hC, hD, Diagram.sum_map]
  congr 1
  ext z
  rcases z with ⟨v | w, i⟩ | l | m <;> rfl

include hC hD hφ in
/-- Renaming the vertices and the legs of the two diagrams does not change whether a gluing is
admissible. -/
theorem glueAdmissible_iso_iff : C'.GlueAdmissible E φ' ↔ C.GlueAdmissible D φ :=
  Diagram.glue_map_sumCongr_iff (Equiv.sumCongr f₁ f₂) (Equiv.sumCongr g₁ g₂)
    (Diagram.matching_sumCongr g₁ g₂ φ φ' hφ) _ _ (sum_graph_map f₁ g₁ hC f₂ g₂ hD)

include hC hD hφ in
/-- Renaming the vertices and the legs of the two diagrams renames those of the glued diagram. -/
theorem glueInto_iso (κ : S → SiteKind)
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g₂))
    (h : C.GlueAdmissible D φ) (h' : C'.GlueAdmissible E φ') :
    Iso κ (C.glueInto D φ h) (C'.glueInto E φ' h') := by
  have hm := Diagram.matching_sumCongr g₁ g₂ φ φ' hφ
  refine ⟨Equiv.sumCongr f₁ f₂,
    (Equiv.sumCongr g₁ g₂).subtypeEquiv (Diagram.fixed_iff_of_comm _ hm), ?_, ?_⟩
  · have hΓ := sum_graph_map f₁ g₁ hC f₂ g₂ hD
    have hv' : ((C.graph.sum D.graph).map
        (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumCongr f₁ f₂) (Equiv.refl (Fin 3)))
          (Equiv.sumCongr g₁ g₂))).GlueValid (Diagram.matching φ') := by
      rw [← hΓ]
      exact h'.fst
    exact (Diagram.glue_congr hΓ h'.fst hv').trans
      (Diagram.glue_map_sumCongr _ _ hm _ h.fst hv')
  · intro s
    have key : ∀ l : List D.L,
        List.filterMap (fun l : E.L =>
            if hl : Diagram.matching φ' (Sum.inr l) = Sum.inr l then
              some (⟨Sum.inr l, hl⟩ : {x : C'.L ⊕ E.L // Diagram.matching φ' x = x})
            else none) (List.map g₂ l)
          = List.map ((Equiv.sumCongr g₁ g₂).subtypeEquiv (Diagram.fixed_iff_of_comm _ hm))
            (List.filterMap (fun l : D.L =>
              if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then
                some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // Diagram.matching φ x = x})
              else none) l) := by
      intro l
      rw [List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun x _ => ?_
      by_cases hx : Diagram.matching φ (Sum.inr x) = Sum.inr x
      · have hx' : Diagram.matching φ' (Sum.inr (g₂ x)) = Sum.inr (g₂ x) :=
          (Diagram.fixed_iff_of_comm (Equiv.sumCongr g₁ g₂) hm (Sum.inr x)).mp hx
        simp only [Function.comp_apply, dif_pos hx, dif_pos hx', Option.map_some]
        rfl
      · have hx' : ¬ Diagram.matching φ' (Sum.inr (g₂ x)) = Sum.inr (g₂ x) := fun h =>
          hx ((Diagram.fixed_iff_of_comm (Equiv.sumCongr g₁ g₂) hm (Sum.inr x)).mpr h)
        simp only [Function.comp_apply, dif_neg hx, dif_neg hx', Option.map_none]
    exact SiteKind.SameLegs.trans (SiteKind.SameLegs.filterMap (hlegs s) _)
      (SiteKind.SameLegs.of_eq _ (key _))

end iso

section diffOp

/-- Two conditional terms with equivalent conditions and equal values are equal. -/
theorem dite_zero_congr {α : Type*} [Zero α] {c c' : Prop} {_ : Decidable c} {_ : Decidable c'}
    (hc : c' ↔ c) {t : c → α} {t' : c' → α} (ht : ∀ h h', t' h' = t h) :
    dite c' t' (fun _ => 0) = dite c t (fun _ => 0) := by
  by_cases h : c
  · rw [dif_pos h, dif_pos (hc.mpr h)]
    exact ht h _
  · rw [dif_neg h, dif_neg (fun h' => h (hc.mp h'))]

/-- Two conditional terms with equivalent conditions and opposite values are opposite. -/
theorem dite_zero_neg {α : Type*} [SubtractionMonoid α] {c c' : Prop} {_ : Decidable c}
    {_ : Decidable c'} (hc : c' ↔ c) {t : c → α} {t' : c' → α} (ht : ∀ h h', t' h' = - t h) :
    dite c' t' (fun _ => 0) = - dite c t (fun _ => 0) := by
  by_cases h : c
  · rw [dif_pos h, dif_pos (hc.mpr h)]
    exact ht h _
  · rw [dif_neg h, dif_neg (fun h' => h (hc.mp h')), neg_zero]

/-- A conditional term is the sum of two others with equivalent conditions when the values
add up. -/
theorem dite_zero_add {α : Type*} [AddZeroClass α] {c c₁ c₂ : Prop} {_ : Decidable c}
    {_ : Decidable c₁} {_ : Decidable c₂} (h₁ : c₁ ↔ c) (h₂ : c₂ ↔ c) {t : c → α} {t₁ : c₁ → α}
    {t₂ : c₂ → α} (ht : ∀ h h1 h2, t h = t₁ h1 + t₂ h2) :
    dite c t (fun _ => 0) = dite c₁ t₁ (fun _ => 0) + dite c₂ t₂ (fun _ => 0) := by
  by_cases h : c
  · rw [dif_pos h, dif_pos (h₁.mpr h), dif_pos (h₂.mpr h)]
    exact ht h _ _
  · rw [dif_neg h, dif_neg (fun h' => h (h₁.mp h')), dif_neg (fun h' => h (h₂.mp h')), add_zero]

variable (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

/-- `∂_C` changes sign when the cyclic order at a vertex of the argument is reversed. -/
theorem diffOp_swapSlots_right (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    C.diffOp k κ s (D.swapSlots v i j) = - C.diffOp k κ s D := by
  unfold diffOp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_neg (and_congr Iff.rfl (glueAdmissible_swapSlots_right_iff C D φ v i j))
    fun h h' => of_glueInto_swapSlots_right C D φ k _ v hij h.2 h'.2

/-- `∂_C` changes sign when the cyclic order at a vertex of `C` is reversed. -/
theorem diffOp_swapSlots_left (v : C.V) {i j : Fin 3} (hij : i ≠ j) :
    (C.swapSlots v i j).diffOp k κ s D = - C.diffOp k κ s D := by
  unfold diffOp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_neg (and_congr Iff.rfl (glueAdmissible_swapSlots_left_iff C D φ v i j))
    fun h h' => of_glueInto_swapSlots_left C D φ k _ v hij h.2 h'.2

/-- `∂_C` respects the IHX relation in its argument. -/
theorem diffOp_ihx_right (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    C.diffOp k κ s D = C.diffOp k κ s (D.ihxSwap v w 1 hD (by decide))
      + C.diffOp k κ s (D.ihxSwap v w 2 hD (by decide)) := by
  unfold diffOp
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_add
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_right_iff C D φ v w 1 hD (by decide)))
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_right_iff C D φ v w 2 hD (by decide)))
    fun h h1 h2 => of_glueInto_ihx_right C D φ k _ v w hD hvw h.2 h1.2 h2.2

/-- `∂_C` respects the IHX relation in `C`. -/
theorem diffOp_ihx_left (v w : C.V) (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    C.diffOp k κ s D = (C.ihxSwap v w 1 hC (by decide)).diffOp k κ s D
      + (C.ihxSwap v w 2 hC (by decide)).diffOp k κ s D := by
  unfold diffOp
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_add
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_left_iff C D φ v w 1 hC (by decide)))
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_left_iff C D φ v w 2 hC (by decide)))
    fun h h1 h2 => of_glueInto_ihx_left C D φ k _ v w hC hvw h.2 h1.2 h2.2

/-- The identity renaming of the vertices and of the legs leaves a graph unchanged. -/
theorem _root_.Jacobi.Diagram.eq_map_sumCongr_refl {V L : Type*} (G : Diagram V L) :
    G = G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3)))
      (Equiv.refl L)) := by
  have h : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3))) (Equiv.refl L)
      = Equiv.refl (HalfEdge V L) := by
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  rw [h, Diagram.map_refl]

/-- `∂_C` takes the same value on identified diagrams. -/
theorem diffOp_iso_right {D E : TangleDiagram S} (hDE : Iso κ D E) :
    C.diffOp k κ s E = C.diffOp k κ s D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := hDE
  have hperm : ∀ t, (E.legs t).Perm ((D.legs t).map g) :=
    fun t => SiteKind.SameLegs.perm (hlegs t)
  unfold diffOp
  symm
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl C.L) g) _ _ fun φ => ?_
  have hφ : ∀ l, (Equiv.embeddingCongr (Equiv.refl C.L) g φ) ((Equiv.refl C.L) l) = g (φ l) :=
    fun l => rfl
  have hleg : (∀ l, (Equiv.embeddingCongr (Equiv.refl C.L) g φ) l ∈ E.legs s) ↔
      ∀ l, φ l ∈ D.legs s := by
    refine forall_congr' fun l => ?_
    rw [List.Perm.mem_iff (hperm s)]
    exact List.mem_map_of_injective g.injective
  exact (dite_zero_congr
    (and_congr hleg (glueAdmissible_iso_iff (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) f g hgraph φ _ hφ)).symm
    fun h h' => (TangleSpace.of_iso (glueInto_iso (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) f g hgraph φ _ hφ κ hlegs h'.2 h.2)).symm)

/-- `∂_C` is the same for identified diagrams `C`. -/
theorem diffOp_iso_left {C C' : TangleDiagram Unit}
    (hCC' : Iso (fun _ : Unit => SiteKind.asterisk) C C') (D : TangleDiagram S) :
    C'.diffOp k κ s D = C.diffOp k κ s D := by
  obtain ⟨f, g, hgraph, -⟩ := hCC'
  unfold diffOp
  symm
  refine Fintype.sum_equiv (Equiv.embeddingCongr g (Equiv.refl D.L)) _ _ fun φ => ?_
  have hφ : ∀ l, (Equiv.embeddingCongr g (Equiv.refl D.L) φ) (g l) = (Equiv.refl D.L) (φ l) := by
    intro l
    change φ (g.symm (g l)) = φ l
    rw [g.symm_apply_apply]
  have hleg : (∀ l', (Equiv.embeddingCongr g (Equiv.refl D.L) φ) l' ∈ D.legs s) ↔
      ∀ l, φ l ∈ D.legs s := by
    rw [← g.forall_congr_right]
    refine forall_congr' fun l => ?_
    rw [hφ]
    rfl
  have hsame : ∀ t, (κ t).SameLegs (D.legs t) ((D.legs t).map (Equiv.refl D.L)) :=
    fun t => SiteKind.SameLegs.of_eq _ (by simp)
  exact (dite_zero_congr
    (and_congr hleg (glueAdmissible_iso_iff f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ _ hφ)).symm
    fun h h' => (TangleSpace.of_iso (glueInto_iso f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ _ hφ κ hsame h'.2 h.2)).symm)

end diffOp

end TangleDiagram

end Jacobi

/-! ### Counting legs and vertices of glued diagrams -/

namespace Jacobi

/-- The number of entries that a partial map defined by a decidable condition keeps. -/
theorem _root_.List.length_filterMap_dite {α β : Type*} (p : α → Prop) [DecidablePred p]
    (g : ∀ a, p a → β) (l : List α) :
    (l.filterMap fun a => if h : p a then some (g a h) else none).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · rw [List.filterMap_cons_some (by rw [dif_pos h]), List.length_cons, ih,
        List.countP_cons_of_pos (by simpa using h)]
    · rw [List.filterMap_cons_none (by rw [dif_neg h]), ih,
        List.countP_cons_of_neg (by simpa using h)]

/-- An injective map into the entries of a list without repetitions hits as many entries as its
domain has elements. -/
theorem _root_.List.countP_exists_eq_card {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α ↪ β) (l : List β) (hl : l.Nodup) (h : ∀ a, φ a ∈ l)
    [DecidablePred fun y => ∃ a, φ a = y] :
    l.countP (fun y => ∃ a, φ a = y) = Fintype.card α := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  have : (l.filter fun y => decide (∃ a, φ a = y)).toFinset = Finset.univ.map φ := by
    ext y
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun hy => hy.2, fun ⟨a, ha⟩ => ⟨ha ▸ h a, a, ha⟩⟩
  rw [this, Finset.card_map, Finset.card_univ]

namespace TangleDiagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)

/-- The glued diagram has the trivalent vertices of both diagrams. -/
theorem card_V_glueInto (h : C.GlueAdmissible D φ) :
    Fintype.card (C.glueInto D φ h).V = Fintype.card C.V + Fintype.card D.V :=
  Fintype.card_sum

/-- The legs of the glued diagram are the legs of the second diagram that are not glued. -/
theorem card_L_glueInto (h : C.GlueAdmissible D φ) :
    Fintype.card (C.glueInto D φ h).L + Fintype.card C.L = Fintype.card D.L := by
  classical
  have e : (C.glueInto D φ h).L ≃ {y : D.L // ¬ ∃ l, φ l = y} :=
    { toFun := fun x => ⟨(Sum.elim (fun l => φ l) id x.1), by
        obtain ⟨y, hy, hy'⟩ := (Diagram.matching_eq_self_iff φ x.1).mp x.2
        rw [hy]
        exact hy'⟩
      invFun := fun y => ⟨Sum.inr y.1, Diagram.matching_inr_of_not_exists φ y.2⟩
      left_inv := fun x => by
        obtain ⟨y, hy, hy'⟩ := (Diagram.matching_eq_self_iff φ x.1).mp x.2
        apply Subtype.ext
        change Sum.inr (Sum.elim (fun l => φ l) id x.1) = x.1
        rw [hy]
        rfl
      right_inv := fun y => rfl }
  have e' : C.L ≃ {y : D.L // ∃ l, φ l = y} :=
    Equiv.ofBijective (fun l => ⟨φ l, l, rfl⟩)
      ⟨fun a b hab => φ.injective (congrArg Subtype.val hab), fun y => by
        obtain ⟨l, hl⟩ := y.2
        exact ⟨l, Subtype.ext hl⟩⟩
  rw [Fintype.card_congr e, Fintype.card_congr e', Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun y : D.L => ∃ l, φ l = y)
  omega

/-- Gluing all legs of `C` to legs of `D` at the site `s` removes as many legs from that site as
`C` has legs. -/
theorem numLegs_glueInto (s : S) (hφ : ∀ l, φ l ∈ D.legs s) (h : C.GlueAdmissible D φ) :
    (C.glueInto D φ h).numLegs s + Fintype.card C.L = D.numLegs s := by
  classical
  have h1 : (C.glueInto D φ h).numLegs s
      = (D.legs s).countP (fun l => Diagram.matching φ (Sum.inr l) = Sum.inr l) :=
    List.length_filterMap_dite _ _ _
  have h2 : (D.legs s).countP (fun l => Diagram.matching φ (Sum.inr l) = Sum.inr l)
      = (D.legs s).countP (fun l => decide ¬ (decide (∃ c, φ c = l) = true)) := by
    refine List.countP_congr fun l _ => ?_
    have := Diagram.matching_eq_self_iff φ (Sum.inr l)
    simp only [Sum.inr.injEq, exists_eq_left'] at this
    simpa using this
  have h3 := List.length_eq_countP_add_countP (fun l => decide (∃ c, φ c = l)) (l := D.legs s)
  have h4 := List.countP_exists_eq_card φ (D.legs s) (D.legs_nodup s) hφ
  rw [h1, h2, numLegs]
  omega

/-- Merging a leg into another one does not change the number of legs at a site that does not
hold the merged leg. -/
theorem numLegs_fuse_of_notMem (p q : D.L) (hpq : p ≠ q) (s : S) (hq : q ∉ D.legs s) :
    (D.fuse p q hpq).numLegs s = D.numLegs s := by
  change ((D.legs s).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
    else none).length = (D.legs s).length
  rw [List.length_filterMap_dite, List.countP_eq_length]
  intro l hl
  simpa using fun h : l = q => hq (h ▸ hl)

variable (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

/-- The operator of a diagram with more legs than the argument has at the site vanishes. -/
theorem diffOp_eq_zero_of_numLegs_lt (h : D.numLegs s < Fintype.card C.L) :
    C.diffOp k κ s D = 0 := by
  classical
  unfold diffOp
  refine Finset.sum_eq_zero fun φ _ => dif_neg fun hφ => ?_
  have h1 := List.countP_exists_eq_card φ (D.legs s) (D.legs_nodup s) hφ.1
  have h2 := List.countP_le_length (p := fun y => decide (∃ a, φ a = y)) (l := D.legs s)
  rw [numLegs] at h
  omega

section empty

variable [IsEmpty C.L]

/-- Nothing is glued when the first diagram has no legs: no leg of the second is moved. -/
theorem matching_inr_of_isEmpty (l : D.L) :
    Diagram.matching φ (Sum.inr l) = Sum.inr l :=
  Diagram.matching_inr_of_not_exists φ fun ⟨c, _⟩ => isEmptyElim c

/-- Nothing is glued when the first diagram has no legs: no half-edge is moved. -/
theorem legMap_matching_of_isEmpty (x : HalfEdge (C.V ⊕ D.V) (C.L ⊕ D.L)) :
    Diagram.legMap (Diagram.matching φ) x = x := by
  rcases x with a | c | l
  · rfl
  · exact isEmptyElim c
  · exact congrArg Sum.inr (matching_inr_of_isEmpty C D φ l)

/-- The legs of `D` as the legs of the diagram obtained by gluing a diagram without legs. -/
def legEquivOfIsEmpty : D.L ≃ {x : C.L ⊕ D.L // Diagram.matching φ x = x} where
  toFun l := ⟨Sum.inr l, matching_inr_of_isEmpty C D φ l⟩
  invFun x := Sum.elim (fun c => isEmptyElim c) id x.1
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨c | l, hx⟩ := x
    · exact (IsEmpty.false c).elim
    · rfl

variable [IsEmpty C.V]

/-- With an empty diagram glued in, the edges are those of `D`. -/
theorem glue_pair_of_isEmpty (x : HalfEdge D.V D.L) :
    ((C.graph.sum D.graph).glue (Diagram.matching φ) (glueValid_matching C D φ)).pair
        (halfEdgeEquiv (Equiv.emptySum C.V D.V).symm (legEquivOfIsEmpty C D φ) x)
      = halfEdgeEquiv (Equiv.emptySum C.V D.V).symm (legEquivOfIsEmpty C D φ)
        (D.graph.pair x) := by
  apply Diagram.glueIncl_injective (Diagram.matching φ)
  rw [Diagram.glueIncl_glue_pair, Diagram.glueEnd,
    Diagram.chase_of_fixed _ _ _ (legMap_matching_of_isEmpty C D φ _)]
  have e : ∀ y : HalfEdge D.V D.L,
      Diagram.glueIncl (Diagram.matching φ)
        (halfEdgeEquiv (Equiv.emptySum C.V D.V).symm (legEquivOfIsEmpty C D φ) y)
      = Diagram.sumEquiv C.V D.V C.L D.L (Sum.inr y) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [e, e, Diagram.sum_pair_inr]

/-- A diagram without vertices and legs can be glued into every diagram. -/
theorem glueAdmissible_of_isEmpty : C.GlueAdmissible D φ := by
  refine ⟨glueValid_matching C D φ, fun l => legMap_matching_of_isEmpty C D φ _, ?_⟩
  rintro (c | v)
  · exact isEmptyElim c
  · obtain ⟨l, hl⟩ := D.linked_leg v
    refine ⟨legEquivOfIsEmpty C D φ l, ?_⟩
    exact Diagram.Linked.map _ (glue_pair_of_isEmpty C D φ)
      (fun x y hxy => Diagram.Linked.of_eq (by
        rw [halfEdgeEquiv, Diagram.vertexOf_sumCongr, Diagram.vertexOf_sumCongr, hxy]))
      hl (Sum.inl (v, 0)) (Sum.inr l) rfl rfl

/-- Gluing a diagram without vertices and legs into a diagram gives the diagram back. -/
theorem iso_glueInto_of_isEmpty (h : C.GlueAdmissible D φ) :
    Iso κ D (C.glueInto D φ h) := by
  refine Iso.of_pair (Equiv.emptySum C.V D.V).symm (legEquivOfIsEmpty C D φ)
    (glue_pair_of_isEmpty C D φ) (fun t => SiteKind.SameLegs.of_eq _ ?_)
  change (D.legs t).filterMap _ = _
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun l _ => ?_
  rw [dif_pos (matching_inr_of_isEmpty C D φ l)]
  rfl

/-- The operator of a diagram without vertices and legs is the identity. -/
theorem diffOp_of_isEmpty : C.diffOp k κ s D = TangleSpace.of k κ D := by
  classical
  unfold diffOp
  have φ₀ : C.L ↪ D.L := ⟨fun c => isEmptyElim c, fun c => isEmptyElim c⟩
  rw [Fintype.sum_eq_single φ₀
      (fun φ hφ => absurd (DFunLike.ext _ _ fun c => isEmptyElim c) hφ),
    dif_pos ⟨fun c => isEmptyElim c, glueAdmissible_of_isEmpty C D φ₀⟩]
  exact TangleSpace.of_iso (iso_glueInto_of_isEmpty C D φ₀ κ _)

end empty

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (s : S)

/-- The span of the classes of the diagrams with at most `n` legs at the site `s`. -/
noncomputable def legsLE (n : ℕ) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.numLegs s ≤ n ∧ x = of k κ D}

/-- The class of a diagram with at most `n` legs at the site `s`. -/
theorem of_mem_legsLE (D : TangleDiagram S) {n : ℕ} (h : D.numLegs s ≤ n) :
    of k κ D ∈ legsLE k κ s n :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- The spans of the diagrams with at most `n` legs at the site grow with `n`. -/
theorem legsLE_mono : Monotone (legsLE k κ s) := fun _ _ hmn =>
  Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨D, hD.trans hmn, hx⟩

/-- Every element of the space of diagrams is a combination of diagrams with a bounded number of
legs at the site `s`. -/
theorem exists_mem_legsLE (x : TangleSpace k κ) : ∃ n, x ∈ legsLE k κ s n := by
  have hx : x ∈ Submodule.span k (Set.range (of k κ)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => ∃ n, x ∈ legsLE k κ s n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, rfl⟩
    exact ⟨D.numLegs s, of_mem_legsLE k κ s D le_rfl⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, Submodule.add_mem _ (legsLE_mono k κ s (le_max_left m n) hm)
      (legsLE_mono k κ s (le_max_right m n) hn)⟩
  · rintro r x _ ⟨n, hn⟩
    exact ⟨n, Submodule.smul_mem _ r hn⟩

end TangleSpace

namespace TangleDiagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)
  (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

/-- The operator of a diagram `C` lowers the number of legs at the site by the number of legs
of `C`. -/
theorem diffOp_mem_legsLE {n : ℕ} (h : D.numLegs s ≤ n + Fintype.card C.L) :
    C.diffOp k κ s D ∈ TangleSpace.legsLE k κ s n := by
  classical
  unfold diffOp
  refine Submodule.sum_mem _ fun φ _ => ?_
  split_ifs with hφ
  · refine TangleSpace.of_mem_legsLE k κ s _ ?_
    have := numLegs_glueInto C D φ s hφ.1 hφ.2
    omega
  · exact Submodule.zero_mem _

/-- The operator of a diagram with as many trivalent vertices as legs preserves the degree. -/
theorem diffOp_mem_degreePart (hC : Fintype.card C.V = Fintype.card C.L) :
    C.diffOp k κ s D ∈ TangleSpace.degreePart k κ D.degree := by
  classical
  unfold diffOp
  refine Submodule.sum_mem _ fun φ _ => ?_
  split_ifs with hφ
  · have h1 := card_V_glueInto C D φ hφ.2
    have h2 := card_L_glueInto C D φ hφ.2
    have h3 : (C.glueInto D φ hφ.2).degree = D.degree := by
      rw [degree, degree, h1]
      omega
    rw [← h3]
    exact TangleSpace.of_mem_degreePart k κ _
  · exact Submodule.zero_mem _

end TangleDiagram

/-- The span of the classes of the open diagrams with `d` trivalent vertices and `d` legs, such
as the products of wheels with `d` spokes in all. -/
noncomputable def OpenSpace.balancedPart (k : Type*) [CommRing k] (d : ℕ) :
    Submodule k (OpenSpace k) :=
  Submodule.span k {x | ∃ C : TangleDiagram Unit,
    Fintype.card C.V = d ∧ Fintype.card C.L = d ∧ x = TangleSpace.of k _ C}

/-- The numbers of trivalent vertices and of legs add under the disjoint union, and the empty
diagram has none. -/
instance OpenSpace.balancedPart.instGradedMonoid (k : Type*) [CommRing k] [Invertible (2 : k)] :
    SetLike.GradedMonoid (OpenSpace.balancedPart k) where
  one_mem := Submodule.subset_span ⟨TangleDiagram.empty Unit, rfl, rfl, rfl⟩
  mul_mem := fun i j a b ha hb => by
    have h := Submodule.mul_mem_mul ha hb
    rw [OpenSpace.balancedPart, OpenSpace.balancedPart, Submodule.span_mul_span] at h
    refine (Submodule.span_le.mpr ?_) h
    rintro _ ⟨_, ⟨C, hCV, hCL, rfl⟩, _, ⟨D, hDV, hDL, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨TangleDiagram.unionAt () C D, ?_, ?_, ?_⟩
    · change Fintype.card (C.V ⊕ D.V) = i + j
      rw [Fintype.card_sum, hCV, hDV]
    · change Fintype.card (C.L ⊕ D.L) = i + j
      rw [Fintype.card_sum, hCL, hDL]
    · exact OpenSpace.of_mul_of k C D

/-- A linear map carries the span of the diagrams with `d` trivalent vertices and `d` legs into a
submodule as soon as it does so on the diagrams. -/
theorem OpenSpace.balancedPart_le_comap {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M]
    [Module k M] (f : OpenSpace k →ₗ[k] M) (P : Submodule k M) (d : ℕ)
    (h : ∀ C : TangleDiagram Unit, Fintype.card C.V = d → Fintype.card C.L = d →
      f (TangleSpace.of k _ C) ∈ P) :
    OpenSpace.balancedPart k d ≤ P.comap f :=
  Submodule.span_le.mpr (by rintro _ ⟨C, hV, hL, rfl⟩; exact h C hV hL)

end Jacobi

namespace GradedCompletion

open PowerSeries

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  {𝒜 ℬ : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- If all terms of `x` lie in the pieces of a second multiplicative family, so do the terms of
`exp x`. -/
theorem component_exp_mem (x : GradedCompletion 𝒜) (hx : ∀ d, component 𝒜 d x ∈ ℬ d)
    (d : ℕ) : component 𝒜 d (exp x) ∈ ℬ d :=
  (exp (⟨(x : PowerSeries A), hx⟩ : GradedCompletion ℬ)).2 d

/-- A family of submodules with its pieces of odd degree replaced by zero. -/
noncomputable def evenPart (𝒜 : ℕ → Submodule R A) (d : ℕ) : Submodule R A :=
  if Even d then 𝒜 d else ⊥

/-- If a family of submodules is multiplicative, so is the family with the pieces of odd degree
replaced by zero. -/
instance evenPart.instGradedMonoid (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (evenPart 𝒜) where
  one_mem := by
    rw [evenPart, if_pos (by decide)]
    exact SetLike.GradedOne.one_mem
  mul_mem := fun i j a b ha hb => by
    rw [evenPart] at ha hb ⊢
    by_cases hi : Even i
    · by_cases hj : Even j
      · rw [if_pos hi] at ha
        rw [if_pos hj] at hb
        rw [if_pos (hi.add hj)]
        exact SetLike.GradedMul.mul_mem ha hb
      · rw [if_neg hj, Submodule.mem_bot] at hb
        rw [hb, mul_zero]
        exact Submodule.zero_mem _
    · rw [if_neg hi, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact Submodule.zero_mem _

/-- The exponential of a series without terms of odd degree has no terms of odd degree. -/
theorem component_exp_eq_zero_of_odd (x : GradedCompletion 𝒜)
    (hx : ∀ d, Odd d → component 𝒜 d x = 0) {d : ℕ} (hd : Odd d) :
    component 𝒜 d (exp x) = 0 := by
  have h := component_exp_mem (ℬ := evenPart 𝒜) x (fun d => by
    rw [evenPart]
    split_ifs with h
    · exact component_mem d x
    · rw [hx d (Nat.not_even_iff_odd.mp h)]
      exact Submodule.zero_mem _) d
  rwa [evenPart, if_neg (Nat.not_even_iff_odd.mpr hd), Submodule.mem_bot] at h

end GradedCompletion

/-- A linear map that is the identity up to terms lower in an exhaustive increasing filtration
is bijective. -/
theorem LinearMap.bijective_of_sub_mem_filtration {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (F : ℕ → Submodule R M) (hF : ∀ x, ∃ n, x ∈ F n)
    (h0 : ∀ x ∈ F 0, f x = x) (hs : ∀ n, ∀ x ∈ F (n + 1), f x - x ∈ F n) :
    Function.Bijective f := by
  have hinj : ∀ n, ∀ x ∈ F n, f x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => exact fun x hx hfx => (h0 x hx).symm.trans hfx
    | succ n ih =>
      intro x hx hfx
      have h := hs n x hx
      rw [hfx, zero_sub] at h
      exact ih x (by simpa using Submodule.neg_mem _ h) hfx
  have hsurj : ∀ n, ∀ y ∈ F n, ∃ x, f x = y := by
    intro n
    induction n with
    | zero => exact fun y hy => ⟨y, h0 y hy⟩
    | succ n ih =>
      intro y hy
      obtain ⟨x', hx'⟩ := ih _ (hs n y hy)
      exact ⟨y - x', by rw [map_sub, hx', sub_sub_cancel]⟩
  refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := hF x
    exact hinj n x hn hx
  · obtain ⟨n, hn⟩ := hF y
    exact hsurj n y hn

