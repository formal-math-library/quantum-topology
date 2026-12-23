import Canon.Lemmas.Jacobi.InsertAt
import Mathlib.GroupTheory.Perm.Sign

/-!
# Insertion at a vertex of a connected diagram

For an element `u` of the space of diagrams with three legs on which the permutations of the legs
act by their sign, the insertion of `u` at a trivalent vertex of a connected diagram does not
depend on the vertex, and the insertion at the first vertex respects renaming, AS and IHX of the
ambient diagram. These are the facts needed to let `u` act on the spaces of diagrams.

A connected diagram with three legs has every leg on a trivalent vertex; inserting it at a vertex
of a connected diagram gives a connected diagram. Hence the insertion of an element of the
connected part of the space of diagrams with three legs at a vertex of a connected diagram lies
in the connected part.
-/

noncomputable section

namespace Jacobi

open Equiv

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {L : Type*} [DecidableEq L]
  {u : Space R (Fin 3)}

omit [Invertible (2 : R)] in
/-- An element on which the permutations of the three legs act by their sign changes sign under
each transposition of two legs. -/
theorem relabelLegs_swap_eq_neg
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u) (i j : Fin 3)
    (hij : i ≠ j) : Space.relabelLegs R (swap i j) u = - u := by
  rw [hσ, Perm.sign_swap hij, Units.neg_smul, one_smul]

/-- The insertion of an antisymmetric element in a connected diagram does not depend on the
trivalent vertex. -/
theorem Diagram.insertAt_eq_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u)
    (D : Diagram V L) (hD : D.Connected) (v w : V) :
    D.insertAt R v u = D.insertAt R w u :=
  Diagram.insertAt_eq_of_linked u (relabelLegs_swap_eq_neg hσ) D (hD.2 _ _)

/-- On a connected diagram the insertion at the first vertex is the insertion at any vertex. -/
theorem vertexInsert_eq
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u)
    (n : ℕ) (D : Diagram (Fin n) L) (hD : D.Connected) (v : Fin n) :
    vertexInsert R u n D = D.insertAt R v u := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    rw [vertexInsert, if_pos hD]
    exact Diagram.insertAt_eq_of_connected hσ D hD 0 v

/-- The insertion at the first vertex respects renaming of the vertices. -/
theorem vertexInsert_relabel
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u)
    (n : ℕ) (D : Diagram (Fin n) L) (e : Perm (Fin n)) :
    vertexInsert R u n (D.relabel e) = vertexInsert R u n D := by
  cases n with
  | zero => rfl
  | succ m =>
    by_cases hD : D.Connected
    · rw [vertexInsert_eq hσ _ _ (hD.relabel e) (e 0), vertexInsert_eq hσ _ _ hD 0,
        Diagram.insertAt_relabel]
    · rw [vertexInsert, vertexInsert, if_neg hD,
        if_neg (fun h => hD ((Diagram.connected_relabel_iff e).mp h))]

/-- The insertion at the first vertex respects AS. -/
theorem vertexInsert_swap_slots
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u)
    (n : ℕ) (D : Diagram (Fin n) L) (v : Fin n) (i j : Fin 3) (hij : i ≠ j) :
    vertexInsert R u n (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      - vertexInsert R u n D := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    by_cases hD : D.Connected
    · rw [vertexInsert_eq hσ _ _ (hD.conj_swap_slots v i j) 0, vertexInsert_eq hσ _ _ hD 0,
        Diagram.insertAt_conj_swap_slots u (relabelLegs_swap_eq_neg hσ) D 0 v hij]
    · rw [vertexInsert, vertexInsert, if_neg hD,
        if_neg (fun h => hD ((Diagram.connected_conj_swap_slots_iff v i j).mp h)), neg_zero]

/-- The insertion at the first vertex respects IHX. -/
theorem vertexInsert_ihx
    (hσ : ∀ σ : Perm (Fin 3), Space.relabelLegs R σ u = Perm.sign σ • u)
    (n : ℕ) (D : Diagram (Fin n) L) (v w : Fin n) (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    vertexInsert R u n D =
      vertexInsert R u n (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        vertexInsert R u n (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    by_cases hD : D.Connected
    · rw [vertexInsert_eq hσ _ _ hD 0,
        vertexInsert_eq hσ _ _ (hD.conj_swap_ihx h (by decide) (by decide)) 0,
        vertexInsert_eq hσ _ _ (hD.conj_swap_ihx h (by decide) (by decide)) 0]
      exact Diagram.insertAt_ihx u (relabelLegs_swap_eq_neg hσ) D hvw h 0
    · rw [vertexInsert, vertexInsert, vertexInsert, if_neg hD,
        if_neg (fun h' => hD ((Diagram.connected_conj_swap_ihx_iff h (by decide)
          (by decide)).mp h')),
        if_neg (fun h' => hD ((Diagram.connected_conj_swap_ihx_iff h (by decide)
          (by decide)).mp h')), add_zero]

end Jacobi

namespace Jacobi

open Equiv

namespace Diagram

variable {V W L : Type*}

/-- In a connected diagram with three legs no edge joins two legs: every leg is on a trivalent
vertex. -/
theorem Connected.legsOnVertices {E : Diagram W (Fin 3)} (hE : E.Connected) :
    E.LegsOnVertices := by
  intro l
  rcases hp : E.pair (Sum.inr l) with p | l'
  · exact ⟨p, rfl⟩
  · exfalso
    -- the two legs `l`, `l'` form a component
    have hp' : E.pair (Sum.inr l') = Sum.inr l := by rw [← hp, E.pair_pair]
    have hne : l' ≠ l := fun h => E.pair_ne (Sum.inr l) (by rw [hp, h])
    have key : ∀ a b : W ⊕ Fin 3, E.Linked a b → (a = Sum.inr l ∨ a = Sum.inr l') →
        (b = Sum.inr l ∨ b = Sum.inr l') := by
      intro a b hab
      induction hab with
      | refl => exact id
      | tail _ hbc ih =>
        intro ha
        obtain ⟨x, hx, hx'⟩ := hbc
        rcases ih ha with h | h
        · rw [h] at hx
          have : x = Sum.inr l := by
            rcases x with ⟨w, i⟩ | m
            · simp [vertexOf] at hx
            · simpa [vertexOf] using hx
          rw [this, hp] at hx'
          exact Or.inr hx'.symm
        · rw [h] at hx
          have : x = Sum.inr l' := by
            rcases x with ⟨w, i⟩ | m
            · simp [vertexOf] at hx
            · simpa [vertexOf] using hx
          rw [this, hp'] at hx'
          exact Or.inl hx'.symm
    -- but there is a third leg
    obtain ⟨m, hm, hm'⟩ : ∃ m : Fin 3, m ≠ l ∧ m ≠ l' :=
      (by decide : ∀ a b : Fin 3, ∃ m : Fin 3, m ≠ a ∧ m ≠ b) l l'
    rcases key _ _ (hE.2 (Sum.inr l) (Sum.inr m)) (Or.inl rfl) with h | h
    · exact hm (by simpa using h)
    · exact hm' (by simpa using h)

variable [DecidableEq V]

/-- Inserting a connected diagram at a vertex of a connected diagram gives a connected
diagram. -/
theorem Connected.replaceVertex {D : Diagram V L} (hD : D.Connected) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.Connected) : (D.replaceVertex v E hE.legsOnVertices).Connected := by
  have hL := hE.legsOnVertices
  obtain ⟨⟨w0, i0⟩, h0⟩ := hL 0
  set x0 : HalfEdge (W ⊕ {u : V // u ≠ v}) L := Sum.inl (Sum.inl w0, i0) with hx0
  set B := D.replaceVertex v E hL with hB
  -- the map of the half-edges of `E`
  let φ : HalfEdge W (Fin 3) → HalfEdge (W ⊕ {u : V // u ≠ v}) L := fun x =>
    match x with
    | Sum.inl (w, i) => Sum.inl (Sum.inl w, i)
    | Sum.inr l => replaceVertexEnd v E x0 (D.pair (Sum.inl (v, l)))
  have hφ : ∀ x, B.pair (φ x) = φ (E.pair x) := by
    rintro (⟨w, i⟩ | l)
    · rcases hp : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
      · exact replaceVertex_pair_of_vertex D v hL hp
      · have h1 : replaceVertexEnd (L := L) v E x0 (Sum.inl (v, l)) = Sum.inl (Sum.inl w, i) :=
          replaceVertexEnd_self _ _ _ ((E.pair_eq_iff).mp hp).symm
        change B.pair (Sum.inl (Sum.inl w, i)) = replaceVertexEnd v E x0 (D.pair (Sum.inl (v, l)))
        rw [← h1, hB, replaceVertex_pair_replaceVertexEnd D v hL x0 x0]
    · obtain ⟨⟨w, i⟩, hp⟩ := hL l
      change B.pair (replaceVertexEnd v E x0 (D.pair (Sum.inl (v, l)))) = φ (E.pair (Sum.inr l))
      rw [hB, replaceVertex_pair_replaceVertexEnd D v hL x0 x0, D.pair_pair, hp,
        replaceVertexEnd_self _ _ _ hp]
  -- the vertices of `E` are linked in `B`
  have hW : ∀ w w' : W, B.Linked (Sum.inl (Sum.inl w)) (Sum.inl (Sum.inl w')) := by
    intro w w'
    exact Linked.map φ hφ (fun x y hxy => by
      rcases x with ⟨w1, i1⟩ | l1 <;> rcases y with ⟨w2, i2⟩ | l2
      · have : w1 = w2 := by simpa [vertexOf] using hxy
        subst this; exact Linked.refl _ _
      · simp [vertexOf] at hxy
      · simp [vertexOf] at hxy
      · have : l1 = l2 := by simpa [vertexOf] using hxy
        subst this; exact Linked.refl _ _)
      (hE.2 (Sum.inl w) (Sum.inl w')) (Sum.inl (w, 0)) (Sum.inl (w', 0)) rfl rfl
  -- the ends of the half-edges of `D` are linked in `B`
  have hV : ∀ y y' : HalfEdge V L, B.Linked (vertexOf (replaceVertexEnd v E x0 y))
      (vertexOf (replaceVertexEnd v E x0 y')) := by
    intro y y'
    refine Linked.map (replaceVertexEnd v E x0)
      (fun z => replaceVertex_pair_replaceVertexEnd D v hL x0 x0 z) (fun x y hxy => ?_)
      (hD.2 (vertexOf y) (vertexOf y')) y y' rfl rfl
    rcases x with ⟨u1, k1⟩ | m1 <;> rcases y with ⟨u2, k2⟩ | m2
    · have hu : u1 = u2 := by simpa [vertexOf] using hxy
      subst hu
      by_cases hu : u1 = v
      · subst hu
        obtain ⟨⟨w1, j1⟩, hp1⟩ := hL k1
        obtain ⟨⟨w2, j2⟩, hp2⟩ := hL k2
        rw [replaceVertexEnd_self _ _ _ hp1, replaceVertexEnd_self _ _ _ hp2]
        exact hW w1 w2
      · rw [replaceVertexEnd_of_ne _ _ _ hu, replaceVertexEnd_of_ne _ _ _ hu]
        exact Linked.refl _ _
    · simp [vertexOf] at hxy
    · simp [vertexOf] at hxy
    · have : m1 = m2 := by simpa [vertexOf] using hxy
      subst this; exact Linked.refl _ _
  -- every vertex is linked to the vertex of `E` carrying the leg `0`
  have hall : ∀ a : (W ⊕ {u : V // u ≠ v}) ⊕ L, B.Linked (Sum.inl (Sum.inl w0)) a := by
    have hbase : vertexOf (replaceVertexEnd (L := L) v E x0 (Sum.inl (v, 0))) = Sum.inl (Sum.inl w0) := by
      rw [replaceVertexEnd_self _ _ _ h0]; rfl
    rintro ((w | u) | m)
    · exact hW w0 w
    · have := hV (Sum.inl (v, 0)) (Sum.inl (u.1, 0))
      rwa [hbase, replaceVertexEnd_of_ne _ _ _ u.2] at this
    · have := hV (Sum.inl (v, 0)) (Sum.inr m)
      rwa [hbase] at this
  exact ⟨⟨Sum.inl (Sum.inl w0)⟩, fun a b => (hall a).symm.trans (hall b)⟩

/-- The ends of the half-edges after a renaming of the legs of the ambient diagram. -/
theorem replaceVertexEnd_legEquiv {M : Type*} (e : L ≃ M) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) M)
    (x' : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    replaceVertexEnd v E x (legEquiv V e y) = legEquiv _ e (replaceVertexEnd v E x' y) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases hu : u = v
    · subst hu
      obtain ⟨⟨w, i0⟩, hk⟩ := hE k
      change replaceVertexEnd u E x (Sum.inl (u, k)) = _
      rw [replaceVertexEnd_self _ _ _ hk, replaceVertexEnd_self _ _ _ hk]
      rfl
    · change replaceVertexEnd v E x (Sum.inl (u, k)) = _
      rw [replaceVertexEnd_of_ne _ _ _ hu, replaceVertexEnd_of_ne _ _ _ hu]
      rfl
  · rfl

/-- Insertion commutes with renaming the legs of the ambient diagram. -/
theorem replaceVertex_relabelLegs {M : Type*} (D : Diagram V L) (e : L ≃ M) (v : V)
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices) :
    (D.relabelLegs e).replaceVertex v E hE = (D.replaceVertex v E hE).relabelLegs e := by
  symm
  refine eq_replaceVertex _ v hE _ (fun x y => ?_) (fun w k w' k' h => ?_)
  · obtain ⟨y, rfl⟩ := (legEquiv V e).surjective y
    obtain ⟨x', rfl⟩ := (legEquiv (W ⊕ {u : V // u ≠ v}) e).surjective x
    rw [replaceVertexEnd_legEquiv e v hE _ x', Diagram.relabelLegs, map_pair_apply,
      replaceVertex_pair_replaceVertexEnd D v hE x' x', Diagram.relabelLegs, map_pair_apply,
      replaceVertexEnd_legEquiv e v hE _ x']
  · have := map_pair_apply (legEquiv (W ⊕ {u : V // u ≠ v}) e) (D.replaceVertex v E hE)
      (Sum.inl (Sum.inl w, k))
    rw [replaceVertex_pair_of_vertex D v hE h] at this
    exact this

section cls

variable {R : Type*} [CommRing R] [DecidableEq L]

omit [DecidableEq V] in
/-- The class of a connected diagram lies in the connected part of the space of diagrams. -/
theorem Connected.cls_mem [Fintype V] {D : Diagram V L} (hD : D.Connected) :
    D.cls R ∈ connSubmodule R L :=
  Submodule.subset_span ⟨_, _, hD.relabel _, rfl⟩

/-- The insertion of an element of the connected part at a vertex of a connected diagram lies
in the connected part. -/
theorem Connected.insertAt_mem [Fintype V] {D : Diagram V L} (hD : D.Connected) (v : V)
    {u : Space R (Fin 3)} (hu : u ∈ connSubmodule R (Fin 3)) :
    insertAt R D v u ∈ connSubmodule R L := by
  refine Submodule.span_induction (p := fun x _ => insertAt R D v x ∈ connSubmodule R L)
    ?_ ?_ ?_ ?_ hu
  · rintro x ⟨n, E, hE, rfl⟩
    rw [insertAt_of, insertCls_of_legsOnVertices D v hE.legsOnVertices]
    exact (hD.replaceVertex v hE).cls_mem
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- Insertion of an element commutes with renaming the legs of the ambient diagram. -/
theorem insertAt_relabelLegs [Fintype V] {M : Type*} [DecidableEq M] (D : Diagram V L)
    (e : L ≃ M) (v : V) :
    insertAt R (D.relabelLegs e) v = Space.relabelLegs R e ∘ₗ insertAt R D v :=
  Space.hom_ext fun n E => by
    rw [LinearMap.comp_apply, insertAt_of, insertAt_of]
    by_cases hE : E.LegsOnVertices
    · rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ hE,
        replaceVertex_relabelLegs, cls, cls, Space.relabelLegs_of, relabelLegs_relabel]
    · rw [insertCls_of_not_legsOnVertices _ _ hE, insertCls_of_not_legsOnVertices _ _ hE,
        map_zero]

end cls

end Diagram

variable {R : Type*} [CommRing R] {L : Type*} [DecidableEq L]

/-- The insertion at the first vertex of an element of the connected part lies in the connected
part. -/
theorem vertexInsert_mem {u : Space R (Fin 3)} (hu : u ∈ connSubmodule R (Fin 3)) (n : ℕ)
    (D : Diagram (Fin n) L) : vertexInsert R u n D ∈ connSubmodule R L := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    rw [vertexInsert]
    split_ifs with hD
    · exact hD.insertAt_mem 0 hu
    · exact Submodule.zero_mem _

/-- The insertion at the first vertex commutes with renaming the legs of the ambient diagram. -/
theorem vertexInsert_relabelLegs {M : Type*} [DecidableEq M] (u : Space R (Fin 3)) (e : L ≃ M)
    (n : ℕ) (D : Diagram (Fin n) L) :
    vertexInsert R u n (D.relabelLegs e) = Space.relabelLegs R e (vertexInsert R u n D) := by
  cases n with
  | zero => exact (map_zero _).symm
  | succ m =>
    rw [vertexInsert, vertexInsert]
    by_cases hD : D.Connected
    · rw [if_pos hD, if_pos (hD.relabelLegs e), Diagram.insertAt_relabelLegs,
        LinearMap.comp_apply]
    · have hD' : ¬ (D.relabelLegs e).Connected := fun h => hD (by
        have h' := h.relabelLegs e.symm
        have hid : (D.relabelLegs e).relabelLegs e.symm = D := by
          rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
          have : (Diagram.legEquiv (Fin (m + 1)) e).trans (Diagram.legEquiv (Fin (m + 1)) e.symm)
              = Equiv.refl _ := by
            ext x; rcases x with p | l <;> simp [Diagram.legEquiv]
          rw [this, Diagram.map_refl]
        rwa [hid] at h')
      rw [if_neg hD, if_neg hD', map_zero]

end Jacobi
