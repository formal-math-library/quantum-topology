import Canon.Lemmas.SharedLemmasB.JacobiReading.Relations
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# Jacobi diagrams with numbered vertices as diagrams with lists of legs

The proofs about finite type invariants have the diagrams `Canon.FiniteType.JacobiDiagram X C` on a
skeleton `X` with legs coloured by `C`, whose vertices are numbered. The official diagrams
`Jacobi.ListedDiagram` have named vertices and a list of univalent vertices for each component of
the skeleton and for each colour. A diagram of the first kind is one of the second, and this gives a
bijection of the classes of isomorphic diagrams.

## Main definitions and results

* `Published3.Links.Jacobi.listed`: the translation.
* `Published3.Links.Jacobi.nonempty_iso_iff`: two diagrams are isomorphic exactly when their
  translations are the same diagram.
* `Published3.Links.Jacobi.exists_isListing`: every official diagram is such a translation, up to
  the names of its vertices.
-/

noncomputable section

open Canon.FiniteType (Skeleton)
open SharedLemmasB.JacobiReading (Same)
open Jacobi (ListedDiagram SiteKind)
open Jacobi.TangleDiagram (turnMap)

namespace Published3.Links.Jacobi

variable {X : Skeleton} {C : Type}

/-- An official skeleton with the same circles and intervals, all intervals running downwards. -/
abbrev skeleton (X : Skeleton) : TangleSkeleton where
  circles := X.numCircles
  arcs := X.numIntervals
  top := X.numIntervals
  bottom := X.numIntervals
  ends := (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)

/-- The places of the univalent vertices: the components of the skeleton and the colours. -/
abbrev Place (X : Skeleton) (C : Type) : Type := X.Component ⊕ C

/-- The univalent vertices of a diagram: those on the skeleton and the legs. -/
abbrev Univalent (D : Canon.FiniteType.JacobiDiagram X C) : Type :=
  (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs

/-- The uni-trivalent graph of a diagram with numbered vertices. -/
def graph (D : Canon.FiniteType.JacobiDiagram X C) :
    Jacobi.Diagram (Fin D.numVertices) (Univalent D) where
  pair := D.mate_involutive.toPerm
  pair_pair := D.mate_involutive
  pair_ne := D.mate_ne

open Classical in
/-- The univalent vertices at a place, in the order of their numbers. -/
def placed (D : Canon.FiniteType.JacobiDiagram X C) : Place X C → List (Univalent D)
  | .inl x => (List.finRange (D.numPoints x)).map fun p => .inl ⟨x, p⟩
  | .inr y => ((List.finRange D.numLegs).filter fun j => D.colour j = y).map .inr

/-- The place of a univalent vertex. -/
def place (D : Canon.FiniteType.JacobiDiagram X C) : Univalent D → Place X C :=
  Sum.elim (fun q => .inl q.1) fun j => .inr (D.colour j)

theorem mem_placed {D : Canon.FiniteType.JacobiDiagram X C} {s : Place X C} {a : Univalent D} :
    a ∈ placed D s ↔ place D a = s := by
  unfold place
  rcases s with x | y <;> rcases a with ⟨z, p⟩ | j
  · simp only [placed, List.mem_map, List.mem_finRange, true_and, Sum.inl.injEq, Sum.elim_inl]
    exact ⟨fun ⟨q, h⟩ => (congrArg Sigma.fst h).symm, fun h => by subst h; exact ⟨p, rfl⟩⟩
  · simp [placed]
  · simp [placed]
  · simp [placed]

theorem nodup_placed (D : Canon.FiniteType.JacobiDiagram X C) (s : Place X C) :
    (placed D s).Nodup := by
  rcases s with x | y
  · exact (List.nodup_finRange _).map fun p q h => by simpa using h
  · exact ((List.nodup_finRange _).filter _).map Sum.inr_injective

/-- A diagram with numbered vertices as a diagram with lists of univalent vertices. -/
def listed (D : Canon.FiniteType.JacobiDiagram X C) : ListedDiagram (Place X C) :=
  .mk (Fin D.numVertices) (Univalent D) (graph D) (placed D) (nodup_placed D)
    (fun _ _ hst _ ha hb => hst ((mem_placed.1 ha).symm.trans (mem_placed.1 hb)))
    fun _ => ⟨_, mem_placed.2 rfl⟩

/-- Turning a circle by `n` points rotates the list of its points. -/
theorem map_finRotate_pow (k n : ℕ) :
    (List.finRange k).map (finRotate k ^ n) = (List.finRange k).rotate n := by
  refine List.ext_getElem (by simp) fun i h h' => Fin.ext ?_
  rw [List.getElem_map, Canon.FiniteType.val_finRotate_pow, List.getElem_rotate]
  simp

/-- Isomorphic diagrams are the same diagram with lists of univalent vertices. -/
theorem exists_same_of_iso {D D' : Canon.FiniteType.JacobiDiagram X C} (e : D.Iso D') :
    ∃ φ g r, Same (X := skeleton X) (listed D) (listed D') φ g r := by
  obtain ⟨v', k', l', c', m', hi, hn⟩ := D'
  obtain ⟨σ, r, hk, π, hπ, τ, hc, hm⟩ := e
  dsimp only at σ hk τ hc hm
  subst hk
  refine ⟨σ, Equiv.sumCongr (Equiv.sigmaCongrRight π) τ, r, fun x => (hm x).symm, fun s => ?_⟩
  rcases s with (c | c) | y
  · obtain ⟨n, hn⟩ := hπ.1 c
    refine ⟨n, Eq.trans ?_ (List.map_map ..).symm⟩
    refine (List.map_rotate ..).symm.trans ?_
    rw [← map_finRotate_pow, ← hn]
    exact List.map_map ..
  · refine Eq.trans ?_ (List.map_map ..).symm
    refine List.map_congr_left fun p _ => ?_
    exact congrArg (fun e : Equiv.Perm (Fin (D.numPoints (.inr c))) =>
      (Sum.inl ⟨.inr c, e p⟩ : (Σ x, Fin (D.numPoints x)) ⊕ Fin l')) (hπ.2 c).symm
  · refine (List.perm_ext_iff_of_nodup (nodup_placed _ _)
      ((nodup_placed D _).map (Equiv.injective _))).2 fun a => ?_
    obtain ⟨a, rfl⟩ := (Equiv.sumCongr (Equiv.sigmaCongrRight π) τ).surjective a
    rw [List.mem_map_of_injective (Equiv.injective _)]
    refine mem_placed.trans (Iff.trans ?_ mem_placed.symm)
    rcases a with q | j
    · rfl
    · exact ⟨(congrArg Sum.inr (hc j).symm).trans, (congrArg Sum.inr (hc j)).trans⟩

/-- The bijection of the univalent vertices of two diagrams that are the same keeps the places. -/
theorem place_apply {D D' : Canon.FiniteType.JacobiDiagram X C}
    {φ : Fin D.numVertices ≃ Fin D'.numVertices} {g : Univalent D ≃ Univalent D'}
    {r : Fin D.numVertices → Fin 3} (h : Same (X := skeleton X) (listed D) (listed D') φ g r)
    (a : Univalent D) : place D' (g a) = place D a :=
  mem_placed.1 ((h.2 (place D a)).perm.mem_iff.2 (List.mem_map_of_mem (mem_placed.2 rfl)))

/-- Two diagrams are isomorphic if they are the same diagram with lists of univalent vertices. -/
theorem nonempty_iso_of_same {D D' : Canon.FiniteType.JacobiDiagram X C}
    {φ : Fin D.numVertices ≃ Fin D'.numVertices} {g : Univalent D ≃ Univalent D'}
    {r : Fin D.numVertices → Fin 3} (h : Same (X := skeleton X) (listed D) (listed D') φ g r) :
    Nonempty (D.Iso D') := by
  have hk : D.numPoints = D'.numPoints := funext fun x => by
    have := (h.2 (.inl x)).perm.length_eq
    simpa [listed, placed] using this.symm
  have hleg : ∀ j, ∃ j', g (.inr j) = .inr j' ∧ D'.colour j' = D.colour j := fun j => by
    have := place_apply h (.inr j)
    rcases hj : g (.inr j) with q | j'
    · rw [hj] at this
      cases this
    · rw [hj] at this
      exact ⟨j', rfl, Sum.inr_injective this⟩
  obtain ⟨v', k', l', c', m', hi, hn⟩ := D'
  dsimp only at φ g hk hleg
  subst hk
  choose τ hτ hc using hleg
  have hπ : ∀ x, ∃ π : Equiv.Perm (Fin (D.numPoints x)), (∀ p, g (.inl ⟨x, p⟩) = .inl ⟨x, π p⟩) ∧
      (∀ c, x = .inl c → ∃ n : ℕ, π = finRotate _ ^ n) ∧ ∀ c, x = .inr c → π = 1 := by
    rintro (c | c)
    · obtain ⟨n, hn⟩ := h.2 (.inl (.inl c))
      refine ⟨finRotate _ ^ n, fun p => ?_, fun _ _ => ⟨n, rfl⟩, fun _ h => nomatch h⟩
      have h₁ := (List.map_rotate ..).trans (hn.trans (List.map_map ..))
      rw [← map_finRotate_pow] at h₁
      exact ((List.map_inj_left.1 ((List.map_map ..).symm.trans h₁)) p (List.mem_finRange p)).symm
    · refine ⟨1, fun p => ?_, fun _ h => (nomatch h), fun _ _ => rfl⟩
      have h₁ := (h.2 (.inl (.inr c))).trans (List.map_map ..)
      exact (List.map_inj_left.1 h₁ p (List.mem_finRange p)).symm
  choose π hπ hcirc hint using hπ
  have hτb : Function.Bijective τ := by
    refine ⟨fun i j hij => Sum.inr_injective (g.injective (by rw [hτ, hτ, hij])), fun j' => ?_⟩
    obtain ⟨⟨x, p⟩ | j, hj⟩ := g.surjective (.inr j')
    · rw [hπ] at hj
      cases hj
    · exact ⟨j, Sum.inr_injective ((hτ j).symm.trans hj)⟩
  have hg : ∀ x, turnMap φ g r x = Canon.FiniteType.JacobiDiagram.relabelEnd φ r rfl
      (fun x => π x) τ x := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    exacts [rfl, congrArg Sum.inr (hπ x p), congrArg Sum.inr (hτ j)]
  refine ⟨⟨φ, r, rfl, π, ⟨fun c => hcirc _ c rfl, fun c => hint _ c rfl⟩, .ofBijective τ hτb, hc,
    fun a => ?_⟩⟩
  exact (hg _).symm.trans ((h.1 a).symm.trans (congrArg m' (hg a)))

/-- Two diagrams with numbered vertices are isomorphic exactly when they are the same diagram with
lists of univalent vertices, up to the names of the vertices, the starting points on the circles and
the slots at the trivalent vertices. -/
theorem nonempty_iso_iff {D D' : Canon.FiniteType.JacobiDiagram X C} :
    Nonempty (D.Iso D') ↔ ∃ φ g r, Same (X := skeleton X) (listed D) (listed D') φ g r :=
  ⟨fun ⟨e⟩ => exists_same_of_iso e, fun ⟨_, _, _, h⟩ => nonempty_iso_of_same h⟩

/-- The bijection of half-edges given by bijections `φ` of the trivalent vertices and `g` of the
univalent ones together with a turn `r v` at each trivalent vertex `v`. -/
def turnEquiv {V W L M : Type} (φ : V ≃ W) (g : L ≃ M) (r : V → Fin 3) :
    Jacobi.HalfEdge V L ≃ Jacobi.HalfEdge W M where
  toFun := turnMap φ g r
  invFun := turnMap φ.symm g.symm fun w => -r (φ.symm w)
  left_inv := Jacobi.TangleDiagram.turnMap_symm_turnMap φ g r
  right_inv := Jacobi.TangleDiagram.turnMap_turnMap_symm φ g r

/-- The diagram `D` with numbered vertices is the diagram `E` with lists of univalent vertices:
bijections of the vertices keep the edges, the cyclic orders at the trivalent vertices, the lists on
the skeleton and, up to order, the lists of the colours. -/
structure IsListing (D : Canon.FiniteType.JacobiDiagram X C) (E : ListedDiagram (Place X C))
    (φ : Fin D.numVertices ≃ E.V) (g : Univalent D ≃ E.L) (r : Fin D.numVertices → Fin 3) :
    Prop where
  pair x : E.graph.pair (turnMap φ g r x) = turnMap φ g r ((graph D).pair x)
  onSkeleton x : E.legs (.inl x) = (placed D (.inl x)).map g
  coloured y : (E.legs (.inr y)).Perm ((placed D (.inr y)).map g)

/-- Every diagram with lists of univalent vertices has a numbering of its vertices, and the first
half-edge at each trivalent vertex can be chosen. -/
theorem exists_isListing (E : ListedDiagram (Place X C)) (r : E.V → Fin 3) :
    ∃ D φ g, IsListing D E φ g fun w => r (φ w) := by
  classical
  let A := {a : E.L // ∃ y, a ∈ E.legs (.inr y)}
  let τ : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let g₀ : (Σ x, Fin (E.legs (.inl x)).length) ⊕ Fin (Fintype.card A) → E.L :=
    Sum.elim (fun q => (E.legs (.inl q.1)).get q.2) fun j => τ j
  have hsite {s t a} (hs : a ∈ E.legs s) (ht : a ∈ E.legs t) : s = t :=
    by_contra fun h => E.legs_disjoint _ _ h hs ht
  have h₁ (x p) : g₀ (.inl ⟨x, p⟩) ∈ E.legs (.inl x) := List.get_mem _ p
  have h₂ (j) : g₀ (.inr j) ∈ E.legs (.inr (τ j).2.choose) := (τ j).2.choose_spec
  have hg₀ : Function.Bijective g₀ := by
    refine ⟨?_, fun a => ?_⟩
    · rintro (⟨x, p⟩ | i) (⟨y, q⟩ | j) h
      · cases hsite (h₁ x p) (h ▸ h₁ y q)
        obtain rfl : p = q := (E.legs_nodup (.inl x)).get_inj_iff.1 h
        rfl
      · cases hsite (h₁ x p) (h ▸ h₂ j)
      · cases hsite (h₁ y q) (h ▸ h₂ i)
      · exact congrArg Sum.inr (τ.injective (Subtype.ext h))
    · obtain ⟨x | y, hs⟩ := E.legs_cover a
      · obtain ⟨p, hp⟩ := List.get_of_mem hs
        exact ⟨.inl ⟨x, p⟩, hp⟩
      · exact ⟨.inr (τ.symm ⟨a, y, hs⟩), congrArg Subtype.val (τ.apply_symm_apply _)⟩
  let g := Equiv.ofBijective g₀ hg₀
  let φ : Fin (Fintype.card E.V) ≃ E.V := (Fintype.equivFin E.V).symm
  let e := turnEquiv φ g fun w => r (φ w)
  let D : Canon.FiniteType.JacobiDiagram X C :=
    { numVertices := Fintype.card E.V
      numPoints := fun x => (E.legs (.inl x)).length
      numLegs := Fintype.card A
      colour := fun j => (τ j).2.choose
      mate := fun a => e.symm (E.graph.pair (e a))
      mate_involutive := fun a => by
        dsimp only
        rw [e.apply_symm_apply, E.graph.pair_pair, e.symm_apply_apply]
      mate_ne := fun a h => E.graph.pair_ne _ (e.symm_apply_eq.1 h) }
  refine ⟨D, φ, g, fun x => (e.apply_symm_apply _).symm, fun x => ?_, fun y => ?_⟩
  · refine Eq.trans ?_ (List.map_map ..).symm
    exact List.ext_getElem (by simp [D]) fun i h h' => by simp [g, g₀, D]
  · refine (List.perm_ext_iff_of_nodup (E.legs_nodup _)
      ((nodup_placed D _).map g.injective)).2 fun a => ?_
    obtain ⟨a, rfl⟩ := g.surjective a
    rw [List.mem_map_of_injective g.injective, mem_placed]
    rcases a with ⟨x, p⟩ | j
    · exact ⟨fun h => hsite (h₁ x p) h, fun h => h ▸ h₁ x p⟩
    · exact ⟨fun h => hsite (h₂ j) h, fun h => h ▸ h₂ j⟩

/-- A numbering of a diagram is the same diagram. -/
theorem IsListing.same {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
    {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}
    (h : IsListing D E φ g r) : Same (X := skeleton X) (listed D) E φ g r :=
  ⟨h.pair, fun s => by
    rcases s with x | y
    · exact .of_eq _ (h.onSkeleton x)
    · exact h.coloured y⟩

section Same

variable {E E' E'' : ListedDiagram (Place X C)} {φ : E.V ≃ E'.V} {g : E.L ≃ E'.L} {r : E.V → Fin 3}

/-- To be the same diagram is a symmetric relation. -/
theorem same_symm (h : Same (X := skeleton X) E E' φ g r) :
    Same (X := skeleton X) E' E φ.symm g.symm fun w => -r (φ.symm w) := by
  refine ⟨fun y => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, turnMap φ g r x = y := ⟨_, Jacobi.TangleDiagram.turnMap_turnMap_symm ..⟩
    rw [h.1, Jacobi.TangleDiagram.turnMap_symm_turnMap, Jacobi.TangleDiagram.turnMap_symm_turnMap]
  · have := ((h.2 s).map g.symm).symm
    rwa [List.map_map, g.symm_comp_self, List.map_id] at this

/-- To be the same diagram is a transitive relation. -/
theorem same_trans {φ' : E'.V ≃ E''.V} {g' : E'.L ≃ E''.L} {r' : E'.V → Fin 3}
    (h : Same (X := skeleton X) E E' φ g r) (h' : Same (X := skeleton X) E' E'' φ' g' r') :
    Same (X := skeleton X) E E'' (φ.trans φ') (g.trans g') fun v => r v + r' (φ v) := by
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [← Jacobi.TangleDiagram.turnMap_turnMap, h'.1, h.1, Jacobi.TangleDiagram.turnMap_turnMap]
  · have := (h'.2 s).trans ((h.2 s).map g')
    rwa [List.map_map] at this

end Same

namespace IsListing

variable {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
  {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}

/-- Every diagram is its own translation, with any turns at the trivalent vertices. -/
theorem turn (D : Canon.FiniteType.JacobiDiagram X C) (r : Fin D.numVertices → Fin 3) :
    IsListing D ((listed D).conj (turnEquiv (.refl _) (.refl _) r)) (.refl _) (.refl _) r where
  pair x := Jacobi.Diagram.map_pair_apply (turnEquiv (.refl _) (.refl _) r) (graph D) x
  onSkeleton _ := (List.map_id _).symm
  coloured _ := .of_eq (List.map_id _).symm

/-- Every diagram is its own translation. -/
theorem self (D : Canon.FiniteType.JacobiDiagram X C) :
    IsListing D (listed D) (.refl _) (.refl _) 0 where
  pair x := (congrArg (graph D).pair (Jacobi.TangleDiagram.turnMap_refl_zero x)).trans
    (Jacobi.TangleDiagram.turnMap_refl_zero _).symm
  onSkeleton _ := (List.map_id _).symm
  coloured _ := .of_eq (List.map_id _).symm

/-- A permutation of the half-edges is the same on both sides. -/
theorem rewire (h : IsListing D E φ g r) {σ : Equiv.Perm D.Ends}
    {τ : Equiv.Perm (Jacobi.HalfEdge E.V E.L)}
    (hσ : ∀ x, turnMap φ g r (σ x) = τ (turnMap φ g r x)) :
    IsListing (D.rewire σ) (E.conj τ) φ g r where
  pair x := by
    obtain ⟨x, rfl⟩ := σ.surjective x
    refine (congrArg _ (hσ x)).trans ((Jacobi.Diagram.map_pair_apply τ E.graph _).trans ?_)
    rw [h.pair, ← hσ]
    exact congrArg _ (D.rewire_mate σ x).symm
  onSkeleton := h.onSkeleton
  coloured := h.coloured

/-- An exchange of two half-edges is the same on both sides. -/
theorem rewire_swap (h : IsListing D E φ g r) (a b : D.Ends) :
    IsListing (D.rewire (Equiv.swap a b)) (E.conj (Equiv.swap (turnMap φ g r a) (turnMap φ g r b)))
      φ g r :=
  h.rewire fun x => ((turnEquiv φ g r).injective.swap_apply a b x).symm

end IsListing

end Published3.Links.Jacobi
