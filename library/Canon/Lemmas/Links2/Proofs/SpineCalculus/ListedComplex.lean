/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Links2.Proofs.QuantumHyperbolic.Charges
import Canon.Published2.GluingMatrix

/-!
# Edges and vertices of listed complexes

The proofs about state sums use complexes of tetrahedra `SpineCalculus.TetComplex`, and orders of
the vertices of their tetrahedra, called listings. The gluings of the faces make a space from the
tetrahedra, and the complex with a listing is a triangulation of this space.

## Main results

* `Published2.Links.ListedComplex.hasConnectedStars_iff`: when the vertices of a complex are those
  of the triangulation.
* `Published2.Links.ListedComplex.oppositePair_eq`: pairs of opposite edges.
* `Published2.Links.ListedComplex.edgePairing_eq`: the pairing with the edges is given by the matrix
  of the gluing equations.
-/

noncomputable section

open Finset Matrix SpineCalculus TuraevViro
open scoped Classical

namespace Published2.Links.ListedComplex

variable (K : TetComplex) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (I : Prop)

/-- The triangulation of the space made from the tetrahedra of a complex by the gluings of its
faces, with the vertices of every tetrahedron numbered as the listing `ℓ` tells. Either all
vertices are ideal or none is. -/
abbrev glued : GluedTetrahedra (GluedSpace
    (K.side.trans (Equiv.prodShear (.refl _) fun t => (ℓ t).symm))
    (fun f => (ℓ (K.side (f, true)).1).symm * K.perm f * ℓ (K.side (f, false)).1)
    fun _ _ => I) where
  Tet := K.Tet
  Face := K.Face
  side := K.side.trans (Equiv.prodShear (.refl _) fun t => (ℓ t).symm)
  perm f := (ℓ (K.side (f, true)).1).symm * K.perm f * ℓ (K.side (f, false)).1
  perm_apex f := by simp [Equiv.prodShear, K.perm_apex]
  ideal _ _ := I
  ideal_perm _ _ _ := Iff.rfl
  homeo := .refl _

variable {K ℓ I} in
/-- Corners are glued in the triangulation as in the complex. -/
theorem vertexStep_iff {x y : K.Tet × Fin 4} :
    (glued K ℓ I).VertexStep x y ↔ ∃ f, x.1 = (K.side (f, false)).1 ∧
      ℓ x.1 x.2 ≠ (K.side (f, false)).2 ∧
        (y.1, ℓ y.1 y.2) = ((K.side (f, true)).1, K.perm f (ℓ x.1 x.2)) := by
  obtain ⟨t, a⟩ := x
  obtain ⟨u, b⟩ := y
  refine exists_congr fun f => and_congr_right fun (ht : t = _) => and_congr ?_ ?_
  · subst ht
    exact not_congr (Equiv.eq_symm_apply _)
  · subst ht
    refine Prod.ext_iff.trans (Iff.trans ?_ Prod.ext_iff.symm)
    refine and_congr_right fun (hu : u = _) => ?_
    subst hu
    exact Equiv.eq_symm_apply _

/-- Each vertex of the triangulation is glued together from corners at one vertex of the
complex. -/
def vertexMap : (glued K ℓ False).Vertex → K.Vertex :=
  Quot.lift (fun x => K.vertex x.1.1 (ℓ x.1.1 x.1.2)) fun x y h => by
    obtain ⟨f, h1, h2, h3⟩ := vertexStep_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h3
    rw [h4, h3, K.vertex_perm f _ h2, h1]

/-- **The vertices.** The complex `K` satisfies `SpineCalculus.TetComplex.HasConnectedStars` exactly
when its vertices are those of the triangulation, `TuraevViro.GluedTetrahedra.Vertex`: corners at
different vertices of the triangulation are at different vertices of `K`. -/
theorem hasConnectedStars_iff : K.HasConnectedStars ↔ Function.Injective (vertexMap K ℓ) := by
  have key : ∀ x y : K.Tet × Fin 4, Relation.EqvGen (fun x y : K.Tet × Fin 4 => ∃ f,
      x.1 = (K.side (f, false)).1 ∧ x.2 ≠ (K.side (f, false)).2 ∧
        y = ((K.side (f, true)).1, K.perm f x.2)) x y ↔
      (Quot.mk _ ⟨(x.1, (ℓ x.1).symm x.2), id⟩ : (glued K ℓ False).Vertex) =
        Quot.mk _ ⟨(y.1, (ℓ y.1).symm y.2), id⟩ := fun x y => by
    rw [Quot.eq]
    constructor
    · intro h
      induction h with
      | rel x y h => exact .rel _ _ (vertexStep_iff.2 (by simpa using h))
      | refl x => exact .refl _
      | symm x y _ h => exact h.symm
      | trans x y z _ _ h h' => exact h.trans _ _ _ h'
    · suffices H : ∀ p q : {x : K.Tet × Fin 4 // ¬ False}, Relation.EqvGen
          (fun x y => (glued K ℓ False).VertexStep x.1 y.1) p q → Relation.EqvGen _
            (p.1.1, ℓ p.1.1 p.1.2) (q.1.1, ℓ q.1.1 q.1.2) from fun h => by simpa using H _ _ h
      intro p q h
      induction h with
      | rel x y h => exact .rel _ _ (vertexStep_iff.1 h)
      | refl x => exact .refl _
      | symm x y _ h => exact h.symm
      | trans x y z _ _ h h' => exact h.trans _ _ _ h'
  constructor
  · rintro h ⟨⟨⟨t, a⟩, ha⟩⟩ ⟨⟨⟨u, b⟩, hb⟩⟩ e
    have h' := (key _ _).1 (h (t, ℓ t a) (u, ℓ u b) e)
    simp only [Equiv.symm_apply_apply] at h'
    exact h'
  · intro h x y e
    exact (key x y).2 (h (by simpa [vertexMap] using e))

/-- **Opposite edges.** The three pairs of opposite edges of a listed tetrahedron are the pairs of
an edge `e` and the edge `e + 3` in the numbering `Tetrahedron.edgeEnds` of the six edges of a
tetrahedron, for `e = 2, 0, 1`. -/
theorem oppositePair_eq (t : K.Tet) (i : Fin 3) :
    let edge (e : Fin 6) :=
      K.listEdge ℓ t (Tetrahedron.edgeEnds e).1 (Tetrahedron.edgeEnds e).2
    let e : Fin 6 := ![2, 0, 1] i
    K.oppositePair ℓ t i = (edge e, edge (e + 3)) := by
  fin_cases i <;>
    simp [TetComplex.oppositePair, Tetrahedron.edgeEnds, TetComplex.listEdge, K.edge_symm]

/-- The edge of a listed tetrahedron between two places, as a function of the set of the places. -/
def setEdge (t : K.Tet) (s : TetEdge) : K.Edge :=
  have h : s.1.Nonempty := card_pos.1 (by rw [s.2]; exact Nat.two_pos)
  K.listEdge ℓ t (s.1.min' h) (s.1.max' h)

theorem setEdge_pair (t : K.Tet) {s : TetEdge} {p q : Fin 4} (h : s.1 = {p, q}) :
    setEdge K ℓ t s = K.listEdge ℓ t p q := by
  obtain ⟨s, hs⟩ := s
  subst h
  have h1 := min'_pair p q
  have h2 := max'_pair p q
  rcases le_total p q with h | h
  · simp only [setEdge, h1, h2, min_eq_left h, max_eq_right h]
  · simp only [setEdge, h1, h2, min_eq_right h, max_eq_left h]
    exact K.edge_symm _ _ _

/-- Each edge of the triangulation is glued together from edges of tetrahedra that are one edge of
the complex. -/
def edgeMap : (glued K ℓ I).Edge → K.Edge :=
  Quot.lift (fun x => setEdge K ℓ x.1 x.2) <| by
    rintro ⟨t, s⟩ ⟨u, s'⟩ ⟨f, h1, h2, h3, h4⟩
    obtain ⟨p, q, hpq, hs⟩ := card_eq_two.1 s.2
    rw [setEdge_pair K ℓ t hs, setEdge_pair K ℓ u (p := (glued K ℓ I).perm f p)
      (q := (glued K ℓ I).perm f q) (by rw [h4, hs, image_insert, image_singleton])]
    obtain rfl : t = (K.side (f, false)).1 := h1
    obtain rfl : u = (K.side (f, true)).1 := h3
    have hne : ∀ c ∈ s.1, ℓ _ c ≠ (K.side (f, false)).2 := fun c hc e =>
      h2 (show (ℓ _).symm (K.side (f, false)).2 ∈ s.1 by rwa [← e, Equiv.symm_apply_apply])
    refine (K.edge_perm f _ _ ((ℓ _).injective.ne hpq) (hne p (by simp [hs]))
      (hne q (by simp [hs]))).symm.trans ?_
    simp [TetComplex.listEdge]

/-- **The pairing with the edges.** Let `c` be values at the pairs of opposite edges of the
tetrahedra and `l` values at the edges of the complex `K`. The pairing
`SpineCalculus.TetComplex.edgePairing` first applies the matrix of the gluing equations
`Published2.GluingMatrix.gluingMatrix` to `c`; this gives values at the edges of the triangulation,
which are then paired with `l`. The two number the pairs `02|13` and `03|12` in different orders. -/
theorem edgePairing_eq {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (L : ι → (glued K ℓ I).CuspLoop) (c : K.Tet → Fin 3 → R) (l : K.Edge → M) :
    K.edgePairing ℓ c l = ∑ e : (glued K ℓ I).Edge,
      ((GluingMatrix.gluingMatrix (glued K ℓ I) L).map (Int.cast : ℤ → R) *ᵥ
        fun x => c x.1 (Equiv.swap 1 2 x.2)) (.inl e) • l (edgeMap K ℓ I e) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hcount : ∀ (e : (glued K ℓ I).Edge) (t : K.Tet),
      ∑ j, ((glued K ℓ I).edgeCount e t j : R) * c t (τ j) =
        ∑ s : TetEdge, if (glued K ℓ I).edge t s = e then c t (τ s.parameterIndex) else 0 := by
    intro e t
    simp only [GluedTetrahedra.edgeCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul, ite_and]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with h
    · exact (sum_ite_eq _ _ _).trans (if_pos (mem_univ _))
    · exact sum_const_zero
  have htype : ∀ t, ∑ i, c t i • K.typeValue ℓ l t i =
      ∑ s : TetEdge, c t (τ s.parameterIndex) • l (setEdge K ℓ t s) := by
    intro t
    have h : ∀ (p q : Fin 4) (h : p ≠ q) (i : Fin 3),
        τ (TetEdge.parameterIndex ⟨{p, q}, card_pair h⟩) = i →
          c t (τ (TetEdge.parameterIndex ⟨{p, q}, card_pair h⟩)) •
            l (setEdge K ℓ t ⟨{p, q}, card_pair h⟩) = c t i • l (K.listEdge ℓ t p q) :=
      fun p q _ i hi => by rw [hi, setEdge_pair K ℓ t rfl]
    rw [QuantumHyperbolic.sum_tetEdge _ 1, Fin.sum_univ_three]
    refine (congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_).symm <;>
      exact (congr_arg₂ _ (h _ _ (by decide) _ (by decide)) (h _ _ (by decide) _ (by decide))).trans
        (smul_add _ _ _).symm
  rw [TetComplex.edgePairing, sum_congr rfl fun t _ => htype t]
  have hsum : ∀ e : (glued K ℓ I).Edge,
      ((GluingMatrix.gluingMatrix (glued K ℓ I) L).map (Int.cast : ℤ → R) *ᵥ
        fun x => c x.1 (τ x.2)) (.inl e) • l (edgeMap K ℓ I e) =
      ∑ t, ∑ s : TetEdge, if (glued K ℓ I).edge t s = e then
        c t (τ s.parameterIndex) • l (setEdge K ℓ t s) else 0 := by
    intro e
    have hmul : ((GluingMatrix.gluingMatrix (glued K ℓ I) L).map (Int.cast : ℤ → R) *ᵥ
        fun x => c x.1 (τ x.2)) (.inl e) =
          ∑ t, ∑ s : TetEdge, if (glued K ℓ I).edge t s = e then c t (τ s.parameterIndex) else 0 :=
      (Fintype.sum_prod_type _).trans <| sum_congr rfl fun t _ => Eq.trans
        (sum_congr rfl fun j _ => congrArg (· * c t (τ j)) (Int.cast_natCast _)) (hcount e t)
    rw [hmul, sum_smul]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_smul]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with h
    · subst h
      rfl
    · exact zero_smul _ _
  refine (sum_congr rfl fun t _ => ?_).trans
    (sum_comm.trans (sum_congr rfl fun e _ => (hsum e).symm))
  refine (sum_congr rfl fun s _ => ?_).trans sum_comm
  exact ((sum_ite_eq univ ((glued K ℓ I).edge t s) fun _ => _).trans (if_pos (mem_univ _))).symm

end Published2.Links.ListedComplex
