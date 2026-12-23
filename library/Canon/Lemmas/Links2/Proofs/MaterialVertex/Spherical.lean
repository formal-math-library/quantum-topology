/-
Spherical vertices and material vertices of a gluing.
-/
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Published2.MaterialVertex

/-!
# Spherical vertices of a gluing

The proofs call a vertex of a gluing spherical when the numbers of the corners and of the edge ends
at it are those of a sphere, `TetrahedralGluing.IsSphericalVertex`.  The official material vertices
are the vertices whose link is a sphere.  The link is a connected surface made of a triangle for
each corner, and its vertices are the edge ends.  So the two notions agree, by the classification of
surfaces.

## Main statements

* `Published2.Links.MaterialVertex.nonempty_homeomorph_sphere_iff`: every link of a spherical vertex
  is a sphere, and no link of another vertex.
* `Published2.Links.MaterialVertex.isSphericalVertex_iff`: the two notions agree.
-/

open Metric NormalSurface NormalSurfaces TetrahedralGluing

namespace Published2.Links.MaterialVertex

variable {τ : Type} {g : TetrahedralGluing τ} {t : τ} {a : Fin 4} {S : Set g.space}

/-- The number of points of a vertex link on the edges is the number of edge ends at the vertex. -/
theorem surfaceWeight_eq [Finite τ] (h : g.IsVertexLink (g.vertex t a) S) :
    g.surfaceWeight S = Nat.card (g.EdgeFrom (g.cornerClass (t, a))) := by
  classical
  let := Fintype.ofFinite g.EdgeClass
  let first (C : g.EdgeClass) : ℕ := if g.tail C.1 = g.cornerClass (t, a) then 1 else 0
  have hcard : Nat.card (g.EdgeFrom (g.cornerClass (t, a))) = ∑ C, first C := by
    rw [Finset.sum_boole, Nat.cast_id, ← Nat.subtype_card
      (p := fun C : g.EdgeClass => g.tail C.1 = g.cornerClass (t, a)) _ (fun C => by simp)]
    exact Nat.card_congr
      { toFun := fun e => ⟨⟨e.1, fun hh => e.2.2 (hh.symm.trans e.2.1)⟩, e.2.1⟩
        invFun := fun C => ⟨C.1.1, C.2, fun hh => C.1.2 (C.2.trans hh.symm)⟩
        left_inv := fun e => rfl
        right_inv := fun C => rfl }
  have hrev : ∑ C, first (g.reverseClass C) = ∑ C, first C := by
    have hinv : Function.Involutive g.reverseClass := fun C => by
      obtain ⟨o, rfl⟩ := g.exists_edgeClass C
      rfl
    exact Equiv.sum_comp (hinv.toPerm _) first
  have key := h.hasPieceCoordinates.two_mul_surfaceWeight
    (fun C => first C + first (g.reverseClass C)) fun o => by
      rw [edgeCount, arcSum_linkCoordinates_eq, arcSum_linkCoordinates_eq]
      simp only [first, reverseClass_edgeClass, ne_eq, (thirdCorner_ne o.1.2.1 o.1.2.2).1,
        (thirdCorner_ne o.1.2.1 o.1.2.2).2, not_false_iff, true_and]
      congr 1 <;> exact if_congr (g.vertex_eq_vertex_iff (o.1.1, _) (t, a)).symm rfl rfl
  have hsum : ∑ C, (first C + first (g.reverseClass C) + if g.reverseClass C = C then
      (first C + first (g.reverseClass C)) % 2 else 0) = 2 * ∑ C, first C := by
    rw [two_mul]
    nth_rw 2 [← hrev]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs with hC
    · rw [hC]
      omega
    · rfl
  rw [hsum, ← hcard] at key
  cases hw : g.surfaceWeight S with
  | top =>
    rw [hw] at key
    norm_cast at key
  | coe w =>
    rw [hw] at key
    norm_cast at key ⊢
    omega

/-- **A link of a vertex is a sphere exactly if the vertex is spherical** in the sense of the
proofs. -/
theorem nonempty_homeomorph_sphere_iff [Finite τ] (h : g.IsVertexLink (g.vertex t a) S) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      g.IsSphericalVertex (g.cornerClass (t, a)) := by
  classical
  have := Fintype.ofFinite τ
  have := g.t2Space_space
  obtain ⟨P, hsides, hV, hadj⟩ := h.hasPieceCoordinates.exists_cell_presentation fun s => by
    simp [linkCoordinates, show ∀ o : Fin 3, ¬ (7 + o.val < 4) from fun o => by omega]
  have hconn : P.IsConnected := by
    obtain ⟨⟨⟨s, k⟩, hp⟩, hall⟩ := isConnectedCoordinates_linkCoordinates g t a
    refine ⟨⟨⟨s, k, ⟨0, hp⟩⟩⟩, fun i j => ?_⟩
    have key (q) (hq : Relation.ReflTransGen
        (g.PiecesAdjacent (g.linkCoordinates (g.vertex t a))) (i.1, i.2.1, (i.2.2 : ℕ)) q) :
        ∃ j, (j.1, j.2.1, (j.2.2 : ℕ)) = q ∧ Relation.ReflTransGen P.Adjacent i j := by
      induction hq with
      | refl => exact ⟨i, rfl, .refl⟩
      | @tail _ q _ hst ih =>
        obtain ⟨j, rfl, hij⟩ := ih
        obtain ⟨_, _, _, -, -, -, hl⟩ := id hst
        exact ⟨⟨q.1, q.2.1, q.2.2, hl.1⟩, rfl, hij.tail ((hadj j _).2 hst)⟩
    obtain ⟨⟨s', k', n'⟩, hj, hij⟩ := key _ (hall _ (j.1, j.2.1, (j.2.2 : ℕ)) i.2.2.2 j.2.2.2)
    obtain ⟨s, k, n⟩ := j
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl, hn⟩ := hj
    rwa [← Fin.ext hn]
  have hE : (P.vertexSet.ncard : ℕ∞) = Nat.card (g.EdgeFrom (g.cornerClass (t, a))) :=
    hV.trans (surfaceWeight_eq h)
  have hF : Fintype.card (Σ s : τ, Σ k : Fin 10, Fin (g.linkCoordinates (g.vertex t a) (s, k))) =
      Nat.card (g.CornerAt (g.cornerClass (t, a))) := by
    have : Fintype.card (Σ s : τ, Σ k : Fin 10, Fin (g.linkCoordinates (g.vertex t a) (s, k))) =
        ∑ p, g.linkCoordinates (g.vertex t a) p := by
      simp [Fintype.card_sigma, Fintype.sum_prod_type]
    rw [this, sum_linkCoordinates]
    exact (Nat.subtype_card _ fun c => by
      simp [g.vertex_eq_vertex_iff c (t, a), cornerClass]).symm
  have hS : ∑ i, P.sides i = 3 * Nat.card (g.CornerAt (g.cornerClass (t, a))) := by
    have h3 (i : Σ s : τ, Σ k : Fin 10, Fin (g.linkCoordinates (g.vertex t a) (s, k))) :
        P.sides i = 3 := by
      obtain ⟨s, k, n⟩ := i
      have hn := n.pos
      rw [hsides]
      fin_cases k <;> first | rfl | simp [linkCoordinates] at hn
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ, hF, smul_eq_mul,
      mul_comm]
  have hs := P.even_sum_sides
  rw [P.nonempty_homeomorph_sphere_iff, and_iff_right hconn,
    Surface.PolygonPresentation.eulerNumber, IsSphericalVertex]
  norm_cast at hE
  rw [hE, hS, hF]
  rw [hS] at hs
  obtain ⟨m, hm⟩ := hs
  omega

/-- **The spherical vertices of the proofs are the official material vertices**, for all gluings of
finitely many tetrahedra.  The proofs record a vertex by the class of the corners at it. -/
theorem isSphericalVertex_iff [Finite τ] {v : g.EndPair} :
    g.IsSphericalVertex v ↔ ∃ t a, g.cornerClass (t, a) = v ∧
      Published2.MaterialVertex.IsMaterial g (g.vertex t a) := by
  constructor
  · intro h
    obtain ⟨⟨e, rfl, -⟩⟩ : Nonempty (g.EdgeFrom v) := by
      by_contra he
      rw [not_nonempty_iff] at he
      rw [IsSphericalVertex, Nat.card_of_isEmpty] at h
      omega
    obtain ⟨⟨t, a, b⟩, rfl⟩ := g.exists_endPair e
    exact ⟨t, a, rfl, _, isVertexLink_linkSet g t a,
      (nonempty_homeomorph_sphere_iff (isVertexLink_linkSet g t a)).2 h⟩
  · rintro ⟨t, a, rfl, S, hS, h⟩
    exact (nonempty_homeomorph_sphere_iff hS).1 h

end Published2.Links.MaterialVertex
