/-
The gluing of the kept tetrahedra of a drilling and the cones over its boundary faces.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Links
import Canon.Lemmas.Hyperbolic.SiteCells.Gluing
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The gluing of a drilling

The pieces are the orbits of kept tetrahedra and, over each orbit of boundary faces, a cone with
an ideal apex numbered `0`. All faces are glued preserving the numbers of the vertices. The group
acts freely on the vertices after the first, so no face is glued to itself.

## Main results

* `Drilling.gluing`: the gluing, with all vertex maps trivial.
* `Drilling.keptPoint_eq_of_step`, `Drilling.conePoint_eq_of_reflTransGen`: linked pieces give
  one glued point.
-/

noncomputable section

open Set
open SingularSubdivision (Splx)
open scoped Pointwise

namespace Hyperbolic.SiteCells.Sites.Action.Drilling

open Tetrahedron

variable {ι G : Type*} [Group G] [MulAction G ι] [DecidableEq ι] {S : Sites ι} {ρ : S.Action G}
  (D : Drilling ρ) (C : S.Centres)

/-- Translates of mixed sets are mixed. -/
theorem isMixed_smul {g : G} {A : Finset ι} : D.IsMixed (g • A) ↔ D.IsMixed A := by
  simp only [IsMixed, ← Finset.inv_smul_mem_iff]
  constructor
  · rintro ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩
    exact ⟨⟨g⁻¹ • q, hq, (D.smul_mem_outer _ _).2 hqo⟩, g⁻¹ • w, hw,
      fun h => hwo ((D.smul_mem_outer _ _).1 h)⟩
  · rintro ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩
    exact ⟨⟨g • q, by rwa [inv_smul_smul], (D.smul_mem_outer _ _).2 hqo⟩, g • w,
      by rwa [inv_smul_smul], fun h => hwo ((D.smul_mem_outer _ _).1 h)⟩

/-- Translates of kept tetrahedra are kept. -/
theorem isKeptFlag_smulFlag {g : G} {T : S.Tetrahedron} :
    D.IsKeptFlag (ρ.smulFlag g T) ↔ D.IsKeptFlag T := by
  constructor
  · rintro ⟨a, hao, ha⟩
    refine ⟨g⁻¹ • a, (D.smul_mem_outer _ _).2 hao, ?_⟩
    rw [← Finset.smul_finset_singleton, ← ha, smulFlag_vertex, inv_smul_smul]
  · rintro ⟨a, hao, ha⟩
    exact ⟨g • a, (D.smul_mem_outer _ _).2 hao, by
      rw [smulFlag_vertex, ha, Finset.smul_finset_singleton]⟩

/-- Translates of boundary tetrahedra are boundary tetrahedra. -/
theorem isBoundaryFlag_smulFlag {g : G} {T : S.Tetrahedron} :
    D.IsBoundaryFlag (ρ.smulFlag g T) ↔ D.IsBoundaryFlag T :=
  and_congr D.isKeptFlag_smulFlag D.isMixed_smul

/-- The chosen tetrahedron of a kept orbit is kept. -/
theorem isKeptFlag_orbitRep {T : S.Tetrahedron} (hT : D.IsKeptFlag T) :
    D.IsKeptFlag (ρ.orbitRep (ρ.tetrahedronOrbit T)) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  exact D.isKeptFlag_smulFlag.1 (hg.symm ▸ hT)

/-- The chosen tetrahedron of a boundary orbit is a boundary one. -/
theorem isBoundaryFlag_orbitRep {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) :
    D.IsBoundaryFlag (ρ.orbitRep (ρ.tetrahedronOrbit T)) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  exact D.isBoundaryFlag_smulFlag.1 (hg.symm ▸ hT)

/-- The orbits of kept tetrahedra. -/
abbrev KeptOrbit : Type _ := {q : ρ.TetrahedronOrbit // D.IsKeptFlag (ρ.orbitRep q)}

/-- The orbits of boundary tetrahedra. -/
abbrev BoundaryOrbit : Type _ := {q : ρ.TetrahedronOrbit // D.IsBoundaryFlag (ρ.orbitRep q)}

/-- The pieces: kept tetrahedra and cones over boundary faces, up to symmetry. -/
abbrev Piece : Type _ := D.KeptOrbit ⊕ D.BoundaryOrbit

/-- The piece of a kept tetrahedron. -/
def keptPiece (T : S.Tetrahedron) (hT : D.IsKeptFlag T) : D.Piece :=
  .inl ⟨ρ.tetrahedronOrbit T, D.isKeptFlag_orbitRep hT⟩

/-- The cone over the boundary face of a tetrahedron. -/
def conePiece (T : S.Tetrahedron) (hT : D.IsBoundaryFlag T) : D.Piece :=
  .inr ⟨ρ.tetrahedronOrbit T, D.isBoundaryFlag_orbitRep hT⟩

/-- Translates give one piece. -/
theorem keptPiece_congr {T T' : S.Tetrahedron} (hT : D.IsKeptFlag T) (g : G)
    (h : ρ.smulFlag g T = T') :
    D.keptPiece T' (h ▸ D.isKeptFlag_smulFlag.2 hT) = D.keptPiece T hT :=
  congrArg Sum.inl (Subtype.ext (h ▸ ρ.tetrahedronOrbit_smulFlag g T))

/-- Translates give one cone. -/
theorem conePiece_congr {T T' : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (g : G)
    (h : ρ.smulFlag g T = T') :
    D.conePiece T' (h ▸ D.isBoundaryFlag_smulFlag.2 hT) = D.conePiece T hT :=
  congrArg Sum.inr (Subtype.ext (h ▸ ρ.tetrahedronOrbit_smulFlag g T))

/-- Each piece is that of a chosen tetrahedron. -/
theorem piece_eq (p : D.Piece) :
    (∃ (T : S.Tetrahedron) (hT : D.IsKeptFlag T), p = D.keptPiece T hT) ∨
      ∃ (T : S.Tetrahedron) (hT : D.IsBoundaryFlag T), p = D.conePiece T hT := by
  rcases p with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact .inl ⟨_, hq, congrArg Sum.inl (Subtype.ext (ρ.tetrahedronOrbit_orbitRep q).symm)⟩
  · exact .inr ⟨_, hq, congrArg Sum.inr (Subtype.ext (ρ.tetrahedronOrbit_orbitRep q).symm)⟩

omit [DecidableEq ι] in
include C in
/-- The neighbour of a kept tetrahedron is kept unless the face is a boundary one. -/
theorem isKeptFlag_neighbour {T : S.Tetrahedron} (hT : D.IsKeptFlag T) {i : Fin 4}
    (h : ¬(i = 0 ∧ D.IsBoundaryFlag T)) : D.IsKeptFlag (neighbour C T i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact by_contra fun hn => h ⟨rfl, (D.isBoundaryFlag_iff C).2 ⟨hT, hn⟩⟩
  · obtain ⟨a, hao, ha⟩ := hT
    exact ⟨a, hao, (neighbour_vertex C T (Ne.symm hi)).trans ha⟩

/-- The boundary tetrahedron across an edge of a boundary face. -/
def boundaryNeighbour {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {i : Fin 4} (hi : i ≠ 0) :
    S.Tetrahedron :=
  (D.existsUnique_boundaryNeighbour C hT hi).choose

omit [DecidableEq ι] in
/-- The partner is another boundary tetrahedron with the same edge. -/
theorem boundaryNeighbour_spec {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {i : Fin 4}
    (hi : i ≠ 0) :
    D.IsBoundaryFlag (D.boundaryNeighbour C hT hi) ∧ D.boundaryNeighbour C hT hi ≠ T ∧
      ∀ j, j ≠ 0 → j ≠ i → (D.boundaryNeighbour C hT hi).vertex j = T.vertex j :=
  (D.existsUnique_boundaryNeighbour C hT hi).choose_spec.1

omit [DecidableEq ι] in
/-- Another boundary tetrahedron with the same edge is the partner. -/
theorem eq_boundaryNeighbour {T T' : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {i : Fin 4}
    (hi : i ≠ 0) (hT' : D.IsBoundaryFlag T') (hne : T' ≠ T)
    (h : ∀ j, j ≠ 0 → j ≠ i → T'.vertex j = T.vertex j) : T' = D.boundaryNeighbour C hT hi :=
  (D.existsUnique_boundaryNeighbour C hT hi).choose_spec.2 T' ⟨hT', hne, h⟩

include ρ in
/-- A translate sharing a vertex after the first is the tetrahedron itself. -/
theorem smulFlag_eq_self {g : G} {T : S.Tetrahedron} {j : Fin 4} (hj : j ≠ 0)
    (h : (ρ.smulFlag g T).vertex j = T.vertex j) : ρ.smulFlag g T = T := by
  obtain rfl := ρ.eq_one_of_smul_eq (T.one_lt_card_vertex hj) h
  exact ρ.one_smulFlag T

/-- The neighbour is in another orbit. -/
theorem tetrahedronOrbit_neighbour_ne (T : S.Tetrahedron) (i : Fin 4) :
    ρ.tetrahedronOrbit (neighbour C T i) ≠ ρ.tetrahedronOrbit T := fun h => by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep (neighbour C T i)
  obtain ⟨g', hg'⟩ := ρ.exists_smulFlag_orbitRep T
  rw [h] at hg
  have e : ρ.smulFlag (g * g'⁻¹) T = neighbour C T i := by
    conv_lhs => rw [← hg']
    rw [← mul_smulFlag, inv_mul_cancel_right, hg]
  obtain ⟨j, hj0, hji⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i :=
    (by decide : ∀ i : Fin 4, ∃ j, j ≠ 0 ∧ j ≠ i) i
  exact neighbour_ne C T i (e ▸ smulFlag_eq_self hj0
    (e.symm ▸ neighbour_vertex C T hji))

/-- The partner is in another orbit. -/
theorem tetrahedronOrbit_boundaryNeighbour_ne {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T)
    {i : Fin 4} (hi : i ≠ 0) :
    ρ.tetrahedronOrbit (D.boundaryNeighbour C hT hi) ≠ ρ.tetrahedronOrbit T := fun h => by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep (D.boundaryNeighbour C hT hi)
  obtain ⟨g', hg'⟩ := ρ.exists_smulFlag_orbitRep T
  rw [h] at hg
  have e : ρ.smulFlag (g * g'⁻¹) T = D.boundaryNeighbour C hT hi := by
    conv_lhs => rw [← hg']
    rw [← mul_smulFlag, inv_mul_cancel_right, hg]
  obtain ⟨j, hj0, hji⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i :=
    (by decide : ∀ i : Fin 4, ∃ j, j ≠ 0 ∧ j ≠ i) i
  exact (D.boundaryNeighbour_spec C hT hi).2.1 (e ▸ smulFlag_eq_self hj0
    (e.symm ▸ (D.boundaryNeighbour_spec C hT hi).2.2 j hj0 hji))

/-- Partners are translated with the tetrahedra. -/
theorem boundaryNeighbour_smulFlag (g : G) {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T)
    {i : Fin 4} (hi : i ≠ 0) :
    D.boundaryNeighbour C (T := ρ.smulFlag g T) (D.isBoundaryFlag_smulFlag.2 hT) hi =
      ρ.smulFlag g (D.boundaryNeighbour C hT hi) := by
  obtain ⟨h1, h2, h3⟩ := D.boundaryNeighbour_spec C hT hi
  let _ := ρ.flagAction 3
  exact (D.eq_boundaryNeighbour C _ hi (D.isBoundaryFlag_smulFlag.2 h1)
    (fun e => h2 (MulAction.injective g e))
    fun j hj hji => congrArg (g • ·) (h3 j hj hji)).symm

/-- The pairing of the faces of the pieces. -/
def pairing : D.Piece × Fin 4 → D.Piece × Fin 4
  | (.inl q, i) =>
    open Classical in
    if h : i = 0 ∧ D.IsBoundaryFlag (ρ.orbitRep q.1) then (.inr ⟨q.1, h.2⟩, i)
    else (D.keptPiece (neighbour C (ρ.orbitRep q.1) i) (D.isKeptFlag_neighbour C q.2 h), i)
  | (.inr q, i) =>
    if h : i = 0 then (.inl ⟨q.1, q.2.1⟩, i)
    else (D.conePiece _ (D.boundaryNeighbour_spec C q.2 h).1, i)

/-- Pairing keeps the numbers. -/
theorem snd_pairing (x : D.Piece × Fin 4) : (D.pairing C x).2 = x.2 := by
  obtain ⟨q | q, i⟩ := x <;> simp only [pairing] <;> split_ifs <;> rfl

/-- A boundary face is paired with its cone. -/
theorem pairing_keptPiece_zero {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) :
    D.pairing C (D.keptPiece T hT.1, 0) = (D.conePiece T hT, 0) := by
  rw [keptPiece, pairing, dif_pos ⟨rfl, D.isBoundaryFlag_orbitRep hT⟩]
  rfl

/-- Another face of a kept tetrahedron is paired with that of its neighbour. -/
theorem pairing_keptPiece {T : S.Tetrahedron} (hT : D.IsKeptFlag T) {i : Fin 4}
    (h : ¬(i = 0 ∧ D.IsBoundaryFlag T)) :
    D.pairing C (D.keptPiece T hT, i) =
      (D.keptPiece (neighbour C T i) (D.isKeptFlag_neighbour C hT h), i) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  have hn : ¬(i = 0 ∧ D.IsBoundaryFlag (ρ.orbitRep (ρ.tetrahedronOrbit T))) := fun hc =>
    h ⟨hc.1, hg ▸ D.isBoundaryFlag_smulFlag.2 hc.2⟩
  rw [keptPiece, pairing, dif_neg hn]
  refine Prod.ext (Eq.symm (D.keptPiece_congr
    (D.isKeptFlag_neighbour C (D.isKeptFlag_orbitRep hT) hn) g ?_)) rfl
  rw [← ρ.neighbour_smulFlag, hg]

/-- The base of a cone is paired with its boundary face. -/
theorem pairing_conePiece_zero {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) :
    D.pairing C (D.conePiece T hT, 0) = (D.keptPiece T hT.1, 0) := by
  rw [conePiece, pairing, dif_pos rfl]
  rfl

/-- A side of a cone is paired with that of the cone over the partner. -/
theorem pairing_conePiece {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {i : Fin 4} (hi : i ≠ 0) :
    D.pairing C (D.conePiece T hT, i) =
      (D.conePiece _ (D.boundaryNeighbour_spec C hT hi).1, i) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  rw [conePiece, pairing, dif_neg hi]
  refine Prod.ext (Eq.symm (D.conePiece_congr
    (D.boundaryNeighbour_spec C (D.isBoundaryFlag_orbitRep hT) hi).1 g ?_)) rfl
  rw [← D.boundaryNeighbour_smulFlag C g (D.isBoundaryFlag_orbitRep hT) hi]
  congr 1

/-- The pairing is mutual. -/
theorem pairing_pairing (x : D.Piece × Fin 4) : D.pairing C (D.pairing C x) = x := by
  obtain ⟨p, i⟩ := x
  rcases D.piece_eq p with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · by_cases h : i = 0 ∧ D.IsBoundaryFlag T
    · obtain ⟨rfl, hb⟩ := h
      rw [D.pairing_keptPiece_zero C hb, D.pairing_conePiece_zero C hb]
    · rw [D.pairing_keptPiece C hT h, D.pairing_keptPiece C]
      · simp only [neighbour_neighbour]
      · rintro ⟨rfl, hb⟩
        exact ((D.isBoundaryFlag_iff C).1 hb).2 ((neighbour_neighbour C T 0).symm ▸ hT)
  · by_cases hi : i = 0
    · subst hi
      rw [D.pairing_conePiece_zero C, D.pairing_keptPiece_zero C hT]
    · obtain ⟨h1, h2, h3⟩ := D.boundaryNeighbour_spec C hT hi
      rw [D.pairing_conePiece C hT hi, D.pairing_conePiece C h1 hi]
      exact Prod.ext (D.conePiece_congr hT 1 ((ρ.one_smulFlag T).trans
        (D.eq_boundaryNeighbour C h1 hi hT h2.symm fun j hj hji => (h3 j hj hji).symm))) rfl

/-- No face is paired with itself. -/
theorem pairing_ne (x : D.Piece × Fin 4) : D.pairing C x ≠ x := by
  obtain ⟨p, i⟩ := x
  rcases D.piece_eq p with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · by_cases h : i = 0 ∧ D.IsBoundaryFlag T
    · obtain ⟨rfl, hb⟩ := h
      rw [D.pairing_keptPiece_zero C hb]
      exact fun e => Sum.inr_ne_inl (congrArg Prod.fst e)
    · rw [D.pairing_keptPiece C hT h]
      exact fun e => tetrahedronOrbit_neighbour_ne C T i
        (congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst e)))
  · by_cases hi : i = 0
    · subst hi
      rw [D.pairing_conePiece_zero C]
      exact fun e => Sum.inl_ne_inr (congrArg Prod.fst e)
    · rw [D.pairing_conePiece C hT hi]
      exact fun e => D.tetrahedronOrbit_boundaryNeighbour_ne C hT hi
        (congrArg Subtype.val (Sum.inr.inj (congrArg Prod.fst e)))

/-- The numbering of the pieces. -/
def pieceEquiv : D.Piece ≃ Fin (Nat.card D.Piece) := Finite.equivFin _

/-- **The gluing of a drilling.** -/
def gluing : TetrahedralGluing (Fin (Nat.card D.Piece)) where
  partner f := Prod.map D.pieceEquiv id (D.pairing C (Prod.map D.pieceEquiv.symm id f))
  vertexMap _ := 1
  partner_partner f := by simp [Prod.map, D.pairing_pairing C]
  partner_ne f h := D.pairing_ne C (Prod.map D.pieceEquiv.symm id f) (by
    conv_rhs => rw [← h]
    simp [Prod.map])
  vertexMap_self f := by simp [Prod.map, D.snd_pairing C]
  vertexMap_partner _ := inv_one.symm

/-- The vertices at infinity: the apexes of the cones and the null first vertices. -/
def marked : Set (Fin (Nat.card D.Piece) × Fin 4) :=
  {x | x.2 = 0 ∧ Sum.elim (fun q => ∀ a ∈ (ρ.orbitRep q.1).vertex 0, quad (S.site a) = 0)
    (fun _ => True) (D.pieceEquiv.symm x.1)}

/-- Whether the first vertex is null does not depend on the translate. -/
theorem quad_vertex_zero_iff {g : G} {T : S.Tetrahedron} :
    (∀ a ∈ (ρ.smulFlag g T).vertex 0, quad (S.site a) = 0) ↔
      ∀ a ∈ T.vertex 0, quad (S.site a) = 0 := by
  simp only [smulFlag_vertex, Finset.smul_finset_def, Finset.forall_mem_image, ← ρ.rep_site,
    ρ.quad_rep]

/-- The first vertex of a kept piece is marked exactly when it is null. -/
theorem mem_marked_keptPiece {T : S.Tetrahedron} (hT : D.IsKeptFlag T) {c : Fin 4} :
    (D.pieceEquiv (D.keptPiece T hT), c) ∈ D.marked ↔
      c = 0 ∧ ∀ a ∈ T.vertex 0, quad (S.site a) = 0 := by
  simp only [marked, mem_ofPred_eq, Equiv.symm_apply_apply, keptPiece, Sum.elim_inl]
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  conv_rhs => rw [← hg, quad_vertex_zero_iff]

/-- The apex of a cone is marked. -/
theorem mem_marked_conePiece {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {c : Fin 4} :
    (D.pieceEquiv (D.conePiece T hT), c) ∈ D.marked ↔ c = 0 := by
  simp [marked, conePiece]

/-- Paired faces have the same vertices at infinity. -/
theorem marked_partner (f : Fin (Nat.card D.Piece) × Fin 4) {c : Fin 4} (hc : c ≠ f.2) :
    (f.1, c) ∈ D.marked ↔ (((D.gluing C).partner f).1, c) ∈ D.marked := by
  obtain ⟨t, i⟩ := f
  obtain ⟨p, rfl⟩ := D.pieceEquiv.surjective t
  simp only [gluing, Prod.map, id_eq, Equiv.symm_apply_apply]
  rcases D.piece_eq p with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · by_cases h : i = 0 ∧ D.IsBoundaryFlag T
    · obtain ⟨rfl, hb⟩ := h
      simp [D.pairing_keptPiece_zero C hb, D.mem_marked_keptPiece, D.mem_marked_conePiece,
        show c ≠ 0 from hc]
    · rw [D.pairing_keptPiece C hT h, D.mem_marked_keptPiece, D.mem_marked_keptPiece]
      refine and_congr_right fun h0 => ?_
      rw [neighbour_vertex C T (h0 ▸ hc)]
  · by_cases hi : i = 0
    · subst hi
      simp [D.pairing_conePiece_zero C, D.mem_marked_keptPiece, D.mem_marked_conePiece,
        show c ≠ 0 from hc]
    · rw [D.pairing_conePiece C hT hi, D.mem_marked_conePiece, D.mem_marked_conePiece]

/-- The glued point of a barycentric point of a kept tetrahedron. -/
def keptPoint (T : S.Tetrahedron) (hT : D.IsKeptFlag T) (x : Splx 3) : (D.gluing C).space :=
  Quot.mk _ ⟨D.pieceEquiv (D.keptPiece T hT), x⟩

/-- The glued point of a barycentric point of a cone. -/
def conePoint (T : S.Tetrahedron) (hT : D.IsBoundaryFlag T) (x : Splx 3) : (D.gluing C).space :=
  Quot.mk _ ⟨D.pieceEquiv (D.conePiece T hT), x⟩

/-- On a boundary face the tetrahedron and the cone give one point. -/
theorem keptPoint_eq_conePoint {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {x : Splx 3}
    (hx : x 0 = 0) : D.keptPoint C T hT.1 x = D.conePoint C T hT x :=
  Quot.sound ⟨0, hx, by simp [gluing, D.pairing_keptPiece_zero C hT], fun _ => rfl⟩

/-- Kept tetrahedra with a common face give one point there. -/
theorem keptPoint_eq_of_agree {T V : S.Tetrahedron} (hT : D.IsKeptFlag T) (hV : D.IsKeptFlag V)
    {x : Splx 3} {i : Fin 4} (hx : x i = 0) (h : ∀ j, j ≠ i → V.vertex j = T.vertex j) :
    D.keptPoint C T hT x = D.keptPoint C V hV x := by
  rcases eq_or_ne V T with rfl | hne
  · rfl
  obtain rfl := eq_neighbour C hne h
  refine Quot.sound ⟨i, hx, ?_, fun _ => rfl⟩
  simp [gluing, D.pairing_keptPiece C hT
    (fun hc => ((D.isBoundaryFlag_iff C).1 hc.2).2 (hc.1 ▸ hV))]

/-- Cones over faces with a common edge give one point there. -/
theorem conePoint_eq_of_agree {T V : S.Tetrahedron} (hT : D.IsBoundaryFlag T)
    (hV : D.IsBoundaryFlag V) {x : Splx 3} {i : Fin 4} (hi : i ≠ 0) (hx : x i = 0)
    (h : ∀ j, j ≠ 0 → j ≠ i → V.vertex j = T.vertex j) :
    D.conePoint C T hT x = D.conePoint C V hV x := by
  rcases eq_or_ne V T with rfl | hne
  · rfl
  obtain rfl := D.eq_boundaryNeighbour C hT hi hV hne h
  exact Quot.sound ⟨i, hx, by simp [gluing, D.pairing_conePiece C hT hi], fun _ => rfl⟩

omit [DecidableEq ι] in
/-- Across a boundary step the first vertices at which the weights are positive agree, and the
step is trivial or crosses an edge at which the weight vanishes. -/
theorem BoundaryStep.eq_or_exists {σ : Finset (Finset ι)} {T V : S.Tetrahedron} {x : Splx 3}
    (h : D.BoundaryStep σ T V) (hσ : ∀ j, j ≠ 0 → x j ≠ 0 → T.vertex j ∈ σ) (C : S.Centres) :
    T = V ∨ ∃ i, i ≠ 0 ∧ x i = 0 ∧ ∀ j, j ≠ 0 → j ≠ i → V.vertex j = T.vertex j := by
  obtain ⟨hT, hV, -, hσV, i, hi, hj⟩ := h
  by_cases hx : x i = 0
  · exact .inr ⟨i, hi, hx, hj⟩
  have hall : ∀ j, j ≠ 0 → V.vertex j = T.vertex j := fun j hj0 => by
    rcases eq_or_ne j i with rfl | hji
    exacts [vertex_eq_of_mem_cells C (hσV (hσ j hj0 hx)), hj j hj0 hji]
  refine .inl (Flag.ext (funext fun j => ?_))
  rcases eq_or_ne j 0 with rfl | hj0
  exacts [(D.vertex_zero_eq_of_vertex_one_eq C hT hV (hall 1 (by decide))).symm, (hall j hj0).symm]

/-- **Linked cones give one point.** -/
theorem conePoint_eq_of_reflTransGen {σ : Finset (Finset ι)} {T V : S.Tetrahedron}
    (h : Relation.ReflTransGen (D.BoundaryStep σ) T V) {x : Splx 3}
    (hσ : ∀ j, j ≠ 0 → x j ≠ 0 → T.vertex j ∈ σ) (hT : D.IsBoundaryFlag T)
    (hV : D.IsBoundaryFlag V) : D.conePoint C T hT x = D.conePoint C V hV x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head U W hUW _ ih =>
    have hW := hUW.2.1
    refine Eq.trans ?_ (ih (fun j hj0 hj => ?_) hW)
    · rcases hUW.eq_or_exists D hσ C with rfl | ⟨i, hi, hx, hag⟩
      exacts [rfl, D.conePoint_eq_of_agree C hT hW hi hx hag]
    · rw [vertex_eq_of_mem_cells C (hUW.2.2.2.1 (hσ j hj0 hj))]
      exact hσ j hj0 hj

/-- **Linked kept tetrahedra give one point.** -/
theorem keptPoint_eq_of_step {σ : Finset (Finset ι)} {T V : S.Tetrahedron}
    (h : Relation.ReflTransGen (D.Step σ) T V) {x : Splx 3}
    (hσ : ∀ j, x j ≠ 0 → T.vertex j ∈ σ) (hT : D.IsKeptFlag T) (hV : D.IsKeptFlag V) :
    D.keptPoint C T hT x = D.keptPoint C V hV x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head U W hUW _ ih =>
    have hsub : σ ⊆ W.cells := hUW.elim (fun h => h.2.2.2.1) fun h => h.2.2.2.1
    have hW : D.IsKeptFlag W := hUW.elim (fun h => h.2.1) fun h => h.2.1.1
    have hag : ∀ j, x j ≠ 0 → W.vertex j = U.vertex j := fun j hj =>
      vertex_eq_of_mem_cells C (hsub (hσ j hj))
    refine Eq.trans ?_ (ih (fun j hj => (hag j hj).symm ▸ hσ j hj) hW)
    rcases hUW with ⟨-, -, -, -, i, hi⟩ | hb
    · by_cases hx : x i = 0
      · exact D.keptPoint_eq_of_agree C hT hW hx hi
      · obtain rfl : W = U := Flag.ext (funext fun j => by
          rcases eq_or_ne j i with rfl | hj
          exacts [hag j hx, hi j hj])
        rfl
    rcases hb.eq_or_exists D (fun j _ => hσ j) C with rfl | ⟨i, hi, hx, hj⟩
    · rfl
    by_cases h0 : x 0 = 0
    · rw [D.keptPoint_eq_conePoint C hb.1 h0, D.keptPoint_eq_conePoint C hb.2.1 h0,
        D.conePoint_eq_of_agree C hb.1 hb.2.1 hi hx hj]
    · refine D.keptPoint_eq_of_agree C hT hW hx fun j hji => ?_
      rcases eq_or_ne j 0 with rfl | hj0
      exacts [hag 0 h0, hj j hj0 hji]

end Hyperbolic.SiteCells.Sites.Action.Drilling
