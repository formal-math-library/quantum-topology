/-
Every fundamental shadow link complement has octahedral splittings.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.OctahedralStructure
import Canon.Lemmas.KnotResurgence.OctahedralSplitting.Proofs.TorusCusps
import Canon.Lemmas.KnotResurgence.OctahedralSplitting.Proofs.Uniqueness
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.FaceTable
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The complement of a fundamental shadow link is split into octahedra

Each of the two octahedra of a block has four faces that are truncation triangles, glued to those of
other blocks as the link says, and four hexagons, glued to the other octahedron of the block.  Cut
around a diagonal, an octahedron gives four tetrahedra, each with a triangle and a hexagon as outer
sides.  Numbered so that the equators turn oppositely in the two layers, they form an oriented ideal
triangulation.

## Main results

* `FundamentalShadowLink.exists_isOctahedralSplitting`: there is an octahedral splitting for every
  choice of the diagonals, only one up to isomorphism; its cusps are tori and it triangulates the
  complement of the link.
-/

noncomputable section

open Finset Equiv TuraevViro FurtherProofs.HaydenSundberg SpineCalculus

namespace FundamentalShadowLink

namespace OctahedralGluing

/-- Every gluing of finitely many tetrahedra with odd vertex maps is that of an oriented ideal
triangulation. -/
theorem exists_isOrientedIdeal {τ : Type} [Fintype τ] (G : TetrahedralGluing τ)
    (h : ∀ s, Perm.sign (G.vertexMap s) = -1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (e : T.Tet ≃ τ),
      T.IsOrientedIdeal ∧ ∀ t a, e (T.neighbourSide t a).1 = (G.partner (e t, a)).1 ∧
        T.gluingPerm t a = G.vertexMap (e t, a) := by
  let e := Fintype.equivFin τ
  have hp (i : Fin (Fintype.card τ)) (a : Fin 4) :
      (e.symm (e (G.partner (e.symm i, a)).1), G.vertexMap (e.symm i, a) a) =
        G.partner (e.symm i, a) := by
    rw [e.symm_apply_apply, G.vertexMap_self (e.symm i, a)]
  let F : FaceTable (Fintype.card τ) :=
    { neighbour := fun i a => e (G.partner (e.symm i, a)).1
      perm := fun i a => G.vertexMap (e.symm i, a)
      neighbour_neighbour := fun i a => by rw [hp, G.partner_partner, e.apply_symm_apply]
      perm_neighbour := fun i a => by rw [hp, G.vertexMap_partner]; rfl
      ne_self := fun i a h => G.partner_ne (e.symm i, a) <| by
        rw [← hp i a]
        exact Prod.ext (congrArg e.symm h.1) h.2 }
  refine ⟨_, _, F.triangulation, e.symm, F.isOrientedIdeal_triangulation fun i a => h _,
    fun t a => ⟨?_, F.gluingPerm_triangulation t a⟩⟩
  rw [F.neighbourSide_triangulation t a]
  exact e.symm_apply_apply _

/-- The strands of a face of the octahedron: of the truncation triangle at a corner, or of the
hexagon opposite to it, each told by one of the other corners. -/
def faceStrand (F : Fin 4 × Bool) (c : Fin 4) : Fin 6 :=
  if F.2 then strandBetween F.1 c else strandBetween F.1 c + 3

/-- The vertices of the `k`th tetrahedron around the diagonal `d`, the neighbours on the equator in
the order given by `s`. -/
def vertices (d : Fin 3) (s : Bool) (k : Fin 4) : Fin 4 → Fin 6 :=
  let p : Fin 6 := Fin.castLE (by decide) d
  ![p, p + 3, equator p (if s then k else k + 1), equator p (if s then k + 1 else k)]

/-- Every face is a side of one of the four tetrahedra, off an end of the diagonal. -/
theorem exists_numbering : ∀ (d : Fin 3) (s : Bool) (F : Fin 4 × Bool),
    ∃ (k : Fin 4) (χ : Perm (Fin 4)), (χ F.1 = 0 ∨ χ F.1 = 1) ∧
      (∀ c, c ≠ F.1 → vertices d s k (χ c) = faceStrand F c) ∧
        Perm.sign χ = if xor (xor s F.2) (d = 1) then 1 else -1 := by
  decide +kernel

/-- A face is determined by its strands. -/
theorem eq_of_faceStrand : ∀ F F' : Fin 4 × Bool,
    (∀ c, c ≠ F.1 → ∃ c', c' ≠ F'.1 ∧ faceStrand F' c' = faceStrand F c) → F = F' := by
  decide +kernel

/-- The tetrahedron at a face of the octahedron. -/
def tet (d : Fin 3) (s : Bool) (F : Fin 4 × Bool) : Fin 4 :=
  (exists_numbering d s F).choose

/-- The vertices of that tetrahedron at the corners of the face. -/
def place (d : Fin 3) (s : Bool) (F : Fin 4 × Bool) : Perm (Fin 4) :=
  (exists_numbering d s F).choose_spec.choose

variable (d : Fin 3) (s : Bool)

theorem place_apex (F : Fin 4 × Bool) : place d s F F.1 = 0 ∨ place d s F F.1 = 1 :=
  (exists_numbering d s F).choose_spec.choose_spec.1

theorem vertices_place (F : Fin 4 × Bool) {c : Fin 4} (hc : c ≠ F.1) :
    vertices d s (tet d s F) (place d s F c) = faceStrand F c :=
  (exists_numbering d s F).choose_spec.choose_spec.2.1 c hc

theorem sign_place (F : Fin 4 × Bool) :
    Perm.sign (place d s F) = if xor (xor s F.2) (d = 1) then 1 else -1 :=
  (exists_numbering d s F).choose_spec.choose_spec.2.2

theorem inner_ne : ∀ s b : Bool, ¬((if xor s b then 3 else 2 : Fin 4) = 0 ∨
    (if xor s b then 3 else 2 : Fin 4) = 1) := by
  decide

theorem inner_injective : ∀ s b b' : Bool,
    (if xor s b then 3 else 2 : Fin 4) = (if xor s b' then 3 else 2) → b = b' := by
  decide

/-- The sides of the four tetrahedra of an octahedron: its faces, and the sides towards the next
and the previous tetrahedron. -/
def side : (Fin 4 × Bool) ⊕ (Fin 4 × Bool) ≃ Fin 4 × Fin 4 :=
  Equiv.ofBijective (Sum.elim (fun F => (tet d s F, place d s F F.1))
    fun x => (x.1, if xor s x.2 then 3 else 2)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
    rintro (F | ⟨k, b⟩) (F' | ⟨k', b'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · refine congrArg Sum.inl (eq_of_faceStrand F F' fun c hc => ?_)
      have hne : (place d s F').symm (place d s F c) ≠ F'.1 := by
        rw [ne_eq, Equiv.symm_apply_eq, ← h.2]
        exact (place d s F).injective.ne hc
      exact ⟨_, hne, by rw [← vertices_place d s F' hne, Equiv.apply_symm_apply, ← h.1,
        vertices_place d s F hc]⟩
    · exact (inner_ne s b' (h.2 ▸ place_apex d s F)).elim
    · exact (inner_ne s b (h.2 ▸ place_apex d s F')).elim
    · rw [h.1, inner_injective s b b' h.2]

variable {g : ℕ} (D : FundamentalShadowLink g) (d : Fin g × Bool → Fin 3)

/-- The order of the equator that makes the tetrahedra of an octahedron positive. -/
def order (q : Fin g × Bool) : Bool :=
  xor q.2 (d q = 1)

/-- The octahedron and its face beyond a face. -/
def beyond (q : Fin g × Bool) (F : Fin 4 × Bool) : (Fin g × Bool) × (Fin 4 × Bool) :=
  if F.2 then (((D.partner (q.1, F.1)).1, D.layerAcross (q.1, F.1) q.2),
    (D.partner (q.1, F.1)).2, true) else ((q.1, !q.2), F)

/-- The map of corners across a face. -/
def corners (q : Fin g × Bool) (F : Fin 4 × Bool) : Perm (Fin 4) :=
  if F.2 then D.gluing (q.1, F.1) else 1

/-- The octahedron with a side of one of its tetrahedra. -/
def sides : (Fin g × Bool) × ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)) ≃
    ((Fin g × Bool) × Fin 4) × Fin 4 :=
  (Equiv.prodShear (Equiv.refl _) fun q => side (d q) (order d q)).trans
    (Equiv.prodAssoc _ _ _).symm

/-- The side beyond a side. -/
def across : (Fin g × Bool) × ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)) →
    (Fin g × Bool) × ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))
  | (q, .inl F) => ((beyond D q F).1, .inl (beyond D q F).2)
  | (q, .inr x) => (q, .inr (if x.2 then x.1 + 1 else x.1 - 1, !x.2))

/-- The map of vertices across a side. -/
def vertexMap : (Fin g × Bool) × ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)) → Perm (Fin 4)
  | (q, .inl F) => place (d (beyond D q F).1) (order d (beyond D q F).1) (beyond D q F).2 *
      corners D q F * (place (d q) (order d q) F)⁻¹
  | (_, .inr _) => swap 2 3

theorem beyond_beyond (q : Fin g × Bool) (F : Fin 4 × Bool) :
    beyond D (beyond D q F).1 (beyond D q F).2 = (q, F) := by
  obtain ⟨v, l⟩ := q
  obtain ⟨i, b⟩ := F
  cases b
  · simp [beyond]
  · have h : D.layerAcross (D.partner (v, i)) (D.layerAcross (v, i) l) = l := by
      simp only [layerAcross, D.gluing_partner, Equiv.Perm.sign_inv]
      split_ifs <;> simp
    simp [beyond, D.partner_partner, h]

theorem corners_beyond (q : Fin g × Bool) (F : Fin 4 × Bool) :
    corners D (beyond D q F).1 (beyond D q F).2 = (corners D q F)⁻¹ := by
  obtain ⟨i, b⟩ := F
  cases b
  · simp [beyond, corners]
  · simp [beyond, corners, D.gluing_partner]

theorem corners_apply (q : Fin g × Bool) (F : Fin 4 × Bool) :
    corners D q F F.1 = (beyond D q F).2.1 := by
  obtain ⟨i, b⟩ := F
  cases b
  · simp [beyond, corners]
  · simpa [beyond, corners] using D.gluing_apply (q.1, i)

theorem sides_inl (q : Fin g × Bool) (F : Fin 4 × Bool) : sides d (q, .inl F) =
    ((q, tet (d q) (order d q) F), place (d q) (order d q) F F.1) :=
  rfl

theorem sides_inr (q : Fin g × Bool) (x : Fin 4 × Bool) : sides d (q, .inr x) =
    ((q, x.1), if xor (order d q) x.2 then 3 else 2) :=
  rfl

theorem swap_inner : ∀ s b : Bool, swap 2 3 (if xor s b then 3 else 2 : Fin 4) =
    if xor s !b then 3 else 2 := by
  decide

/-- The gluing of the tetrahedra that split the octahedra around the diagonals `d`. -/
def splitting : TetrahedralGluing ((Fin g × Bool) × Fin 4) where
  partner s := sides d (across D ((sides d).symm s))
  vertexMap s := vertexMap D d ((sides d).symm s)
  partner_partner s := by
    obtain ⟨⟨q, F | ⟨k, b⟩⟩, rfl⟩ := (sides d).surjective s
    · simp [across, beyond_beyond]
    · cases b <;> simp [across]
  partner_ne s h := by
    obtain ⟨⟨q, ⟨i, b⟩ | ⟨k, b⟩⟩, rfl⟩ := (sides d).surjective s <;>
      rw [Equiv.symm_apply_apply] at h <;> have h := (sides d).injective h
    · cases b
      · simp [across, beyond, Prod.ext_iff] at h
      · simp only [across, beyond, Prod.mk.injEq, Sum.inl.injEq, if_true] at h
        exact D.partner_ne (q.1, i) (Prod.ext (Prod.ext_iff.1 h.1).1 h.2.1)
    · simp [across] at h
  vertexMap_self s := by
    obtain ⟨⟨q, F | x⟩, rfl⟩ := (sides d).surjective s <;> rw [Equiv.symm_apply_apply]
    · simp only [vertexMap, across, sides_inl, Perm.mul_apply, Perm.coe_inv,
        Equiv.symm_apply_apply, corners_apply]
    · exact swap_inner _ _
  vertexMap_partner s := by
    obtain ⟨⟨q, F | ⟨k, b⟩⟩, rfl⟩ := (sides d).surjective s
    · simp only [Equiv.symm_apply_apply, across, vertexMap, corners_beyond, beyond_beyond,
        mul_inv_rev, inv_inv, mul_assoc]
    · simp [across, vertexMap]

theorem partner_inl (q : Fin g × Bool) (F : Fin 4 × Bool) :
    (splitting D d).partner (sides d (q, .inl F)) =
      sides d ((beyond D q F).1, .inl (beyond D q F).2) := by
  simp [splitting, across]

theorem partner_inr (q : Fin g × Bool) (x : Fin 4 × Bool) :
    (splitting D d).partner (sides d (q, .inr x)) =
      sides d (q, .inr (if x.2 then x.1 + 1 else x.1 - 1, !x.2)) := by
  simp [splitting, across]

theorem vertexMap_side (x : (Fin g × Bool) × ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) :
    (splitting D d).vertexMap (sides d x) = vertexMap D d x := by
  simp [splitting]

/-- All gluings reverse the orientation given by the numberings. -/
theorem sign_vertexMap (s : ((Fin g × Bool) × Fin 4) × Fin 4) :
    Perm.sign ((splitting D d).vertexMap s) = -1 := by
  obtain ⟨⟨⟨v, l⟩, ⟨i, b⟩ | x⟩, rfl⟩ := (sides d).surjective s <;> rw [vertexMap_side]
  · have h (q : Fin g × Bool) (F : Fin 4 × Bool) : Perm.sign (place (d q) (order d q) F) =
        if xor q.2 F.2 then 1 else -1 := by
      rw [sign_place, order]
      congr 2
      cases q.2 <;> cases F.2 <;> cases decide (d q = 1) <;> rfl
    simp only [vertexMap, Perm.sign_mul, Perm.sign_inv, h]
    cases b
    · cases l <;> simp [beyond, corners]
    · rcases Int.units_eq_one_or (Perm.sign (D.gluing (v, i))) with e | e <;>
        cases l <;> simp [beyond, corners, layerAcross, e]
  · exact Perm.sign_swap (by decide)

/-- The strands on a face, read in the tetrahedron there. -/
theorem image_vertices (d : Fin 3) (s : Bool) (F : Fin 4 × Bool) :
    (univ.erase (place d s F F.1)).image (vertices d s (tet d s F)) =
      (univ.erase F.1).image (faceStrand F) := by
  rw [show univ.erase (place d s F F.1) = (univ.erase F.1).image (place d s F) by
    rw [image_erase (place d s F).injective, image_univ_equiv], image_image]
  exact image_congr fun c hc => vertices_place d s F (mem_erase.1 (mem_coe.1 hc)).1

/-- Neighbours around the diagonal have the vertices of their common side in common. -/
theorem vertices_inner : ∀ (d : Fin 3) (s : Bool) (k : Fin 4) (b : Bool) (c : Fin 4),
    c ≠ (if xor s b then 3 else 2) →
      vertices d s (if b then k + 1 else k - 1) (swap 2 3 c) = vertices d s k c := by
  decide +kernel

/-- The numbers of the vertices of a tetrahedron of an octahedron. -/
def numbers (s : Bool) : Perm (Fin 4) :=
  if s then 1 else swap 2 3

theorem vertices_numbers : ∀ (d : Fin 3) (s : Bool) (k a : Fin 4),
    row d k ((numbers s).symm a) = vertices d s k a := by
  decide +kernel

theorem numbers_eq_iff : ∀ (s : Bool) (m : Fin 4),
    (numbers s m = 0 ∨ numbers s m = 1) ↔ m = 0 ∨ m = 1 := by
  decide

/-- The vertices of a tetrahedron at a face and of the one beyond it. -/
theorem vertices_beyond (q : Fin g × Bool) (F : Fin 4 × Bool) {c : Fin 4} (hc : c ≠ F.1) :
    vertices (d (beyond D q F).1) (order d (beyond D q F).1)
        (tet (d (beyond D q F).1) (order d (beyond D q F).1) (beyond D q F).2)
        (vertexMap D d (q, .inl F) (place (d q) (order d q) F c)) =
      faceStrand (beyond D q F).2 (corners D q F c) := by
  simp only [vertexMap, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  refine vertices_place _ _ _ fun h => hc ?_
  rw [← corners_apply] at h
  exact (corners D q F).injective h

end OctahedralGluing

open OctahedralGluing in
/-- Octahedral splittings exist for every choice of a diagonal in each octahedron. -/
theorem exists_octahedralData {g : ℕ} (D : FundamentalShadowLink g) (d : Fin g × Bool → Fin 3) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M)
      (O : OctahedralData D T fun _ => Complex.I), O.diag = d := by
  obtain ⟨M, hM, T, e, hT, he⟩ := exists_isOrientedIdeal (splitting D d) (sign_vertexMap D d)
  have hstrand (t : T.Tet) (a : Fin 4) : placedStrand d (e t) (numbers (order d (e t).1)) a =
      vertices (d (e t).1) (order d (e t).1) (e t).2 a :=
    vertices_numbers _ _ _ _
  have hside (t : T.Tet) (m : Fin 4) : (univ.erase m).image (row (d (e t).1) (e t).2) =
      (univ.erase (numbers (order d (e t).1) m)).image
        (vertices (d (e t).1) (order d (e t).1) (e t).2) := by
    generalize order d (e t).1 = s
    generalize d (e t).1 = p
    generalize (e t).2 = k
    revert p k s m
    decide +kernel
  have houter (t : T.Tet) {a : Fin 4} (ha : a = 0 ∨ a = 1) : ∃ F,
      (e t).2 = tet (d (e t).1) (order d (e t).1) F ∧
      a = place (d (e t).1) (order d (e t).1) F F.1 ∧
      (e (T.neighbourSide t a).1).1 = (beyond D (e t).1 F).1 ∧
      ∀ c, c ≠ F.1 → vertices (d (e (T.neighbourSide t a).1).1)
          (order d (e (T.neighbourSide t a).1).1) (e (T.neighbourSide t a).1).2
          (T.gluingPerm t a (place (d (e t).1) (order d (e t).1) F c)) =
        faceStrand (beyond D (e t).1 F).2 (corners D (e t).1 F c) := by
    obtain ⟨hn, hp⟩ := he t a
    obtain ⟨⟨q, F | x⟩, hx⟩ := (sides d).surjective (e t, a)
    · rw [← hx, vertexMap_side] at hp
      rw [← hx, partner_inl, sides_inl] at hn
      rw [sides_inl, Prod.mk.injEq] at hx
      obtain ⟨ht, rfl⟩ := hx
      refine ⟨F, by rw [← ht], by rw [← ht], by rw [hn, ← ht], fun c hc => ?_⟩
      rw [hn, hp, ← ht]
      exact vertices_beyond D d q F hc
    · rw [sides_inr, Prod.mk.injEq] at hx
      exact (inner_ne _ _ (hx.2 ▸ ha)).elim
  refine ⟨M, hM, T, ⟨hT, e, d, fun t => numbers (order d (e t).1), fun t => ?_,
    fun t m h0 h1 => ?_, fun t m i hm hi => ?_, fun t m hm hs => ?_⟩, rfl⟩
  · have : ∀ s : Bool, (leadingEdge (numbers s)).parameterIndex = 0 := by decide +kernel
    rw [this]
    rfl
  · set a := numbers (order d (e t).1) m with ha
    have ha' : ¬(a = 0 ∨ a = 1) := fun h => by
      have := (numbers_eq_iff _ _).1 h
      tauto
    obtain ⟨hn, hp⟩ := he t a
    obtain ⟨⟨q, F | x⟩, hx⟩ := (sides d).surjective (e t, a)
    · rw [sides_inl, Prod.mk.injEq] at hx
      exact (ha' (hx.2 ▸ place_apex _ _ F)).elim
    · rw [← hx, vertexMap_side] at hp
      rw [← hx, partner_inr, sides_inr] at hn
      rw [sides_inr, Prod.mk.injEq] at hx
      refine ⟨by rw [hn, ← hx.1], fun b hb => ?_⟩
      rw [hstrand, hstrand, hn, hp, ← hx.1]
      exact vertices_inner _ _ _ _ _ (hx.2 ▸ hb)
  · obtain ⟨F, hk, ha, ho, hv⟩ := houter t ((numbers_eq_iff (order d (e t).1) m).2 hm)
    rw [hside, ha, hk, image_vertices] at hi
    obtain rfl : F = (i, true) := eq_of_faceStrand F (i, true) fun c hc => by
      obtain ⟨c', hc', h⟩ := mem_image.1 (hi ▸ mem_image_of_mem _
        (mem_erase.2 ⟨hc, mem_univ c⟩) : faceStrand F c ∈ strandsAt i)
      exact ⟨c', (mem_erase.1 hc').1, h⟩
    refine ⟨ho, fun b hb c hc h => ?_⟩
    obtain ⟨c', rfl⟩ := (place (d (e t).1) (order d (e t).1) (i, true)).surjective b
    have hc' : c' ≠ i := fun h => hb (by rw [ha, h])
    rw [hstrand, hk, vertices_place _ _ _ hc'] at h
    rw [hstrand, hv c' hc', strandBetween_injective i c' c hc' hc h]
    rfl
  · obtain ⟨⟨i, _ | _⟩, hk, ha, ho, hv⟩ := houter t ((numbers_eq_iff (order d (e t).1) m).2 hm)
    · refine ⟨ho, fun b hb => ?_⟩
      obtain ⟨c, rfl⟩ := (place (d (e t).1) (order d (e t).1) (i, false)).surjective b
      have hc : c ≠ i := fun h => hb (by rw [ha, h])
      rw [hstrand, hstrand, hv c hc, hk, vertices_place _ _ _ hc]
      rfl
    · refine (hs i ?_).elim
      rw [hside, ha, hk, image_vertices]
      rfl

/-- The complement of the cusp tori of an octahedral splitting is the complement of the link. -/
theorem IsOctahedralSplitting.nonempty_homeomorph {g : ℕ} {D : FundamentalShadowLink g}
    {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
    (h : D.IsOctahedralSplitting T z) : Nonempty (↥(⋃ h, T.cuspTorus h)ᶜ ≃ₜ ↥D.linkᶜ) := by
  obtain ⟨σ⟩ := FurtherTheory.nonempty_splitOctahedra D T z h
  obtain ⟨Y⟩ := D.eventually_nonempty_blockModel.self_of_nhds
  obtain ⟨Ψ, -⟩ := σ.exists_homeomorph Y h.1.1
  have e : Hyperbolic.deformedLinkVolume.cusps D.link 0 = D.link := by
    ext x
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, rfl⟩⟩
  exact ⟨(Ψ.trans Y.toSpace.symm).trans (Homeomorph.setCongr (congrArg _ e))⟩

/-- **The complement of a fundamental shadow link is split into regular ideal octahedra.**  For
every choice `d` of a diagonal in each of the `2 g` octahedra there is an ideal triangulation that
cuts them around these diagonals.  Its cusps are tori, without them its space is the complement of
the link, and every octahedral splitting with the diagonals `d` is isomorphic to it. -/
theorem exists_isOctahedralSplitting {g : ℕ} (D : FundamentalShadowLink g)
    (d : Fin g × Bool → Fin 3) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (z : T.Tet → ℂ),
      D.IsOctahedralSplitting T z ∧ T.IsTorusCusped ∧
      Nonempty (↥(⋃ h, T.cuspTorus h)ᶜ ≃ₜ ↥D.linkᶜ) ∧ (∃ O : OctahedralData D T z, O.diag = d) ∧
      ∀ {M' : Type*} [TopologicalSpace M'] (T' : GluedTetrahedra M') (z' : T'.Tet → ℂ)
        (O' : OctahedralData D T' z'), O'.diag = d →
          Nonempty (Published3.TriangulationIso T T') := by
  obtain ⟨M, hM, T, O, rfl⟩ := D.exists_octahedralData d
  exact ⟨M, hM, T, _, O.isOctahedralSplitting, O.isOctahedralSplitting.isTorusCusped,
    O.isOctahedralSplitting.nonempty_homeomorph, ⟨O, rfl⟩,
    fun T' z' O' h => O.nonempty_triangulationIso O' h.symm⟩

end FundamentalShadowLink

end
