import Canon.CombinatorialMap.Basic
import Canon.Other.Proofs.Manifold.Surface.PolygonGluing

/-!
# Polygon gluings are combinatorial maps

A polygon gluing is a closed oriented surface cut into polygons along edges, and so is the official
`CombinatorialMapB`. The darts are the oriented edges: the one with a dart's edge, leaving the
vertex at which the dart starts. The official `flip` is the reversal of oriented edges, `rot` turns
about the initial point against `Canon.PolygonGluing.aroundVertex`, and the walk `rot⁻¹ * flip`
around a face is the passage to the next side of the polygon. Every finite combinatorial map arises,
up to the names of its darts and cells.

## Main results

* `Published2.Links.PolygonGluing.toMap`: the combinatorial map of a polygon gluing.
* `Published2.Links.PolygonGluing.exists_toMap_equiv`: every combinatorial map arises.
-/

open Equiv.Perm

noncomputable section

namespace Published2.Links.PolygonGluing

open Canon

/-- Turning the elements of `Fin n` by one step carries each to each other one. -/
theorem exists_finRotate_pow_eq {n : ℕ} (i j : Fin n) : ∃ k : ℕ, (finRotate n ^ k) i = j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have h (k : ℕ) : ((finRotate n ^ k) i : ℕ) = (i + k) % n := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt]
    | succ k ih => rw [pow_succ', mul_apply, finRotate_apply, Fin.val_add, ih]; simp [add_assoc]
  refine ⟨n + j - i, Fin.ext ?_⟩
  rw [h, show (i : ℕ) + (n + j - i) = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

variable (G : PolygonGluing)

/-- The side reached from a side of a polygon by going on a number of times. -/
theorem next_pow_side (p : G.Face) (i : Fin (G.numSides p)) (k : ℕ) :
    (G.next ^ k) (G.side ⟨p, i⟩) = G.side ⟨p, (finRotate _ ^ k) i⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply, ih, PolygonGluing.next_side, ← mul_apply, ← pow_succ']

/-- Two oriented edges run along the same polygon exactly if one passes from one to the other by
going on to the next side. -/
theorem sameCycle_next_iff (d d' : G.Edge × Bool) :
    G.next.SameCycle d d' ↔ (G.side.symm d).1 = (G.side.symm d').1 := by
  obtain ⟨⟨p, i⟩, rfl⟩ := G.side.surjective d
  obtain ⟨⟨q, j⟩, rfl⟩ := G.side.surjective d'
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    rw [next_pow_side, G.side.apply_eq_iff_eq] at hk
    exact congrArg Sigma.fst hk
  · rintro rfl
    obtain ⟨k, rfl⟩ := exists_finRotate_pow_eq i j
    exact ⟨k, by rw [zpow_natCast, next_pow_side]⟩

/-- The combinatorial map of a polygon gluing. Its darts are the oriented edges. -/
def toMap : CombinatorialMapB (G.Edge × Bool) G.Vertex G.Edge G.Face where
  rot := G.aroundVertex⁻¹
  flip := G.reverse
  vert := G.origin
  edge := Prod.fst
  face d := (G.side.symm d).1
  flip_flip d := by simp
  flip_ne d h := by simpa using congrArg Prod.snd h
  vert_surjective := Quotient.exists_rep
  edge_surjective e := ⟨(e, true), rfl⟩
  face_surjective p := ⟨G.side ⟨p, 0, G.numSides_pos p⟩, by simp⟩
  vert_eq_iff d d' := Quotient.eq.trans sameCycle_inv.symm
  edge_eq_iff := by
    rintro ⟨e, a⟩ ⟨e', b⟩
    cases a <;> cases b <;> simp [eq_comm]
  face_eq_iff d d' := by
    have h : G.aroundVertex⁻¹⁻¹ * G.reverse = G.next := by
      ext1 d
      simp [PolygonGluing.aroundVertex]
    rw [h, sameCycle_next_iff]

section Converse

variable {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- A dart that is an end of the given edge. -/
def dartOf (e : E) : D := Function.surjInv M.edge_surjective e

theorem edge_dartOf (e : E) : M.edge (dartOf M e) = e := Function.surjInv_eq _ e

open Classical in
/-- A dart is an edge with an orientation: one of the two darts of each edge is singled out. -/
def dartEquiv : D ≃ E × Bool where
  toFun d := (M.edge d, decide (d = dartOf M (M.edge d)))
  invFun x := cond x.2 (dartOf M x.1) (M.flip (dartOf M x.1))
  left_inv d := by
    by_cases h : d = dartOf M (M.edge d)
    · simp [← h]
    · have h' := ((M.edge_eq_iff d _).1 (edge_dartOf M (M.edge d)).symm).resolve_left (Ne.symm h)
      change cond (decide _) _ _ = d
      rw [decide_eq_false h, cond_false, h', M.flip_flip]
  right_inv := by
    rintro ⟨e, b⟩
    have h : M.edge (M.flip (dartOf M e)) = e := by
      rw [← (M.edge_eq_iff (dartOf M e) _).2 (.inr rfl), edge_dartOf]
    cases b
    · simp [h, M.flip_ne]
    · simp [edge_dartOf]

/-- The opposite dart is the same edge with the other orientation. -/
theorem dartEquiv_flip (d : D) :
    dartEquiv M (M.flip d) = ((dartEquiv M d).1, !(dartEquiv M d).2) := by
  obtain ⟨⟨e, b⟩, rfl⟩ := (dartEquiv M).symm.surjective d
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  cases b
  · exact M.flip_flip _
  · rfl

/-- The walk of a combinatorial map around its faces. -/
def walk : Equiv.Perm D := M.rot⁻¹ * M.flip

open Classical in
/-- The darts of a face, for a fixed enumeration of all darts. -/
def faceDarts (f : F) : Finset D :=
  haveI := Fintype.ofFinite D
  {d | M.face d = f}

theorem mem_faceDarts {f : F} {d : D} : d ∈ faceDarts M f ↔ M.face d = f := by
  simp [faceDarts]

/-- The walk goes once around each face. -/
theorem isCycleOn_walk (f : F) : (walk M).IsCycleOn (faceDarts M f : Set D) := by
  refine ⟨(walk M).bijOn fun {d} => ?_, fun d hd d' hd' => ?_⟩
  · rw [Finset.mem_coe, Finset.mem_coe, mem_faceDarts, mem_faceDarts,
      (M.face_eq_iff (walk M d) d).2 (sameCycle_apply_left.2 (.refl _ _))]
  · rw [Finset.mem_coe, mem_faceDarts] at hd hd'
    exact (M.face_eq_iff _ _).1 (hd.trans hd'.symm)

/-- A dart of the given face. -/
def base (f : F) : D := Function.surjInv M.face_surjective f

theorem base_mem (f : F) : base M f ∈ faceDarts M f :=
  (mem_faceDarts M).2 (Function.surjInv_eq _ f)

/-- The darts, numbered along the faces from the chosen ones. -/
def numbering : (Σ f : F, Fin (faceDarts M f).card) ≃ D :=
  Equiv.ofBijective (fun x => (walk M ^ (x.2 : ℕ)) (base M x.1)) <| by
    have hface (f : F) (n : ℕ) : M.face ((walk M ^ n) (base M f)) = f :=
      (mem_faceDarts M).1 (((isCycleOn_walk M f).1.mapsTo.perm_pow n) (base_mem M f))
    constructor
    · rintro ⟨f, i⟩ ⟨g, j⟩ h
      obtain rfl : f = g := by rw [← hface f i, ← hface g j]; exact congrArg M.face h
      have := ((isCycleOn_walk M f).pow_apply_eq_pow_apply (base_mem M f)).1 h
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
      rw [Fin.ext this]
    · intro d
      obtain ⟨n, hn, h⟩ := (isCycleOn_walk M _).exists_pow_eq (base_mem M _)
        ((mem_faceDarts M).2 (rfl : M.face d = _))
      exact ⟨⟨M.face d, n, hn⟩, h⟩

/-- The polygon gluing of a combinatorial map. -/
def ofMap : PolygonGluing where
  Face := F
  Edge := E
  fintypeFace :=
    haveI := Finite.of_surjective _ M.face_surjective
    Fintype.ofFinite F
  fintypeEdge :=
    haveI := Finite.of_surjective _ M.edge_surjective
    Fintype.ofFinite E
  decEqEdge := Classical.decEq E
  numSides f := (faceDarts M f).card
  numSides_pos f := Finset.card_pos.2 ⟨_, base_mem M f⟩
  side := (numbering M).trans (dartEquiv M)

/-- The darts as the oriented edges of the polygon gluing. -/
def ofMapDart : D ≃ (ofMap M).Edge × Bool := dartEquiv M

/-- Going on to the next side is the walk around the face. -/
theorem next_ofMapDart (d : D) : (ofMap M).next (ofMapDart M d) = ofMapDart M (walk M d) := by
  obtain ⟨⟨f, i⟩, rfl⟩ := (numbering M).surjective d
  refine ((ofMap M).next_side f i).trans (congrArg (dartEquiv M) ?_)
  change (walk M ^ (finRotate (faceDarts M f).card i : ℕ)) (base M f) =
    walk M ((walk M ^ (i : ℕ)) (base M f))
  have : NeZero (faceDarts M f).card := ⟨i.pos.ne'⟩
  rw [← mul_apply, ← pow_succ', (isCycleOn_walk M f).pow_apply_eq_pow_apply (base_mem M f),
    finRotate_apply, Fin.val_add]
  simp [Nat.ModEq]

/-- Reversing an oriented edge is passing to the opposite dart. -/
theorem reverse_ofMapDart (d : D) :
    (ofMap M).reverse (ofMapDart M d) = ofMapDart M (M.flip d) :=
  (dartEquiv_flip M d).symm

/-- Turning about a vertex is the rotation of the combinatorial map. -/
theorem rot_ofMapDart (d : D) : (toMap (ofMap M)).rot (ofMapDart M d) = ofMapDart M (M.rot d) := by
  change (ofMap M).aroundVertex⁻¹ _ = _
  rw [Equiv.Perm.inv_eq_iff_eq, PolygonGluing.aroundVertex, mul_apply, reverse_ofMapDart,
    next_ofMapDart, walk, mul_apply, M.flip_flip]
  exact congrArg _ (M.rot.symm_apply_apply d).symm

/-- The darts at one vertex are the oriented edges with one initial point. -/
theorem origin_ofMapDart_eq_iff (d d' : D) :
    (ofMap M).origin (ofMapDart M d) = (ofMap M).origin (ofMapDart M d') ↔
      M.vert d = M.vert d' := by
  have h : (toMap (ofMap M)).rot = (ofMapDart M).permCongrHom M.rot := by
    ext1 x
    obtain ⟨d, rfl⟩ := (ofMapDart M).surjective x
    simp [rot_ofMapDart, Equiv.permCongr_apply]
  refine ((toMap (ofMap M)).vert_eq_iff _ _).trans (Iff.trans ?_ (M.vert_eq_iff d d').symm)
  refine exists_congr fun n => ?_
  rw [h, ← map_zpow]
  simp [Equiv.permCongr_apply]

/-- The vertices as those of the polygon gluing. -/
def ofMapVertex : V ≃ (ofMap M).Vertex :=
  Equiv.ofBijective (fun v => (ofMap M).origin (ofMapDart M (Function.surjInv M.vert_surjective v)))
    ⟨fun v w h => by
      simpa [Function.surjInv_eq] using (origin_ofMapDart_eq_iff M _ _).1 h, fun x => by
      obtain ⟨y, rfl⟩ := (toMap (ofMap M)).vert_surjective x
      obtain ⟨d, rfl⟩ := (ofMapDart M).surjective y
      exact ⟨M.vert d, (origin_ofMapDart_eq_iff M _ _).2 (Function.surjInv_eq _ _)⟩⟩

/-- Every combinatorial map is that of a polygon gluing, up to the names of its darts, vertices,
edges and faces. -/
theorem exists_toMap_equiv : ∃ (G : PolygonGluing) (eD : D ≃ G.Edge × Bool) (eV : V ≃ G.Vertex)
    (eE : E ≃ G.Edge) (eF : F ≃ G.Face), ∀ d,
      (toMap G).rot (eD d) = eD (M.rot d) ∧ (toMap G).flip (eD d) = eD (M.flip d) ∧
        (toMap G).vert (eD d) = eV (M.vert d) ∧ (toMap G).edge (eD d) = eE (M.edge d) ∧
          (toMap G).face (eD d) = eF (M.face d) := by
  refine ⟨ofMap M, ofMapDart M, ofMapVertex M, .refl E, .refl F, fun d => ⟨rot_ofMapDart M d,
    reverse_ofMapDart M d, ?_, rfl, ?_⟩⟩
  · exact (origin_ofMapDart_eq_iff M _ _).2 (Function.surjInv_eq _ _).symm
  · obtain ⟨x, rfl⟩ := (numbering M).surjective d
    refine (congrArg Sigma.fst ((ofMap M).side.symm_apply_apply x)).trans ?_
    exact ((mem_faceDarts M).1 (((isCycleOn_walk M x.1).1.mapsTo.perm_pow _) (base_mem M x.1))).symm

end Converse

end Published2.Links.PolygonGluing
