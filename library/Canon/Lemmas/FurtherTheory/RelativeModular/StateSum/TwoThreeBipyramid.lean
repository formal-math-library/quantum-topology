/-
The points, edges and faces of a 2–3 H-move.
-/
import Canon.Lemmas.SpineCalculus.HMoves.Positivity
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CarriedTriangulation
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowCells

/-!
# The points, edges and faces of a 2–3 H-move

In a 2–3 H-move the five vertices of the bipyramid are five points, corners of old and new
tetrahedra alike, every corner is one before and after, the edges are kept with one more and
every face is kept but the one that the two old tetrahedra share, which gives way to three.

## Main results

* `SpineCalculus.TwoThreeHMove.cornerPoint_oldTet`, `cornerPoint_newTet`: the five points.
* `SpineCalculus.TwoThreeHMove.edgeEquiv`: the edges, `edgeEquiv_mem_linkEdges`,
  `edgeEquiv_none_notMem` those of the link.
* `SpineCalculus.TwoThreeHMove.faceEquiv`, `faceEquiv'`: the faces before and after.
-/

open TuraevViro TuraevViro.GluedTetrahedra
open Equiv (Perm)

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]

/-- The pairs of abstract new tetrahedra of a bipyramid on each side of an inner face. -/
def innerPair : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)]

namespace TwoThreeHMove

variable {L L' : Set M} {H : HTriangulation M L} {H' : HTriangulation M L'}
  (m : TwoThreeHMove H H')

/-- Two vertices of an old tetrahedron lie on a side that corresponds to a new one. -/
theorem exists_sideCorr_containing (t : H.tri.Tet) (a c : Fin 4) :
    ∃ b x' φ, b ≠ a ∧ b ≠ c ∧ m.SideCorr (t, b) x' φ := by
  by_cases h : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨k, hu, hw⟩ := (show ∀ u w : Fin 5, ∃ k, missedNew k ≠ u ∧ missedNew k ≠ w by decide)
      (m.oldLabel j a) (m.oldLabel j c)
    have hb := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
    exact ⟨_, _, _, fun e => hu (hb ▸ congrArg (m.oldLabel j) e),
      fun e => hw (hb ▸ congrArg (m.oldLabel j) e), m.sideCorr_outer hb⟩
  · obtain ⟨b, ha, hc⟩ := (show ∀ a c : Fin 4, ∃ b, b ≠ a ∧ b ≠ c by decide) a c
    exact ⟨b, _, _, ha, hc, m.sideCorr_keep h b⟩

/-! ### The points -/

/-- The point of the vertex of the bipyramid with a given name. -/
def namedPoint (v : Fin 5) : M :=
  cornerPoint H'.quasiRegular (m.newTet (freeNewTet v v)) (m.newVertex (freeNewTet v v) v)

/-- Corners of old and new tetrahedra with one name are one point. -/
theorem cornerPoint_eq_of_label {j : Fin 2} {k : Fin 3} {a a' : Fin 4}
    (h : m.newLabel k a' = m.oldLabel j a) :
    cornerPoint H'.quasiRegular (m.newTet k) a' = cornerPoint H.quasiRegular (m.oldTet j) a := by
  have hb := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
  have hab : a ≠ m.oldVertex j (missedNew k) := fun e =>
    m.newLabel_ne k a' (by rw [h, e, hb])
  rw [show a' = m.outerMap j k a from
    m.newLabel_injective k (h.trans (m.newLabel_outerMap_of_ne hb hab).symm)]
  exact m.cornerPoint_outer (m.sideCorr_outer hb) hab

/-- The corners of the new tetrahedra are the named points. -/
theorem cornerPoint_newTet (k : Fin 3) (a : Fin 4) :
    cornerPoint H'.quasiRegular (m.newTet k) a = m.namedPoint (m.newLabel k a) := by
  have hold := m.oldLabel_oldVertex
    (freeOldTet_spec (m.newLabel k a) (m.newLabel k a) fun h => h.2.2 rfl).1
  rw [namedPoint, m.cornerPoint_eq_of_label hold.symm,
    m.cornerPoint_eq_of_label ((m.newLabel_newVertex (freeNewTet_spec _ _).1).trans hold.symm)]

/-- The corners of the old tetrahedra are the named points. -/
theorem cornerPoint_oldTet (j : Fin 2) (a : Fin 4) :
    cornerPoint H.quasiRegular (m.oldTet j) a = m.namedPoint (m.oldLabel j a) := by
  rw [namedPoint, m.cornerPoint_eq_of_label (m.newLabel_newVertex (freeNewTet_spec _ _).1)]

/-- The five named points are distinct. -/
theorem namedPoint_injective : Function.Injective m.namedPoint := by
  intro u w h
  obtain ⟨hu, hw, -⟩ := freeNewTet_spec u w
  have hc : ∀ v, v ≠ missedNew (freeNewTet u w) → cornerPoint H'.quasiRegular
      (m.newTet (freeNewTet u w)) (m.newVertex (freeNewTet u w) v) = m.namedPoint v :=
    fun v hv => by rw [m.cornerPoint_newTet, m.newLabel_newVertex hv]
  exact m.newVertex_injOn _ hu hw (cornerPoint_injective H'.quasiRegular _
    ((hc u hu).trans (h.trans (hc w hw).symm)))

/-- The named points are corners before the move. -/
theorem namedPoint_mem (v : Fin 5) : m.namedPoint v ∈ cornerSet H := by
  obtain ⟨hv, -, -⟩ := freeOldTet_spec v v fun h => h.2.2 rfl
  exact ⟨(m.oldTet (freeOldTet v v), m.oldVertex (freeOldTet v v) v),
    (m.cornerPoint_oldTet _ _).trans (by rw [m.oldLabel_oldVertex hv])⟩

include m in
/-- The corners before the move are corners after it. -/
theorem cornerSet_subset : cornerSet H ⊆ cornerSet H' := by
  rintro x ⟨⟨t, a⟩, rfl⟩
  obtain ⟨b, x', φ, hb, -, hx⟩ := m.exists_sideCorr_containing t a a
  exact ⟨(x'.1, φ a), m.cornerPoint_outer hx hb.symm⟩

/-! ### The edges -/

/-- The edges after the move are those before it and one more. -/
def edgeEquiv : Option H.tri.Edge ≃ H'.tri.Edge :=
  m.exists_edgeEquiv.choose

/-- An edge of an old tetrahedron goes to the edge with the same corners. -/
theorem edgeEquiv_some (t : H.tri.Tet) {a c : Fin 4} (h : a ≠ c) :
    m.edgeEquiv (some (edgeOf H.tri t a c)) = m.edgeImage t a c := by
  rw [edgeOf_eq_joinEdge h]
  exact m.exists_edgeEquiv.choose_spec.1 t a c h

/-- An edge of a kept tetrahedron is kept. -/
theorem edgeEquiv_keep (t : {t : H.tri.Tet // t ∉ Set.range m.oldTet}) {a c : Fin 4} (h : a ≠ c) :
    m.edgeEquiv (some (edgeOf H.tri t.1 a c)) = edgeOf H'.tri (m.keep t).1 a c := by
  rw [m.edgeEquiv_some _ h, m.edgeImage_keep, edgeOf_eq_joinEdge h]

/-- An edge of an old tetrahedron of the bipyramid is the new edge with the same names. -/
theorem edgeEquiv_oldTet (j : Fin 2) {a c : Fin 4} (h : a ≠ c) :
    m.edgeEquiv (some (edgeOf H.tri (m.oldTet j) a c)) =
      m.newEdge (m.oldLabel j a) (m.oldLabel j c) := by
  rw [m.edgeEquiv_some _ h, m.edgeImage_oldTet]

/-- The edge of a new tetrahedron with given names. -/
theorem edgeOf_newTet (k : Fin 3) {a c : Fin 4} (h : a ≠ c) :
    edgeOf H'.tri (m.newTet k) a c = m.newEdge (m.newLabel k a) (m.newLabel k c) := by
  rw [edgeOf_eq_joinEdge h, m.newEdge_label k h]

/-- An edge on a corresponding side goes to the corresponding edge. -/
theorem edgeEquiv_sideCorr {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : m.SideCorr x x' φ) {a c : Fin 4} (h : a ≠ c) (ha : a ≠ x.2) (hc : c ≠ x.2) :
    m.edgeEquiv (some (edgeOf H.tri x.1 a c)) = edgeOf H'.tri x'.1 (φ a) (φ c) := by
  rw [m.edgeEquiv_some _ h, edgeOf_eq_joinEdge (φ.injective.ne h)]
  exact ((m.image_sideCorr hx).1 a c h ha hc).1

/-- The added edge joins the poles. -/
theorem edgeEquiv_none {u w : Fin 5} (hu : IsPole u) (hw : IsPole w) (huw : u ≠ w) :
    m.edgeEquiv none = m.newEdge u w := by
  obtain ⟨h1, h2, -⟩ := freeNewTet_spec u w
  rw [← Equiv.eq_symm_apply, TwoThreeMove.newEdge]
  refine ((m.exists_edgeEquiv.choose_spec.2 _ _ _ ((m.newVertex_injOn _).ne h1 h2 huw)).trans
    ?_).symm
  rw [m.edgeOrigin_newTet, m.newLabel_newVertex h1, m.newLabel_newVertex h2, TwoThreeMove.nameEdge,
    if_pos ⟨hu, hw⟩]

/-- The edges of the link are kept. -/
theorem edgeEquiv_mem_linkEdges (e : H.tri.Edge) :
    m.edgeEquiv (some e) ∈ H'.linkEdges ↔ e ∈ H.linkEdges := by
  obtain ⟨t, a, c, h, rfl⟩ := exists_edgeOf_eq e
  obtain ⟨b, x', φ, hba, hbc, hx⟩ := m.exists_sideCorr_containing t a c
  rw [m.edgeEquiv_sideCorr hx h hba.symm hbc.symm, edgeOf_eq h,
    edgeOf_eq (φ.injective.ne h)]
  exact m.link_iff _ _ φ hx _ _ (by simp [hba, hbc]) (by simp [Finset.image_insert])

/-- The added edge is not in the link. -/
theorem edgeEquiv_none_notMem : m.edgeEquiv none ∉ H'.linkEdges := by
  obtain ⟨h1, h2, -⟩ := freeNewTet_spec 0 4
  have hne : m.newVertex (freeNewTet 0 4) 0 ≠ m.newVertex (freeNewTet 0 4) 4 :=
    (m.newVertex_injOn _).ne h1 h2 (by decide)
  rw [m.edgeEquiv_none (Or.inl rfl) (Or.inr rfl) (by decide : (0 : Fin 5) ≠ 4),
    TwoThreeMove.newEdge,
    ← edgeOf_eq_joinEdge hne, edgeOf_eq hne]
  refine m.axis_notMem _ _ _ hne ?_ ?_
  · show IsPole (m.newLabel _ _)
    rw [m.newLabel_newVertex h1]
    exact Or.inl rfl
  · show IsPole (m.newLabel _ _)
    rw [m.newLabel_newVertex h2]
    exact Or.inr rfl

/-! ### The faces -/

/-- The face shared by the two old tetrahedra. -/
def innerFace : H.tri.Face :=
  (H.tri.side.symm (m.oldTet 0, m.oldVertex 0 0)).1

/-- The sides of the two old tetrahedra opposite to the poles are those of the inner face. -/
theorem face_of_isPole {j : Fin 2} {a : Fin 4} (h : IsPole (m.oldLabel j a)) :
    (H.tri.side.symm (m.oldTet j, a)).1 = m.innerFace := by
  have hn := (m.neighbourSide_inner (m.oldLabel_oldVertex
    (show (0 : Fin 5) ≠ missedOld 0 by decide))).1
  rw [← m.oldVertex_oldLabel j a]
  obtain ⟨rfl, hv⟩ | ⟨rfl, hv⟩ :=
    (show ∀ (j : Fin 2) (v : Fin 5), v = 0 ∨ v = 4 → v ≠ missedOld j →
        (j = 0 ∧ v = 0) ∨ (j = 1 ∧ v = 4) by decide) j _ h (m.oldLabel_ne j a)
  · rw [hv, innerFace]
  · rw [hv, innerFace, ← hn, neighbourSide_eq_otherSide, face_otherSide]

/-- A side that corresponds to a new one is not on the inner face. -/
theorem face_ne_innerFace {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : m.SideCorr x x' φ) : (H.tri.side.symm x).1 ≠ m.innerFace := by
  intro h
  have hn := (m.neighbourSide_inner (m.oldLabel_oldVertex
    (show (0 : Fin 5) ≠ missedOld 0 by decide))).1
  rcases eq_or_eq_neighbourSide_of_faceAt_eq (T := H.tri) h with rfl | rfl
  · exact hx.not_isPole rfl (Or.inl (m.oldLabel_oldVertex (by decide)))
  · rw [hn] at hx
    exact hx.not_isPole (x := (m.oldTet 1, _)) rfl (Or.inr (m.oldLabel_oldVertex (by decide)))

/-- A side off the inner face corresponds to a new side. -/
theorem exists_sideCorr_of_face_ne {x : H.tri.Tet × Fin 4}
    (h : (H.tri.side.symm x).1 ≠ m.innerFace) : ∃ x' φ, m.SideCorr x x' φ := by
  obtain ⟨t, a⟩ := x
  exact m.exists_sideCorr fun j hj hp => h (by
    obtain rfl : t = m.oldTet j := hj
    exact m.face_of_isPole hp)

/-- Sides of one face correspond to sides of one face. -/
theorem face_eq_of_sideCorr {x z : H.tri.Tet × Fin 4} {x' z' : H'.tri.Tet × Fin 4}
    {φ ψ : Perm (Fin 4)} (hx : m.SideCorr x x' φ) (hz : m.SideCorr z z' ψ)
    (h : (H.tri.side.symm z).1 = (H.tri.side.symm x).1) :
    (H'.tri.side.symm z').1 = (H'.tri.side.symm x').1 := by
  obtain ⟨y', χ, hy⟩ := m.exists_sideCorr_neighbourSide hx
  have h1 : otherSide H'.tri x' = y' := (m.glue_outer x x' φ hx y' χ hy).1
  rcases eq_or_eq_neighbourSide_of_faceAt_eq (T := H.tri) h with rfl | rfl
  · have h2 : otherSide H'.tri z' = y' := (m.glue_outer z z' ψ hz y' χ hy).1
    rw [← face_otherSide z', h2, ← h1, face_otherSide]
  · have h2 : otherSide H'.tri x' = z' := (m.glue_outer x x' φ hx z' ψ hz).1
    rw [← h2, face_otherSide]

/-- The face of the new tetrahedra between `k` and `l`, seen from `k`. -/
def newFaceBetween (k l : Fin 3) : H'.tri.Face :=
  (H'.tri.side.symm (m.newTet k, m.newVertex k (missedNew l))).1

/-- It is seen alike from both tetrahedra. -/
theorem newFaceBetween_comm (k l : Fin 3) : m.newFaceBetween k l = m.newFaceBetween l k := by
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have hl := m.newLabel_newVertex (missedNew_injective.ne hkl.symm)
  obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
  set a := m.newVertex k (missedNew l)
  set g := H'.tri.gluingPerm (m.newTet k) a
  have hw : m.newLabel l (g a) = missedNew k := by
    by_contra hne
    have hv := m.newLabel_newVertex hne
    refine m.newLabel_ne l (g a) ?_
    rcases eq_or_ne (m.newVertex k (m.newLabel l (g a))) a with e | e
    · rw [← hv, e, hl]
    · rw [g.injective (m.newLabel_injective l ((hg _ e).trans hv))] at e
      exact absurd rfl e
  rw [newFaceBetween, newFaceBetween, ← face_otherSide, ← neighbourSide_eq_otherSide, hn]
  rw [← hw, m.newVertex_newLabel]

open Classical in
/-- The faces before the move: all but the inner one, and the inner one. -/
def faceEquiv : {f : H.tri.Face // f ≠ m.innerFace} ⊕ Unit ≃ H.tri.Face :=
  Equiv.ofBijective (Sum.elim Subtype.val fun _ => m.innerFace) ⟨
    Subtype.val_injective.sumElim (Function.injective_of_subsingleton _) fun f _ => f.2,
    fun f => if h : f = m.innerFace then ⟨.inr (), h.symm⟩ else ⟨.inl ⟨f, h⟩, rfl⟩⟩

/-- The new face of an old face off the inner one. -/
def outerImage (f : {f : H.tri.Face // f ≠ m.innerFace}) : H'.tri.Face :=
  (H'.tri.side.symm (m.exists_sideCorr_of_face_ne (x := H.tri.side (f.1, false))
    (by simpa using f.2)).choose).1

/-- It is the face of the side corresponding to either side of the face. -/
theorem outerImage_eq {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : m.SideCorr x x' φ) (f : {f : H.tri.Face // f ≠ m.innerFace})
    (hf : (H.tri.side.symm x).1 = f.1) : m.outerImage f = (H'.tri.side.symm x').1 := by
  obtain ⟨ψ, hψ⟩ := (m.exists_sideCorr_of_face_ne (x := H.tri.side (f.1, false))
    (by simpa using f.2)).choose_spec
  exact m.face_eq_of_sideCorr hx hψ (by simp [hf])

/-- Every face after the move is kept or is one of the three inner ones. -/
theorem surjective_faceEquiv' (κ : Perm (Fin 3)) :
    Function.Surjective (Sum.elim m.outerImage
      fun q => m.newFaceBetween (κ (innerPair q).1) (κ (innerPair q).2)) := by
  intro f
  obtain ⟨k, l, hkl, hk, hl⟩ | ⟨x, φ, hx⟩ := m.inner_or_sideCorr (H'.tri.side (f, false))
  · have hf : m.newFaceBetween k l = f := by
      rw [newFaceBetween, ← hk, ← hl, m.newVertex_newLabel]
      simp
    have key : ∀ (κ : Perm (Fin 3)) (k l : Fin 3), k ≠ l → ∃ q,
        (κ (innerPair q).1 = k ∧ κ (innerPair q).2 = l) ∨
          (κ (innerPair q).1 = l ∧ κ (innerPair q).2 = k) := by
      decide
    obtain ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key κ k l hkl <;> refine ⟨.inr q, ?_⟩
    · simp [h1, h2, hf]
    · simp [h1, h2, m.newFaceBetween_comm l k, hf]
  · exact ⟨.inl ⟨_, m.face_ne_innerFace hx⟩, (m.outerImage_eq hx _ rfl).trans (by simp)⟩

open Classical in
/-- The tetrahedra before the move. -/
def tetEquiv : {t : H.tri.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 2 ≃ H.tri.Tet :=
  (Equiv.sumComm _ _).trans (((Equiv.ofInjective _ m.oldTet_injective).sumCongr
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range m.oldTet)))

open Classical in
/-- The tetrahedra after the move, the new ones named through `κ`. -/
def tetEquiv' (κ : Perm (Fin 3)) :
    {t : H.tri.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 3 ≃ H'.tri.Tet :=
  (Equiv.sumComm _ _).trans (((κ.trans (Equiv.ofInjective _ m.newTet_injective)).sumCongr
    m.keep).trans (Equiv.sumCompl (· ∈ Set.range m.newTet)))

open Classical in
/-- There are two more faces after the move than before it. -/
theorem card_face (κ : Perm (Fin 3)) :
    Fintype.card ({f : H.tri.Face // f ≠ m.innerFace} ⊕ Fin 3) = Fintype.card H'.tri.Face := by
  have h1 := Fintype.card_congr H.tri.side
  have h2 := Fintype.card_congr H'.tri.side
  have h3 := Fintype.card_congr m.tetEquiv
  have h4 := Fintype.card_congr (m.tetEquiv' κ)
  have h5 := Fintype.card_congr m.faceEquiv
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_unit] at h1 h2 h3 h4 h5 ⊢
  omega

open Classical in
/-- The faces after the move. -/
def faceEquiv' (κ : Perm (Fin 3)) :
    {f : H.tri.Face // f ≠ m.innerFace} ⊕ Fin 3 ≃ H'.tri.Face :=
  Equiv.ofBijective (Sum.elim m.outerImage
      fun q => m.newFaceBetween (κ (innerPair q).1) (κ (innerPair q).2))
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨m.surjective_faceEquiv' κ, m.card_face κ⟩)

end TwoThreeHMove

end SpineCalculus

end
