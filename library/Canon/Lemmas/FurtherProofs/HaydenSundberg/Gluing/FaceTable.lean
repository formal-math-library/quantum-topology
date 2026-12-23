import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Triangulations from tables of paired faces

A table lists for each face of each tetrahedron the tetrahedron across it and where the vertices
go.  When crossing back returns and no face is paired with itself, the tetrahedra truncated at all
vertices and glued along the faces are an ideal triangulation of the space so obtained.

## Main definitions

* `FurtherProofs.HaydenSundberg.FaceTable`: the tables.
* `FurtherProofs.HaydenSundberg.FaceTable.triangulation`: the triangulation.
-/

noncomputable section

open TuraevViro

namespace FurtherProofs.HaydenSundberg

/-- Tetrahedra with paired faces: the face of `i` opposite its vertex `a` is glued to a face of
`neighbour i a`, and the vertex `b` goes to `perm i a b`. -/
structure FaceTable (n : ℕ) where
  /-- The tetrahedron across a face. -/
  neighbour : Fin n → Fin 4 → Fin n
  /-- The correspondence of the vertices across a face. -/
  perm : Fin n → Fin 4 → Equiv.Perm (Fin 4)
  /-- Crossing a face twice returns. -/
  neighbour_neighbour : ∀ i a, neighbour (neighbour i a) (perm i a a) = i
  /-- The correspondence back is the inverse one. -/
  perm_neighbour : ∀ i a, perm (neighbour i a) (perm i a a) = (perm i a).symm
  /-- No face is glued to itself. -/
  ne_self : ∀ i a, ¬(neighbour i a = i ∧ perm i a a = a)

namespace FaceTable

variable {n : ℕ} (F : FaceTable n)

/-- The face glued to a face. -/
def partner (s : Fin n × Fin 4) : Fin n × Fin 4 :=
  (F.neighbour s.1 s.2, F.perm s.1 s.2 s.2)

/-- The partner of the partner. -/
theorem partner_partner (s : Fin n × Fin 4) : F.partner (F.partner s) = s := by
  refine Prod.ext (F.neighbour_neighbour s.1 s.2) ?_
  show F.perm (F.neighbour s.1 s.2) (F.perm s.1 s.2 s.2) (F.perm s.1 s.2 s.2) = s.2
  rw [F.perm_neighbour, Equiv.symm_apply_apply]

/-- The partner is another face. -/
theorem partner_ne (s : Fin n × Fin 4) : F.partner s ≠ s := fun h =>
  F.ne_self s.1 s.2 (Prod.ext_iff.1 h)

/-- The first of two glued faces. -/
abbrev IsFirst (s : Fin n × Fin 4) : Prop :=
  finProdFinEquiv s < finProdFinEquiv (F.partner s)

/-- Of two glued faces exactly one is the first. -/
theorem isFirst_partner {s : Fin n × Fin 4} (h : ¬F.IsFirst s) : F.IsFirst (F.partner s) := by
  rw [IsFirst, partner_partner]
  exact lt_of_le_of_ne (not_lt.1 h) fun e => F.partner_ne s (finProdFinEquiv.injective e)

/-- The partner of the first face is not the first. -/
theorem not_isFirst_partner {s : Fin n × Fin 4} (h : F.IsFirst s) : ¬F.IsFirst (F.partner s) := by
  rw [IsFirst, partner_partner]
  exact h.not_gt

/-- The two sides of the faces. -/
def side : {s // F.IsFirst s} × Bool ≃ Fin n × Fin 4 where
  toFun f := if f.2 then F.partner f.1 else f.1
  invFun s := if h : F.IsFirst s then (⟨s, h⟩, false)
    else (⟨F.partner s, F.isFirst_partner h⟩, true)
  left_inv := by
    rintro ⟨⟨s, hs⟩, b⟩
    cases b
    · exact dif_pos hs
    · refine (dif_neg (F.not_isFirst_partner hs)).trans ?_
      simp only [if_true, partner_partner]
  right_inv s := by
    by_cases h : F.IsFirst s <;> simp [h, partner_partner]

/-- **The ideal triangulation** of a table, of the space glued from the truncated tetrahedra. -/
def triangulation : GluedTetrahedra (GluedSpace F.side (fun f => F.perm f.1.1 f.1.2)
    fun _ _ => True) where
  Tet := Fin n
  Face := {s // F.IsFirst s}
  side := F.side
  perm f := F.perm f.1.1 f.1.2
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The neighbour of a side is its partner. -/
theorem neighbourSide_triangulation (i : Fin n) (a : Fin 4) :
    F.triangulation.neighbourSide i a = F.partner (i, a) := by
  obtain ⟨⟨f, b⟩, h⟩ := F.side.surjective (i, a)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  cases b
  · exact F.triangulation.neighbourSide_side_false f
  · exact (F.triangulation.neighbourSide_side_true f).trans (F.partner_partner f.1).symm

/-- The gluing maps are those of the table. -/
theorem gluingPerm_triangulation (i : Fin n) (a : Fin 4) :
    F.triangulation.gluingPerm i a = F.perm i a := by
  obtain ⟨⟨f, b⟩, h⟩ := F.side.surjective (i, a)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  cases b
  · exact F.triangulation.gluingPerm_side_false f
  · exact (F.triangulation.gluingPerm_side_true f).trans (F.perm_neighbour f.1.1 f.1.2).symm

/-- With odd correspondences the triangulation is oriented. -/
theorem isOrientedIdeal_triangulation (h : ∀ i a, Equiv.Perm.sign (F.perm i a) = -1) :
    F.triangulation.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, fun f => h f.1.1 f.1.2⟩

end FaceTable

end FurtherProofs.HaydenSundberg

end
