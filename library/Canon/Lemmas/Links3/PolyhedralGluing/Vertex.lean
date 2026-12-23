/-
Gluings of polyhedra used to test their vertices.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.TuraevViro.CombinatorialManifold

/-!
# Gluings of polyhedra with known vertices

* `Published3.PolyhedralGluing.ofMap`: polyhedra with no glued faces, from a combinatorial map.
* `Published3.PolyhedralGluing.segmentMap`: a sphere with two vertices and one edge.
* `Published3.PolyhedralGluing.ofCellGluing`: the gluing of a `TuraevViro.CellGluing`.
* `Published3.PolyhedralGluing.lensStart`: the place on the equator at which a dart of a lens space
  starts.
-/

namespace Published3.PolyhedralGluing

/-- The polyhedra whose surfaces are the components of a combinatorial map, with no glued faces. -/
def ofMap {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) : PolyhedralGluing D where
  next := M.rot⁻¹ * M.flip
  flip := M.flip
  glue := 1
  flip_flip := M.flip_flip
  flip_ne := M.flip_ne
  glue_glue _ := rfl
  next_glue_next _ h := absurd rfl h
  not_sameCycle_glue _ h := absurd rfl h

/-- A sphere with two vertices joined by one edge. -/
def segmentMap : CombinatorialMapB Bool Bool Unit Unit where
  rot := 1
  flip := Equiv.boolNot
  vert := id
  edge _ := ()
  face _ := ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := Function.surjective_id
  edge_surjective _ := ⟨false, rfl⟩
  face_surjective _ := ⟨false, rfl⟩
  vert_eq_iff _ _ := Equiv.Perm.sameCycle_one.symm
  edge_eq_iff := by decide
  face_eq_iff d d' := by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rw [inv_one, one_mul]
    by_cases h : d = d'
    · exact ⟨0, h⟩
    · exact ⟨1, by revert d d'; decide⟩

/-- Sides of one face in the sphere of one cell. -/
private theorem faceOf_eq_of_sameCycle (K : TuraevViro.CellGluing) {d e : Σ p, K.Dart p}
    (h : K.step.SameCycle d e) : K.faceOf e = K.faceOf d := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    set x := (K.step ^ n) d
    exact Sigma.ext rfl (heq_of_eq (((K.sphere x.1).face_eq_iff _ _).2
      ⟨1, by rw [zpow_one]; rfl⟩).symm)

/-- A gluing of cells with spherical boundaries, as a gluing of polyhedra. -/
def ofCellGluing (K : TuraevViro.CellGluing) : PolyhedralGluing (Σ p, K.Dart p) where
  next := K.step
  flip := K.flip
  glue := K.glue
  flip_flip d := Sigma.ext rfl (heq_of_eq ((K.sphere d.1).flip_flip d.2))
  flip_ne d h := (K.sphere d.1).flip_ne d.2 (eq_of_heq (Sigma.mk.inj h).2)
  glue_glue := K.glue_glue
  next_glue_next := K.next_glue_next
  not_sameCycle_glue d h h1 := K.face_glue_ne d h (faceOf_eq_of_sameCycle K h1)

variable {n : ℕ} [NeZero n]

/-- The place on the equator of the lens space at which a dart starts. -/
def lensStart (d : ZMod n × Bool) : ZMod n :=
  cond d.2 d.1 (d.1 + 1)

/-- The next dart around a vertex of the ball starts at the same place. -/
theorem lensStart_next_flip (k : ZMod n) (d : ZMod n × Bool) :
    lensStart ((lens n k).next ((lens n k).flip d)) = lensStart d := by
  obtain ⟨i, _ | _⟩ := d <;> simp [lens, lensStart]

/-- The gluing shifts the places by `k`. -/
theorem lensStart_next_glue_mem (k : ZMod n) (d : ZMod n × Bool) :
    -lensStart d + lensStart ((lens n k).next ((lens n k).glue d)) ∈ AddSubgroup.zmultiples k := by
  obtain ⟨i, _ | _⟩ := d
  · refine ⟨-1, ?_⟩
    simp [lens, lensStart]
    ring
  · refine ⟨1, ?_⟩
    simp [lens, lensStart]

end Published3.PolyhedralGluing
