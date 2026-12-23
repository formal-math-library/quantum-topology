/-
Gluings of tetrahedra and their tables.
-/
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The table of a gluing of tetrahedra

A table, `Canon.GluedTetrahedra.Table`, codes the pairing of the faces of a list of tetrahedra and
their ideal corners by natural numbers. Every gluing `TetrahedralGluing (Fin n)` has a table for
each choice of ideal corners, and a table comes from a gluing exactly when its faces are paired.
The closed tetrahedra of the table glue to the space of the gluing, and the glued space of the
table is this space less the ideal vertices.

## Main definitions

* `Published2.Links.GluedTetrahedra.table`: the table of a gluing.
* `Published2.Links.GluedTetrahedra.closedHomeomorph`: the two spaces of glued closed tetrahedra.
* `Published2.Links.GluedTetrahedra.spaceHomeomorph`: the same less the ideal vertices.

## Main results

* `Published2.Links.GluedTetrahedra.exists_eq_table_iff`: the tables that come from gluings.
-/

noncomputable section

open Canon.GluedTetrahedra Set Topology

namespace Published2.Links.GluedTetrahedra

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (m : Fin n → ℕ)

/-- The table of a gluing of `n` tetrahedra, in which the corner `a` of the tetrahedron `i` is
ideal when the bit `a` of the number `m i` is set. -/
def table : Table :=
  List.ofFn fun i =>
    Cell.mk' (fun a => entry (g.partner (i, a)).1 (g.vertexMap (i, a))) (m i)

/-- The table of a gluing of `n` tetrahedra has `n` rows. -/
@[simp]
theorem length_table : (table g m).length = n :=
  List.length_ofFn

/-- The row of a tetrahedron in the table of a gluing. -/
theorem getD_table (i : Fin n) : (table g m).getD i default =
    Cell.mk' (fun a => entry (g.partner (i, a)).1 (g.vertexMap (i, a))) (m i) := by
  simp [table, List.getD_eq_getElem?_getD]

/-- The tetrahedron across a face is that of the partner. -/
theorem target_table (i : Fin n) (a : Fin 4) :
    target (table g m) i a = (g.partner (i, a)).1 :=
  target_eq _ (by rw [getD_table, Cell.face_mk'])

/-- The corners go across a face by the vertex map. -/
theorem across_table (i : Fin n) (a : Fin 4) :
    across (table g m) i a = g.vertexMap (i, a) :=
  across_eq _ (by rw [getD_table, Cell.face_mk'])

/-- The ideal corners of the table of a gluing. -/
theorem isIdeal_table (i : Fin n) (a : Fin 4) :
    isIdeal (table g m) i a = (m i).testBit a := by
  rw [isIdeal, getD_table, Cell.ideal_mk']

/-- The points of the closed tetrahedra of the table and of the gluing. -/
def pointHomeomorph : Point (table g m) ≃ₜ Σ _ : Fin n, stdSimplex ℝ (Fin 4) where
  toFun q := ⟨q.1.cast (length_table g m), q.2⟩
  invFun x := (x.1.cast (length_table g m).symm, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4))
      (i := i.cast (length_table g m))
  continuous_invFun := continuous_sigma fun _ => by fun_prop

/-- The table and the gluing identify the same points. -/
theorem glue_iff (q q' : Point (table g m)) :
    Glue (table g m) q q' ↔ g.Glued (pointHomeomorph g m q) (pointHomeomorph g m q') := by
  have h := target_table g m (q.1.cast (length_table g m))
  have h' := across_table g m (q.1.cast (length_table g m))
  simp only [Fin.val_cast] at h h'
  simp only [Glue, h, h']
  exact exists_congr fun a => and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun e => Fin.ext e.symm, fun e => (congrArg Fin.val e).symm⟩

/-- The closed tetrahedra of the table glue to the space of the gluing. -/
def closedHomeomorph : Closed (table g m) ≃ₜ g.space where
  toFun := Quot.map (pointHomeomorph g m) fun q q' => (glue_iff g m q q').1
  invFun := Quot.map (pointHomeomorph g m).symm fun x y h =>
    (glue_iff g m _ _).2 (by simpa using h)
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quot.inductionOn x fun x =>
    congrArg (Quot.mk _) ((pointHomeomorph g m).apply_symm_apply x)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (pointHomeomorph g m).continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (pointHomeomorph g m).symm.continuous)

/-- The homeomorphism carries the corners of the table to the vertices of the gluing. -/
theorem closedHomeomorph_corner (i : Fin n) (a : Fin 4) :
    closedHomeomorph g m (Quot.mk _ (i.cast (length_table g m).symm, corner a)) = g.vertex i a :=
  rfl

/-- The ideal set of the table consists of the ideal vertices of the gluing. -/
theorem image_idealSet : closedHomeomorph g m '' idealSet (table g m) =
    {x | ∃ (i : Fin n) (a : Fin 4), (m i).testBit a ∧ x = g.vertex i a} := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, a, ha, rfl⟩, rfl⟩
    exact ⟨i.cast (length_table g m), a,
      (isIdeal_table g m (i.cast (length_table g m)) a).symm.trans ha, rfl⟩
  · rintro ⟨i, a, ha, rfl⟩
    exact ⟨_, ⟨i.cast (length_table g m).symm, a, (isIdeal_table g m i a).trans ha, rfl⟩, rfl⟩

/-- The glued space of the table is the space of the gluing less the ideal vertices. -/
def spaceHomeomorph : Space (table g m) ≃ₜ
    ↥({x | ∃ (i : Fin n) (a : Fin 4), (m i).testBit a ∧ x = g.vertex i a} : Set g.space)ᶜ :=
  (closedHomeomorph g m).subtype fun x => by
    rw [← image_idealSet g m, ← image_compl_eq (closedHomeomorph g m).bijective]
    exact ((closedHomeomorph g m).injective.mem_set_image).symm

/-- The entry of a face is recovered from the tetrahedron across it and the map of the corners. -/
theorem entry_target_across (A : Table) (i : ℕ) (a : Fin 4) :
    entry (target A i a) (across A i a) = (A.getD i default).face a := by
  simp only [entry, target, across, encode, permOf]
  norm_num
  omega

/-- A table is that of a gluing exactly when its faces are paired: each face `a` of a tetrahedron
`i` of the table is glued to another face of a tetrahedron of the table, and that face is glued
back to it by the inverse map of the corners. -/
theorem exists_eq_table_iff {A : Table} :
    (∃ (g : TetrahedralGluing (Fin A.length)) (m : Fin A.length → ℕ), A = table g m) ↔
      ∀ i < A.length, ∀ a, target A i a < A.length ∧ ¬(target A i a = i ∧ across A i a a = a) ∧
        target A (target A i a) (across A i a a) = i ∧
        ∀ b, across A (target A i a) (across A i a a) (across A i a b) = b := by
  constructor
  · rintro ⟨g, m, h⟩ i hi a
    have ht : ∀ (i : Fin A.length) a, target A i a = (g.partner (i, a)).1 := fun i a =>
      (congrArg (target · i a) h).trans (target_table g m i a)
    have hc : ∀ (i : Fin A.length) a, across A i a = g.vertexMap (i, a) := fun i a =>
      (congrArg (across · i a) h).trans (across_table g m i a)
    have hp : ((g.partner (⟨i, hi⟩, a)).1, g.vertexMap (⟨i, hi⟩, a) a) = g.partner (⟨i, hi⟩, a) :=
      Prod.ext rfl (g.vertexMap_self _)
    have ht' := ht ⟨i, hi⟩ a
    have hc' := hc ⟨i, hi⟩ a
    simp only at ht' hc'
    rw [ht', hc', ht, hc, hp, g.partner_partner, g.vertexMap_partner]
    refine ⟨Fin.is_lt _, fun h => g.partner_ne (⟨i, hi⟩, a) (hp ▸ Prod.ext (Fin.ext h.1) h.2), rfl,
      fun b => (g.vertexMap (⟨i, hi⟩, a)).symm_apply_apply b⟩
  · intro h
    have hback : ∀ (i : Fin A.length) (a b : Fin 4),
        across A i a (across A (target A i a) (across A i a a) b) = b := fun i a b => by
      obtain ⟨hj, -, hi, hb⟩ := h i i.2 a
      have := (h _ hj (across A i a a)).2.2.2 b
      rwa [hi, hb] at this
    let g : TetrahedralGluing (Fin A.length) :=
      { partner := fun f => (⟨target A f.1 f.2, (h f.1 f.1.2 f.2).1⟩, across A f.1 f.2 f.2)
        vertexMap := fun f => ⟨across A f.1 f.2,
          across A (target A f.1 f.2) (across A f.1 f.2 f.2), (h f.1 f.1.2 f.2).2.2.2,
          hback f.1 f.2⟩
        partner_partner := fun f =>
          Prod.ext (Fin.ext (h f.1 f.1.2 f.2).2.2.1) ((h f.1 f.1.2 f.2).2.2.2 f.2)
        partner_ne := fun f e => (h f.1 f.1.2 f.2).2.1
          ⟨congrArg (fun f : Fin A.length × Fin 4 => (f.1 : ℕ)) e, congrArg Prod.snd e⟩
        vertexMap_self := fun _ => rfl
        vertexMap_partner := fun _ => Equiv.ext fun _ => rfl }
    refine ⟨g, fun i => A[i].ideal, ?_⟩
    refine List.ext_getElem (length_table _ _).symm fun i hi hi' => ?_
    have hA : A.getD i default = A[i] := (List.getElem_eq_getD default).symm
    rw [List.getElem_eq_getD (h := hi') default, ← hA]
    refine Eq.trans ?_ (getD_table g (fun i => A[i].ideal) ⟨i, hi⟩).symm
    have he : (fun a => entry (g.partner (⟨i, hi⟩, a)).1 (g.vertexMap (⟨i, hi⟩, a))) =
        (A.getD i default).face := funext (entry_target_across A i)
    rw [he, hA]
    rfl

end Published2.Links.GluedTetrahedra

end
