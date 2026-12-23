/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Extend

/-!
# The collar of the disc of the triangles at a vertex

In the collar of the disc the vertex moves.  It has one tetrahedron over every triangle, between the
old vertex and the new one.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.collar`: the collar.
* `FurtherTheorems.GraphHQFT.Region.Star.tet`: the tetrahedron over a triangle.
* `FurtherTheorems.GraphHQFT.Region.Star.newEdge`, `newFace`: the middles of edges and faces off the
  inner end.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.cell_eq_iff`: equal points of the tetrahedra.
-/

open Function Set DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (freshPosition oldPosition liftPosition position_spec liftPosition_spec
  collapse_apply_corner collapse_apply_other eq_of_collapse)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

/-- The place of another corner of a triangle in the tetrahedron over it. -/
def sidePosition (l : Fin 3) (j : Fin 2) : Fin 4 :=
  liftPosition l (l.succAbove j)

theorem sidePosition_spec : ∀ (after : Bool) (l : Fin 3),
    sidePosition l 0 < sidePosition l 1 ∧ oldPosition after l ≠ freshPosition after l ∧
      (∀ j, sidePosition l j ≠ freshPosition after l ∧ sidePosition l j ≠ oldPosition after l) ∧
      ∀ a, a = oldPosition after l ∨ a = freshPosition after l ∨ a = sidePosition l 0 ∨
        a = sidePosition l 1 := by
  decide

theorem injective_sidePosition : ∀ l, Injective (sidePosition l) := by
  decide

theorem eq_of_ne_rev : ∀ {r j : Fin 2}, j ≠ r.rev → j = r := by
  decide

theorem rev_ne : ∀ r : Fin 2, r.rev ≠ r := by
  decide

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
  {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) (after : Bool)

/-- **The collar of the disc** in which the vertex moves. -/
abbrev collar : TetraSystem (K.pattern h hs).Space (K.pattern h hs).ends :=
  (K.pattern h hs).collarSystem fun _ => after

/-- The tetrahedron over a triangle. -/
def tet (i : ι) : Fin (K.collar h hs after).card :=
  (K.pattern h hs).cornerIndex ⟨(false, Fintype.equivFin ι i, l), rfl⟩

theorem bijective_tet : Bijective (K.tet h hs after) := by
  refine ⟨fun i i' he => ?_, fun t => ?_⟩
  · have := congrArg (fun c : (K.pattern h hs).Corner => c.1.2.1)
      ((K.pattern h hs).cornerIndex.injective he)
    exact (Fintype.equivFin ι).injective this
  · obtain ⟨⟨⟨v, i, m⟩, hc⟩, rfl⟩ := (K.pattern h hs).cornerIndex.surjective t
    obtain ⟨i, rfl⟩ := (Fintype.equivFin ι).surjective i
    cases v
    · obtain rfl := Option.some.inj hc
      exact ⟨i, rfl⟩
    · exact absurd hc.symm (Option.some_ne_none _)

/-- A point of the tetrahedron over a triangle: its place, and its weight at the new vertex. -/
theorem cell_tet (i : ι) (y : stdSimplex ℝ (Fin 4)) :
    ((K.collar h hs after).cell (K.tet h hs after i) y).1 =
      (K.discTri i (stdSimplex.map l.predAbove y), y (freshPosition after l)) := by
  change ((K.pattern h hs).cell _ _ y).1 = _
  simp only [FieldTheoryResults.PinchCollar.Pattern.cell, tet, Equiv.symm_apply_apply]
  rw [FieldTheoryResults.PinchCollar.Pattern.cellPoint_coe]
  refine Prod.ext ?_ ?_
  · simp [pattern]
  · simp [FieldTheoryResults.PinchCollar.Pattern.height, FieldTheoryResults.PinchCollar.Pattern.base,
      FieldTheoryResults.PinchCollar.Pattern.fresh]

/-- **Equal points of the tetrahedra**: the tetrahedra meet over the vertex, and over the edges at
the vertex. -/
theorem cell_eq_iff {i i' : ι} {y y' : stdSimplex ℝ (Fin 4)} :
    (K.collar h hs after).cell (K.tet h hs after i) y =
        (K.collar h hs after).cell (K.tet h hs after i') y' ↔
      y = y' ∧ ((∀ j, y (sidePosition l j) = 0) ∨ i' = i ∨
        ∃ j, y (sidePosition l j) = 0 ∧ K.edge i' j = K.edge i j) := by
  have hy : ∀ y : stdSimplex ℝ (Fin 4), ∀ j, stdSimplex.map l.predAbove y (l.succAbove j) =
      y (sidePosition l j) := fun y j => collapse_apply_other l _ (Fin.succAbove_ne l j) y
  rw [Subtype.ext_iff, cell_tet, cell_tet, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨h₁, h₃⟩ := K.discTri_eq_cases h₁
    refine ⟨eq_of_collapse h₁ h₂, ?_⟩
    rcases h₃ with h₃ | h₃ | ⟨j, hj, h₃⟩
    · refine .inl fun j => ?_
      rw [← hy, h₃, stdSimplex.vertex_coe, Pi.single_eq_of_ne (Fin.succAbove_ne l j)]
    · exact .inr (.inl h₃)
    · exact .inr (.inr ⟨j, (hy y j).symm.trans hj, h₃⟩)
  · rintro ⟨rfl, h₃⟩
    refine ⟨?_, rfl⟩
    rcases h₃ with h₃ | rfl | ⟨j, hj, h₃⟩
    · classical
      refine Subtype.ext ?_
      simp only [discTri, discFace, ContinuousMap.coe_mk, hy, h₃, Pi.single_zero, mul_zero]
    · rfl
    · exact K.discTri_eq ((hy y j).trans hj) h₃

theorem edgeMiddle_comm {a b : Fin 4} (hab : a ≠ b) : edgeMiddle a b = edgeMiddle b a := by
  rw [edgeMiddle_eq_cellCentre hab, edgeMiddle_eq_cellCentre hab.symm, Finset.pair_comm]

theorem edgeCentre_comm {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (t : Fin T.card) {a b : Fin 4} (hab : a ≠ b) : T.edgeCentre t a b = T.edgeCentre t b a :=
  congrArg (T.cell t) (edgeMiddle_comm hab)

theorem edgeCentre_mem {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (t : Fin T.card) {a b : Fin 4} (hab : a ≠ b) : T.edgeCentre t a b ∈ T.edgeCentres := by
  rcases hab.lt_or_gt with hlt | hlt
  · exact T.mem_edgeCentres.2 ⟨t, a, b, hlt, rfl⟩
  · exact T.mem_edgeCentres.2 ⟨t, b, a, hlt, edgeCentre_comm T t hab.symm⟩

/-- A triangle at an edge, and its corner opposite the edge. -/
def edgeAt (a : α ⊕ β) : ι × Fin 2 :=
  ((K.exists_edge a).choose, (K.exists_edge a).choose_spec.choose)

omit [Fintype ι] in
theorem edge_edgeAt (a : α ⊕ β) : K.edge (K.edgeAt a).1 (K.edgeAt a).2 = a :=
  (K.exists_edge a).choose_spec.choose_spec

omit [Fintype ι] in
theorem eq_of_edgeAt {a a' : α ⊕ β} (hj : (K.edgeAt a').2 = (K.edgeAt a).2)
    (hi : (K.edgeAt a').1 = (K.edgeAt a).1 ∨ ∃ j, j = (K.edgeAt a).2 ∧
      K.edge (K.edgeAt a').1 j = K.edge (K.edgeAt a).1 j) : a = a' := by
  rw [← K.edge_edgeAt a, ← K.edge_edgeAt a', hj]
  rcases hi with hi | ⟨j, rfl, hi⟩
  exacts [by rw [hi], hi.symm]

variable [Nonempty ι]

/-- **The middles of the edges off the inner end**: of that between the two vertices, and of the new
copies of the edges at the vertex. -/
def newEdge : Option (α ⊕ β) → (K.pattern h hs).Space
  | none => (K.collar h hs after).edgeCentre (K.tet h hs after (Classical.arbitrary ι))
      (oldPosition after l) (freshPosition after l)
  | some a => (K.collar h hs after).edgeCentre (K.tet h hs after (K.edgeAt a).1)
      (freshPosition after l) (sidePosition l (K.edgeAt a).2.rev)

omit [Nonempty ι] in
/-- **The middles of the faces off the inner end**: of those over the edges at the vertex, and of
the new copies of the triangles. -/
def newFace : (α ⊕ β) ⊕ ι → (K.pattern h hs).Space
  | .inl a => (K.collar h hs after).faceCentre (K.tet h hs after (K.edgeAt a).1)
      (sidePosition l (K.edgeAt a).2)
  | .inr i => (K.collar h hs after).faceCentre (K.tet h hs after i) (oldPosition after l)

theorem edgeCentre_old_fresh (i : ι) : (K.collar h hs after).edgeCentre (K.tet h hs after i)
    (oldPosition after l) (freshPosition after l) = K.newEdge h hs after none := by
  obtain ⟨-, hne, hside, -⟩ := sidePosition_spec after l
  refine (K.cell_eq_iff h hs after).2 ⟨rfl, .inl fun j => ?_⟩
  rw [edgeMiddle_apply hne, if_neg (by simpa using ⟨(hside j).2, (hside j).1⟩)]

theorem edgeCentre_fresh_side (i : ι) (j : Fin 2) :
    (K.collar h hs after).edgeCentre (K.tet h hs after i) (freshPosition after l)
      (sidePosition l j.rev) = K.newEdge h hs after (some (K.edge i j)) := by
  obtain ⟨hlt, -, hside, -⟩ := sidePosition_spec after l
  have hj := K.edge_edgeAt (K.edge i j)
  have hj' := K.edge_eq_iff hj
  rw [newEdge, hj']
  rw [hj'] at hj
  refine (K.cell_eq_iff h hs after).2 ⟨rfl, .inr (.inr ⟨j, ?_, hj⟩)⟩
  have : sidePosition l j ≠ sidePosition l j.rev := by
    fin_cases j
    exacts [hlt.ne, hlt.ne']
  rw [edgeMiddle_apply (hside _).1.symm, if_neg (by simpa using ⟨(hside j).1, this⟩)]

omit [Nonempty ι] in
theorem faceCentre_side (i : ι) (j : Fin 2) :
    (K.collar h hs after).faceCentre (K.tet h hs after i) (sidePosition l j) =
      K.newFace h hs after (.inl (K.edge i j)) := by
  have hj := K.edge_edgeAt (K.edge i j)
  have hj' := K.edge_eq_iff hj
  rw [newFace, hj']
  rw [hj'] at hj
  exact (K.cell_eq_iff h hs after).2 ⟨rfl, .inr (.inr ⟨j, (faceMiddle_eq_zero_iff _ _).2 rfl, hj⟩)⟩

theorem injective_newEdge : Injective (K.newEdge h hs after) := by
  obtain ⟨-, hne, hside, -⟩ := sidePosition_spec after l
  have hn : ∀ a, K.newEdge h hs after none ≠ K.newEdge h hs after (some a) := fun a he => by
    have := DFunLike.congr_fun ((K.cell_eq_iff h hs after).1 he).1 (oldPosition after l)
    rw [edgeMiddle_apply hne, edgeMiddle_apply (hside _).1.symm, if_pos (.inl rfl),
      if_neg (by simpa using ⟨hne, (hside _).2.symm⟩)] at this
    norm_num at this
  rintro (_ | a) (_ | a') he
  · rfl
  · exact (hn a' he).elim
  · exact (hn a he.symm).elim
  · obtain ⟨hy, hi⟩ := (K.cell_eq_iff h hs after).1 he
    have hval : ∀ r j, edgeMiddle (freshPosition after l) (sidePosition l (Fin.rev r))
        (sidePosition l j) = 0 → j = r := fun r j hj => by
      refine eq_of_ne_rev fun he => ?_
      rw [edgeMiddle_apply (hside _).1.symm, if_pos (.inr (by rw [he]))] at hj
      norm_num at hj
    refine congrArg some (K.eq_of_edgeAt (hval _ _ ?_) ?_)
    · rw [hy, edgeMiddle_apply (hside _).1.symm, if_neg (not_or.2 ⟨(hside _).1, fun he => ?_⟩)]
      exact rev_ne _ (injective_sidePosition l he).symm
    · rcases hi with hi | hi | ⟨j, hj, hi⟩
      · exact absurd (hval _ _ (hi (K.edgeAt a).2.rev)) (rev_ne _)
      · exact .inl hi
      · exact .inr ⟨j, hval _ _ hj, hi⟩

omit [Nonempty ι] in
theorem injective_newFace : Injective (K.newFace h hs after) := by
  obtain ⟨-, -, hside, -⟩ := sidePosition_spec after l
  have hval : ∀ {r j}, faceMiddle (sidePosition l r) (sidePosition l j) = 0 → j = r := fun hj =>
    injective_sidePosition l ((faceMiddle_eq_zero_iff _ _).1 hj)
  have hn : ∀ a i, K.newFace h hs after (.inl a) ≠ K.newFace h hs after (.inr i) := fun a i he =>
    (hside (K.edgeAt a).2).2 ((faceMiddle_eq_zero_iff _ _).1
      (((K.cell_eq_iff h hs after).1 he).1 ▸ (faceMiddle_eq_zero_iff _ _).2 rfl))
  rintro (a | i) (a' | i') he
  · obtain ⟨hy, hi⟩ := (K.cell_eq_iff h hs after).1 he
    refine congrArg Sum.inl (K.eq_of_edgeAt (hval (hy ▸ (faceMiddle_eq_zero_iff _ _).2 rfl)) ?_)
    rcases hi with hi | hi | ⟨j, hj, hi⟩
    · exact absurd (hval (hi (K.edgeAt a).2.rev)) (rev_ne _)
    · exact .inl hi
    · exact .inr ⟨j, hval hj, hi⟩
  · exact (hn a i' he).elim
  · exact (hn a' i he.symm).elim
  · have hz : ∀ j, faceMiddle (oldPosition after l) (sidePosition l j) ≠ 0 := fun j hj =>
      (hside j).2 ((faceMiddle_eq_zero_iff _ _).1 hj)
    rcases ((K.cell_eq_iff h hs after).1 he).2 with hi | hi | ⟨j, hj, -⟩
    exacts [(hz 0 (hi 0)).elim, congrArg Sum.inr hi.symm, (hz j hj).elim]

/-- **There are no other edges off the inner end.** -/
theorem mem_edgeCentres_and_iff (p : (K.pattern h hs).Space) :
    p ∈ (K.collar h hs after).edgeCentres ∧ p.1.2 ≠ 0 ↔ ∃ a, K.newEdge h hs after a = p := by
  obtain ⟨-, hne, hside, hall⟩ := sidePosition_spec after l
  have hpos : ∀ {i a}, a ≠ freshPosition after l → ((K.collar h hs after).edgeCentre
      (K.tet h hs after i) (freshPosition after l) a).1.2 ≠ 0 := fun {i a} ha => by
    rw [edgeCentre, cell_tet]
    dsimp only
    rw [edgeMiddle_apply ha.symm, if_pos (.inl rfl)]
    norm_num
  constructor
  · rintro ⟨hp, hz⟩
    obtain ⟨t, a, b, hab, rfl⟩ := (K.collar h hs after).mem_edgeCentres.1 hp
    obtain ⟨i, rfl⟩ := (K.bijective_tet h hs after).surjective t
    have key : ∀ a, a ≠ freshPosition after l → ∃ c, K.newEdge h hs after c =
        (K.collar h hs after).edgeCentre (K.tet h hs after i) (freshPosition after l) a := by
      intro a ha
      rcases hall a with rfl | rfl | ha'
      · exact ⟨none, by rw [edgeCentre_comm _ _ ha.symm, edgeCentre_old_fresh]⟩
      · exact (ha rfl).elim
      · obtain ⟨j, rfl⟩ : ∃ j : Fin 2, a = sidePosition l j.rev := ha'.elim (⟨1, ·⟩) (⟨0, ·⟩)
        exact ⟨_, (K.edgeCentre_fresh_side h hs after i j).symm⟩
    rw [edgeCentre, cell_tet] at hz
    dsimp only at hz
    rw [edgeMiddle_apply hab.ne, ite_ne_right_iff] at hz
    rcases hz.1 with rfl | rfl
    · exact key b hab.ne'
    · rw [edgeCentre_comm _ _ hab.ne]
      exact key a hab.ne
  · rintro ⟨_ | a, rfl⟩
    · refine ⟨edgeCentre_mem _ _ hne, ?_⟩
      rw [newEdge, edgeCentre_comm _ _ hne]
      exact hpos hne
    · exact ⟨edgeCentre_mem _ _ (hside _).1.symm, hpos (hside _).1⟩

omit [Nonempty ι] in
/-- **There are no other faces off the inner end.** -/
theorem mem_faceCentres_and_iff (p : (K.pattern h hs).Space) :
    p ∈ (K.collar h hs after).faceCentres ∧ p.1.2 ≠ 0 ↔ ∃ a, K.newFace h hs after a = p := by
  obtain ⟨-, hne, hside, hall⟩ := sidePosition_spec after l
  have hpos : ∀ {i a}, ((K.collar h hs after).faceCentre (K.tet h hs after i) a).1.2 ≠ 0 ↔
      a ≠ freshPosition after l := fun {i a} => by
    rw [faceCentre, cell_tet, ne_eq, faceMiddle_eq_zero_iff, eq_comm]
  constructor
  · rintro ⟨hp, hz⟩
    obtain ⟨t, a, rfl⟩ := (K.collar h hs after).mem_faceCentres.1 hp
    obtain ⟨i, rfl⟩ := (K.bijective_tet h hs after).surjective t
    rcases hall a with rfl | rfl | ha
    · exact ⟨.inr i, rfl⟩
    · exact (hpos.1 hz rfl).elim
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 2, a = sidePosition l j := ha.elim (⟨0, ·⟩) (⟨1, ·⟩)
      exact ⟨_, (K.faceCentre_side h hs after i j).symm⟩
  · rintro ⟨a | i, rfl⟩
    · exact ⟨(mem_faceCentres _).2 ⟨_, _, rfl⟩, hpos.2 (hside _).1⟩
    · exact ⟨(mem_faceCentres _).2 ⟨_, _, rfl⟩, hpos.2 hne⟩

open scoped Classical in
/-- **There is one vertex off the inner end.** -/
theorem card_vertexPoints_filter :
    ((K.collar h hs after).vertexPoints.filter fun p => p ∉ {z | z.1.2 = 0}).card = 1 := by
  obtain ⟨-, hne, hside, -⟩ := sidePosition_spec after l
  have hv : ∀ {i a}, ((K.collar h hs after).cell (K.tet h hs after i) (stdSimplex.vertex a)).1.2 ≠ 0
      ↔ a = freshPosition after l := fun {i a} => by
    rw [cell_tet]
    dsimp only
    rw [stdSimplex.vertex_coe, ne_eq, Pi.single_apply, ite_eq_right_iff, Classical.not_imp]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, one_ne_zero⟩⟩
  refine Finset.card_eq_one.2 ⟨(K.collar h hs after).cell
    (K.tet h hs after (Classical.arbitrary ι)) (stdSimplex.vertex (freshPosition after l)), ?_⟩
  ext p
  simp only [Finset.mem_filter, mem_vertexPoints, mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨t, a, rfl⟩, hz⟩
    obtain ⟨i, rfl⟩ := (K.bijective_tet h hs after).surjective t
    obtain rfl := hv.1 hz
    refine (K.cell_eq_iff h hs after).2 ⟨rfl, .inl fun j => ?_⟩
    rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne (hside j).1]
  · rintro rfl
    exact ⟨⟨_, _, rfl⟩, hv.2 rfl⟩

end FurtherTheorems.GraphHQFT.Region.Star

end
