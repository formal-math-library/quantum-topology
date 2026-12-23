/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemColourings
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.CutSystem

/-!
# The faces of a plexus as edges of the cut triangulation

The faces of a plexus are the edges of its triangulation, cut open along the strips.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.CutSystem.exists_edgeCentre`
-/

open Set DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum
open TriangulationB.Simplex (face_vertex face_injective)

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G} {x : ∀ l, Row (Q.mark l)}
  {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
  {S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ}

/-- The edges of the faces of a tetrahedron. -/
theorem face_face_eq_iff (s : Q.T.Simplex 3) {i i' : Fin 4} {j j' : Fin 3} :
    (s.face i).face j = (s.face i').face j' ↔
      ∀ m : Fin 2, i.succAbove (j.succAbove m) = i'.succAbove (j'.succAbove m) := by
  have hv : ∀ i j m, ((s.face i).face j).vertex m = s.vertex (i.succAbove (j.succAbove m)) :=
    fun i j m => by rw [face_vertex, face_vertex]
  constructor
  · intro h m
    rw [← s.vertex.injective.eq_iff, ← hv, ← hv, h]
  · intro h
    refine Subtype.ext (Finset.coe_injective ?_)
    rw [← Finset.range_orderEmbOfFin _ ((s.face i).face j).2.2,
      ← Finset.range_orderEmbOfFin _ ((s.face i').face j').2.2]
    exact congrArg range (funext fun m =>
      (hv i j m).trans ((congrArg _ (h m)).trans (hv i' j' m).symm))

/-- The sides of triangles at one tetrahedron. -/
theorem eq_of_side_eq {s s' : Q.T.Simplex 3} {i i' : Fin 4} (h : Q.side s i = Q.side s' i') :
    s = s' ∧ i = i' :=
  Prod.ext_iff.1
    ((existsUnique_side_eq (Q.side s' i')).unique (y₁ := (s, i)) (y₂ := (s', i')) h rfl)

/-- Sides of two tetrahedra that meet are at glued faces, or the tetrahedra are one. -/
theorem meets_cases {s s' : Q.T.Simplex 3} {i i' : Fin 4} {j j' : Fin 3}
    (h : Q.Meets (Q.side s i, j) (Q.side s' i', j')) :
    (s = s' ∧ ∀ m : Fin 2, i.succAbove (j.succAbove m) = i'.succAbove (j'.succAbove m)) ∨
      (j = j' ∧ s.face i ∉ Q.switches ∧ s' ≠ s ∧ s'.face i' = s.face i) := by
  obtain ⟨he, hc⟩ := h
  have he : (s.face i).face j = (s'.face i').face j' := he
  by_cases hs : s = s'
  · subst hs
    exact Or.inl ⟨rfl, (face_face_eq_iff s).1 he⟩
  rcases hc with ⟨hτ, hn⟩ | ⟨s₀, ⟨k, hk⟩, ⟨k', hk'⟩⟩
  · have hτ : s.face i = s'.face i' := hτ
    have hj : j = j' := face_injective (s'.face i') ((congrArg (·.face j) hτ.symm).trans he)
    exact Or.inr ⟨hj, hn, Ne.symm hs, hτ.symm⟩
  · have hk : Q.side s₀ k = Q.side s i := hk
    have hk' : Q.side s₀ k' = Q.side s' i' := hk'
    exact (hs ((eq_of_side_eq hk).1.symm.trans (eq_of_side_eq hk').1)).elim

/-- The loop of a path with constant paths at its ends. -/
theorem concatMk_eq_of_refl {y z : X} (q : Path y z) (hy : y = x₀) (hz : z = x₀) {p : Path x₀ x₀}
    (hp : ∀ t, p t = q t) : FundamentalGroup.Concat.mk
      ((((Path.refl x₀).cast hy rfl).symm.trans q).trans ((Path.refl x₀).cast hz rfl)) = .mk p := by
  subst hy hz
  obtain rfl : p = q := Path.ext (funext hp)
  exact concatMk_congr ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p))

namespace CutSystem

variable (h : Q.CutSystem S)

/-- The face of the plexus at an edge of a face of a tetrahedron. -/
def face (b : Fin S.system.card × Fin 4) (j : Fin 3) : Q.Face :=
  Quot.mk _ (Q.side (h.tet b.1) b.2, j)

theorem exists_side_eq (b : Q.Side) :
    ∃ a : Fin S.system.card × Fin 4, Q.side (h.tet a.1) a.2 = b := by
  obtain ⟨⟨s, i⟩, hs, -⟩ := existsUnique_side_eq b
  exact ⟨(h.tet.symm s, i), by rwa [h.tet.apply_symm_apply]⟩

/-- Glued faces have the same edges. -/
theorem face_eq_of_mate {a b : Fin S.system.card × Fin 4} (hab : S.system.mate a = some b) :
    h.face a = h.face b := by
  obtain ⟨h₁, -, h₂⟩ := (h.mate_eq_some_iff a b).1 hab
  exact funext fun j => Quot.sound ⟨congrArg (fun t => TriangulationB.Simplex.face t j) h₂.symm,
    Or.inl ⟨h₂.symm, h₁⟩⟩

theorem face_eq_of_succAbove (t : Fin S.system.card) {i i' : Fin 4} {j j' : Fin 3}
    (hm : ∀ m : Fin 2, i.succAbove (j.succAbove m) = i'.succAbove (j'.succAbove m)) :
    h.face (t, i) j = h.face (t, i') j' :=
  Quot.sound ⟨(face_face_eq_iff _).2 hm, Or.inr ⟨_, ⟨i, rfl⟩, ⟨i', rfl⟩⟩⟩

/-- Edges with one middle are at one face of the plexus. -/
theorem face_eq_of_sideCentre_eq {b b' : Fin S.system.card × Fin 4} {j j' : Fin 3}
    (hb : S.system.sideCentre b j = S.system.sideCentre b' j') : h.face b j = h.face b' j' := by
  let F : Fin S.system.card × Fin 4 → (Fin 3 → Q.Face) × Unit := fun a => (h.face a, ())
  have hF : ∀ t, SidesAgree fun i => F (t, i) := fun t i j => by
    fin_cases i <;> fin_cases j <;> exact h.face_eq_of_succAbove t (by decide)
  have hlt : ∀ (i : Fin 4) (j : Fin 3), i.succAbove (j.succAbove 0) < i.succAbove (j.succAbove 1) :=
    fun i j => Fin.strictMono_succAbove i (Fin.strictMono_succAbove j Fin.zero_lt_one)
  have := S.system.pairLabel_eq_of_edgeCentre_eq (φ := F) (fun a b hab =>
    Prod.ext (h.face_eq_of_mate hab) rfl) hF S.isGlued (hlt _ _) (hlt _ _) hb
  exact (hF b.1 b.2 j).trans (this.trans (hF b'.1 b'.2 j').symm)

/-- Edges at one face of the plexus have one middle. -/
theorem sideCentre_eq_of_meets (a b : Fin S.system.card × Fin 4) {j j' : Fin 3}
    (hm : Q.Meets (Q.side (h.tet a.1) a.2, j) (Q.side (h.tet b.1) b.2, j')) :
    S.system.sideCentre a j = S.system.sideCentre b j' := by
  obtain ⟨t, i⟩ := a
  obtain ⟨t', i'⟩ := b
  rcases meets_cases hm with ⟨ht, hm⟩ | ⟨rfl, h'⟩
  · have ht : t = t' := h.tet.injective ht
    have h₀ : i.succAbove (j.succAbove 0) = i'.succAbove (j'.succAbove 0) := hm 0
    have h₁ : i.succAbove (j.succAbove 1) = i'.succAbove (j'.succAbove 1) := hm 1
    show S.system.edgeCentre t _ _ = S.system.edgeCentre t' _ _
    rw [ht, h₀, h₁]
  · exact S.system.sideCentre_mate ((h.mate_eq_some_iff (t, i) (t', i')).2 h') j

/-- **The degree of an edge** is the label of its face. -/
theorem isLabel_face (hη : ∀ v,
      (η ⟨Q.T.vertex v, Q.vertex_mem v⟩).Homotopic ((Path.refl x₀).cast (Q.map_vertex v) rfl))
    (b : Fin S.system.card × Fin 4) (j : Fin 3) :
    Q.IsLabel φ (h.face b j) (colourDeg S.degree S.system (S.system.sideCentre b j)) := by
  obtain ⟨t, i⟩ := b
  have hv : ∀ m, (((h.tet t).face i).face j).vertex m =
      (h.tet t).vertex (i.succAbove (j.succAbove m)) := fun m => by rw [face_vertex, face_vertex]
  have hmem : ∀ m, (((h.tet t).face i).face j).vertex m ∈ (h.tet t).1 := fun m =>
    (vertex_mem_face (a := (Q.side (h.tet t) i, j)) rfl m).2
  obtain ⟨δ, hδ⟩ := exists_through (h.tet t) (hmem 1) (hmem 0)
  obtain ⟨p, hp⟩ := exists_loop δ
  refine ⟨h.tet t, i, j, rfl, δ, hδ, p, hp, ?_⟩
  refine Eq.trans ?_ (colourDeg_edgeCentre _ _ S.isGlued
    (Fin.strictMono_succAbove i (Fin.strictMono_succAbove j Fin.zero_lt_one))).symm
  rw [h.deg_edge t _ _ δ (congrArg Q.T.vertex (hv 1)) (congrArg Q.T.vertex (hv 0)) hδ]
  exact (congrArg φ (concatMk_eq_of_refl (δ.map Q.map.1.1.continuous) _ _ hp).symm).trans
    (holonomy_congr φ _ (hη _).symm (hη _).symm (.refl δ))

end CutSystem

/-- **The faces of a plexus are the edges** of the cut triangulation, with their degrees. -/
theorem CutSystem.exists_edgeCentre (h : Q.CutSystem S) (hη : ∀ v,
      (η ⟨Q.T.vertex v, Q.vertex_mem v⟩).Homotopic ((Path.refl x₀).cast (Q.map_vertex v) rfl)) :
    ∃ E : Q.Face → S.Space, BijOn E univ S.system.edgeCentres ∧
      (∀ t i j, E (Quot.mk _ (Q.side (h.tet t) i, j)) =
        S.system.edgeCentre t (i.succAbove (j.succAbove 0)) (i.succAbove (j.succAbove 1))) ∧
      ∀ r, Q.IsLabel φ r (colourDeg S.degree S.system (E r)) := by
  choose a ha using h.exists_side_eq
  let E : Q.Face → S.Space := Quot.lift (fun b => S.system.sideCentre (a b.1) b.2) fun b c hbc =>
    h.sideCentre_eq_of_meets (a b.1) (a c.1) (by rwa [ha, ha])
  have hE : ∀ b j, E (h.face b j) = S.system.sideCentre b j := fun b j =>
    h.sideCentre_eq_of_meets (a (Q.side (h.tet b.1) b.2)) b (by
      rw [ha]
      exact ⟨rfl, Or.inr ⟨h.tet b.1, ⟨b.2, rfl⟩, ⟨b.2, rfl⟩⟩⟩)
  have hrep : ∀ r : Q.Face, ∃ b j, h.face b j = r := fun r => by
    obtain ⟨⟨b, j⟩, rfl⟩ := Quot.exists_rep r
    exact ⟨a b, j, congrArg (fun b => Quot.mk _ (b, j)) (ha b)⟩
  refine ⟨E, ⟨fun r _ => ?_, fun r _ r' _ hr => ?_, fun z hz => ?_⟩, fun t i j => hE (t, i) j,
    fun r => ?_⟩
  · obtain ⟨b, j, rfl⟩ := hrep r
    rw [hE]
    exact S.system.sideCentre_mem b j
  · obtain ⟨b, j, rfl⟩ := hrep r
    obtain ⟨b', j', rfl⟩ := hrep r'
    rw [hE, hE] at hr
    exact h.face_eq_of_sideCentre_eq hr
  · obtain ⟨t, u, v, huv, rfl⟩ := S.system.mem_edgeCentres.1 hz
    obtain ⟨i, j, rfl, rfl⟩ := TetraSystem.exists_side huv
    exact ⟨h.face (t, i) j, mem_univ _, hE (t, i) j⟩
  · obtain ⟨b, j, rfl⟩ := hrep r
    rw [hE]
    exact h.isLabel_face hη b j

end FurtherTheory.GraphHQFT.PlexusPresentation

end
