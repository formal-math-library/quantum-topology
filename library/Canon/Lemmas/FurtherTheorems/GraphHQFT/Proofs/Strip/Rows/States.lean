/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.CutSystem

/-!
# The triangles of a plexus as faces of the cut triangulation

Every side of a triangle of a plexus is a face of one tetrahedron of the triangulation that is cut
open along the strips.  Only the sides of triangles in no strip are glued.  So the states of the
triangles are those of the cut triangulation.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.CutSystem.card_vertexPoints`: the number of vertices.
* `FurtherTheory.GraphHQFT.PlexusPresentation.CutSystem.bijOn_state`: the states of the faces.
-/

open Set Function DefectTQFT DefectTQFT.SurgeryHQFT

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G} {x : ∀ l, Row (Q.mark l)}
  {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
  {S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ} (h : Q.CutSystem S)

include h in
/-- **The number of vertices.** -/
theorem CutSystem.card_vertexPoints : S.system.vertexPoints.card = Q.T.numVertices := by
  classical
  have hv : ∀ v, ∃ a : Fin S.system.card × Fin 4, (h.tet a.1).vertex a.2 = v := fun v => by
    obtain ⟨t, y, hy⟩ := Q.tetrahedra.cell_surjective (Q.T.vertex v)
    have h₁ : (Q.T.toHomeomorph.symm (Q.T.vertex v)).1 v ≠ 0 := by
      rw [TriangulationB.vertex, Homeomorph.symm_apply_apply, AbstractSimplicialComplex.coe_vertex,
        Pi.single_eq_same]
      exact one_ne_zero
    rw [← hy, cell_tetrahedra, (Q.tet t).symm_toSingular_apply] at h₁
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
    exact ⟨(h.tet.symm (Q.tet t), i), by simpa using (ite_ne_right_iff.1 hi).1⟩
  choose a ha using hv
  have hinj : Injective fun v => S.system.cell (a v).1 (stdSimplex.vertex (a v).2) :=
    fun v w e => by
      rw [← ha v, ← ha w]
      exact (h.cell_vertex_eq_iff ..).1 e
  rw [← Finset.card_fin Q.T.numVertices, ← Finset.card_image_of_injective _ hinj]
  refine congrArg _ (Finset.ext fun p => ?_)
  rw [S.system.mem_vertexPoints, Finset.mem_image]
  constructor
  · rintro ⟨t, i, rfl⟩
    exact ⟨(h.tet t).vertex i, Finset.mem_univ _, (h.cell_vertex_eq_iff ..).2 (ha _)⟩
  · rintro ⟨v, -, rfl⟩
    exact ⟨_, _, rfl⟩

/-- **The sides of triangles as faces of tetrahedra.** -/
def CutSystem.sideEquiv : Fin S.system.card × Fin 4 ≃ Q.Side :=
  (h.tet.prodCongr (.refl _)).trans
    (.ofBijective (fun b => Q.side b.1 b.2) ((bijective_iff_existsUnique _).2 existsUnique_side_eq))

variable (s : {s : Q.Side → ℕ // ∀ t ∉ Q.switches, s (t, false) = s (t, true)})

/-- The states of the faces of the cut triangulation for states of the sides of triangles. -/
def CutSystem.state : S.Space → ℕ :=
  extend (fun a : Fin S.system.card × Fin 4 => S.system.faceCentre a.1 a.2) (s.1 ∘ h.sideEquiv)
    fun _ => Classical.arbitrary ℕ

theorem CutSystem.state_faceCentre (a : Fin S.system.card × Fin 4) :
    h.state s (S.system.faceCentre a.1 a.2) = s.1 (h.sideEquiv a) := by
  refine FactorsThrough.extend_apply (f := fun a : Fin S.system.card × Fin 4 =>
    S.system.faceCentre a.1 a.2) (fun a b hab => ?_) _ a
  rcases S.system.eq_or_mate_of_faceCentre_eq hab with rfl | hm
  · rfl
  obtain ⟨hn, -, he⟩ := (h.mate_eq_some_iff a b).1 hm
  have hs := s.2 _ hn
  have key : ∀ o o', s.1 ((h.tet a.1).face a.2, o) = s.1 ((h.tet a.1).face a.2, o') := by
    rintro (_ | _) (_ | _)
    exacts [rfl, hs, hs.symm, rfl]
  exact (key _ _).trans (congrArg (fun t => s.1 (t, _)) he.symm)

/-- **States of the triangles are states of the faces** of the cut triangulation. -/
theorem CutSystem.bijOn_state (col : S.Space → Finset ℕ) :
    BijOn h.state {s | ∀ a, s.1 (h.sideEquiv a) ∈ col (S.system.faceCentre a.1 a.2)}
      {χ | (∀ x ∈ S.system.faceCentres, χ x ∈ col x) ∧
        ∀ x ∉ S.system.faceCentres, χ x = Classical.arbitrary ℕ} := by
  have h₀ : ∀ s, ∀ x ∉ S.system.faceCentres, h.state s x = Classical.arbitrary ℕ := fun s x hx =>
    extend_apply' _ _ _ fun ⟨a, ha⟩ => hx (S.system.mem_faceCentres.2 ⟨_, _, ha⟩)
  refine ⟨fun s hs => ⟨fun x hx => ?_, h₀ s⟩, fun s _ s' _ e => ?_, fun χ hχ => ?_⟩
  · obtain ⟨t, j, rfl⟩ := S.system.mem_faceCentres.1 hx
    rw [h.state_faceCentre s (t, j)]
    exact hs (t, j)
  · refine Subtype.ext (funext fun c => ?_)
    obtain ⟨a, rfl⟩ := h.sideEquiv.surjective c
    rw [← h.state_faceCentre, e, h.state_faceCentre]
  · let s (c : Q.Side) : ℕ := χ (S.system.faceCentre (h.sideEquiv.symm c).1 (h.sideEquiv.symm c).2)
    have hs : ∀ a, s (h.sideEquiv a) = χ (S.system.faceCentre a.1 a.2) := fun a => by
      simp only [s, Equiv.symm_apply_apply]
    have hs' : ∀ t ∉ Q.switches, s (t, false) = s (t, true) := fun t ht => by
      obtain ⟨a, ha⟩ := h.sideEquiv.surjective (t, false)
      obtain ⟨c, hc⟩ := h.sideEquiv.surjective (t, true)
      have ha' : (h.tet a.1).face a.2 = t := congrArg Prod.fst ha
      have hc' : (h.tet c.1).face c.2 = t := congrArg Prod.fst hc
      rw [← ha, ← hc, hs, hs]
      refine congrArg χ (S.system.cell_face a c ((h.mate_eq_some_iff a c).2
        ⟨ha'.symm ▸ ht, fun e => ?_, hc'.trans ha'.symm⟩) _)
      · obtain rfl : c = a := Prod.ext (h.tet.injective e)
          ((h.tet a.1).face_injective (by rw [ha', ← e, hc']))
        simpa using ha.symm.trans hc
    refine ⟨⟨s, hs'⟩, fun a => ?_, funext fun x => ?_⟩
    · exact (congrArg (· ∈ _) (hs a)).mpr (hχ.1 _ (S.system.mem_faceCentres.2 ⟨_, _, rfl⟩))
    · by_cases hx : x ∈ S.system.faceCentres
      · obtain ⟨t, j, rfl⟩ := S.system.mem_faceCentres.1 hx
        exact (h.state_faceCentre ⟨s, hs'⟩ (t, j)).trans (hs (t, j))
      · exact (h₀ _ x hx).trans (hχ.2 x hx).symm

end FurtherTheory.GraphHQFT.PlexusPresentation

end
