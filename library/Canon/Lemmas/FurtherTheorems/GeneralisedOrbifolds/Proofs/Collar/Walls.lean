/-
The walls of a triangulated cylinder in columns can be empty.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Empty
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Prism
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.GluedPairs

/-!
# Empty walls

Let a cylinder whose tetrahedra stand in columns be a part of a triangulated bordism.  The faces
between its columns are emptied one after the other, in the order of their last vertices.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.exists_emptyWalls`: colours with empty walls.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Points

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- A face of the system of a triangulated bordism is a triangle, read backwards. -/
theorem faceMapping_orbifoldSystem (a : Fin (orbifoldSystem t).card × Fin 4)
    (w : stdSimplex ℝ (Fin 3)) : faceMapping (orbifoldSystem t) a w =
      ((orbifoldTet t a.1).face a.2.rev).toSingular (stdSimplex.map Fin.rev w) := by
  refine (orbifoldSystem_cell t a.1 _).trans (congrArg t.toTriangulation.toHomeomorph
    (Subtype.ext ?_))
  show (stdSimplex.map (orbifoldTet t a.1).vertex _ : Fin t.toTriangulation.numVertices → ℝ) =
    stdSimplex.map ((orbifoldTet t a.1).face a.2.rev).vertex (stdSimplex.map Fin.rev w)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  refine congrArg (fun f => (stdSimplex.map f w : Fin t.toTriangulation.numVertices → ℝ))
    (funext fun i => ?_)
  rw [comp_apply, comp_apply, comp_apply, TriangulationB.Simplex.vertex_face, Fin.rev_succAbove]

/-- The centre of the lowest edge of a face has weights at its last vertices. -/
theorem map_rev_cellCentre {i : Fin 3} (hi : i ≠ 0) :
    stdSimplex.map (Fin.rev (n := 3)) (cellCentre {2}ᶜ) i ≠ 0 := by
  have h := map_cellCentre Fin.revPerm.toEmbedding (S := ({2}ᶜ : Finset (Fin 3))) (by decide)
  rw [show stdSimplex.map (Fin.rev (n := 3)) (cellCentre {2}ᶜ) = _ from h,
    cellCentre_pos (by decide)]
  revert hi
  fin_cases i <;> decide

/-- A face through the centre of the lowest edge of another one has its last vertices. -/
theorem vertex_mem_of_faceMapping_mem {a b : Fin (orbifoldSystem t).card × Fin 4}
    (h : faceMapping (orbifoldSystem t) a (cellCentre {2}ᶜ) ∈
      range (faceMapping (orbifoldSystem t) b)) {i : Fin 3} (hi : i ≠ 0) :
    ((orbifoldTet t a.1).face a.2.rev).vertex i ∈ ((orbifoldTet t b.1).face b.2.rev).1 := by
  obtain ⟨w, hw⟩ := h
  rw [faceMapping_orbifoldSystem, faceMapping_orbifoldSystem] at hw
  by_contra hv
  have h2 := congrFun (TriangulationB.Simplex.map_vertex_eq_of_toSingular_eq hw)
    (((orbifoldTet t a.1).face a.2.rev).vertex i)
  rw [TriangulationB.Simplex.map_vertex_apply, (AbstractSimplicialComplex.map_mem_closedFace
    ((orbifoldTet t b.1).face b.2.rev).vertex (Finset.orderEmbOfFin_mem _ _) _).2 _ hv] at h2
  exact map_rev_cellCentre hi h2.symm

/-- If the centre of the lowest edge of a face is in the boundary, then its last vertices are in the
ends. -/
theorem vertex_mem_ends (ht : t.IsFull) {a : Fin (orbifoldSystem t).card × Fin 4}
    (h : faceMapping (orbifoldSystem t) a (cellCentre {2}ᶜ) ∈
      (𝓡∂ (2 + 1)).boundary W.carrier) {i : Fin 3} (hi : i ≠ 0) :
    ((orbifoldTet t a.1).face a.2.rev).vertex i ∈ range t.inVertex ∪ range t.outVertex := by
  have hB := isBoundaryVertexSet_range (boundary_eq_endsCollar W) ht.toFullEnds.injective_endsVertex
    ht.toFullEnds.image_endsVertex_mem_iff ht.toFullEnds.apply_endsVertex
  rw [faceMapping_orbifoldSystem] at h
  obtain ⟨u, -, hu⟩ := Finset.mem_image.1 ((hB _).1 h (((orbifoldTet t a.1).face a.2.rev).vertex i)
    (by
      refine (TriangulationB.Simplex.map_vertex_apply _ _ _).trans_ne ?_
      exact map_rev_cellCentre hi))
  induction u using Fin.addCases with
  | left v => exact Or.inl ⟨v, (ht.toFullEnds.endsVertex_castAdd v).symm.trans hu⟩
  | right v => exact Or.inr ⟨v, (ht.toFullEnds.endsVertex_natAdd v).symm.trans hu⟩

/-- The cells of the system of a triangulated bordism are injective. -/
theorem injective_cell_orbifoldSystem (a : Fin (orbifoldSystem t).card) :
    Injective ((orbifoldSystem t).cell a) := fun x y h => by
  rw [orbifoldSystem_cell, orbifoldSystem_cell] at h
  have e := congrArg (stdSimplex.map Fin.rev)
    ((orbifoldTet t a).isEmbedding_toSingular.injective h)
  rwa [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, Fin.rev_involutive.comp_self,
    stdSimplex.map_id_apply, stdSimplex.map_id_apply] at e

end Points

section Walls

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V W₂ : BordismB S.surface S'.surface} {n : ℤ}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {K : BordismTriangulation (BordismB.cylinder S.surface) τ τ}
  {π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {j₁ : (BordismB.cylinder S.surface).carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
  {t₂ : BordismTriangulation W₂ τ τ'} {t : BordismTriangulation V τ τ'}
  {g₁ : Fin K.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

include hθ hr hD hθ' hr' in
/-- **The walls between the columns can all get the colour `𝟙`.** -/
theorem IsColumnar.exists_emptyWalls (hK : IsColumnar K π)
    (h : IsGluedTriangulation j₁ j₂ K t₂ t g₁ g₂) {d : (orbifoldSystem t).DualData D.CrossingObject}
    {p} (hp : IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p) :
    ∃ d' : (orbifoldSystem t).DualData D.CrossingObject,
      IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧
        ∀ x, d'.obj (h.tetEquiv (.inl x), 1) = 𝟙_ _ ∧ d'.obj (h.tetEquiv (.inl x), 2) = 𝟙_ _ := by
  classical
  -- the walls, with their vertices
  let a : Fin (orbifoldSystem K).card × Fin 2 → Fin (orbifoldSystem t).card × Fin 4 :=
    fun x => (h.tetEquiv (.inl x.1), x.2.succ.castSucc)
  have hv : ∀ x i, ((orbifoldTet t (a x).1).face (a x).2.rev).vertex i =
      g₁ ((orbifoldTet K x.1).vertex ((a x).2.rev.succAbove i)) := fun x i => by
    rw [TriangulationB.Simplex.vertex_face, h.orbifoldTet_tetEquiv_inl, h.left_vertex]
    rfl
  have hv₀ : ∀ x, ((orbifoldTet t (a x).1).face (a x).2.rev).vertex 0 =
      g₁ ((orbifoldTet K x.1).vertex 0) := fun ⟨x, i⟩ => by
    rw [hv]
    fin_cases i <;> rfl
  have hv₂ : ∀ x, ((orbifoldTet t (a x).1).face (a x).2.rev).vertex 2 =
      g₁ ((orbifoldTet K x.1).vertex 3) := fun ⟨x, i⟩ => by
    rw [hv]
    fin_cases i <;> rfl
  have key : ∀ s : Finset (Fin (orbifoldSystem K).card × Fin 2),
      ∃ d' : (orbifoldSystem t).DualData D.CrossingObject,
        IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧ ∀ x ∈ s, d'.obj (a x) = 𝟙_ _ := by
    intro s
    refine Finset.induction_on_max_value (fun x : Fin (orbifoldSystem K).card × Fin 2 =>
      (orbifoldTet K x.1).vertex 3) s ⟨d, hp, by simp⟩ fun x s hx hmax ⟨d₁, hd₁, hs⟩ => ?_
    have hin : faceMapping (orbifoldSystem t) (a x) (cellCentre {2}ᶜ) ∉
        (𝓡∂ (2 + 1)).boundary V.carrier := fun hb => by
      have hlt : (orbifoldTet K x.1).vertex 0 < (orbifoldTet K x.1).vertex 3 :=
        (orbifoldTet K x.1).vertex.strictMono (by decide)
      rcases vertex_mem_ends h.isFull hb (i := 2) (by decide) with ⟨v, e⟩ | ⟨v, e⟩ <;> rw [hv₂] at e
      · rw [h.inVertex_eq] at e
        replace e := h.isAmalgam.strictMono₀.injective e
        obtain ⟨w, e'⟩ : (orbifoldTet K x.1).vertex 0 ∈ range K.inVertex := by
          by_contra hn
          exact (hK.inVertex_lt _ v hn).not_gt (e ▸ hlt)
        have := hK.map_eq (orbifoldTet K x.1)
        rw [← e, ← e', hK.map_inVertex, hK.map_inVertex] at this
        exact hlt.ne (e'.symm.trans ((congrArg _ this).trans e))
      · rw [h.outVertex_eq] at e
        obtain ⟨u, -, e'⟩ := h.isAmalgam.inter _ _ e.symm
        exact h.isFull_right.ne _ _ e'
    obtain ⟨d', hd', hx', hkeep⟩ := exists_emptied hθ hr hD hθ' hr'
      (isOriented_orbifoldSystem t) (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _)
      injective_cell_orbifoldSystem hin hd₁
    refine ⟨d', hd', fun y hy => ?_⟩
    obtain rfl | hy := Finset.mem_insert.1 hy
    · exact hx'
    by_cases hm : faceMapping (orbifoldSystem t) (a x) (cellCentre {2}ᶜ) ∈
        range (faceMapping (orbifoldSystem t) (a y))
    · refine (obj_eq_of_face_eq (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
        (((orbifoldTet t (a y).1).face (a y).2.rev).2.2.trans
          ((orbifoldTet t (a x).1).face (a x).2.rev).2.2.symm).le))).symm.trans hx'
      obtain ⟨i, rfl⟩ := LatticeConjectures.exists_vertex_eq hv
      rcases eq_or_ne i 0 with rfl | hi
      · obtain ⟨i, e⟩ := LatticeConjectures.exists_vertex_eq
          (vertex_mem_of_faceMapping_mem hm (i := 2) (by decide))
        have hle := e.symm.trans_le (((orbifoldTet t (a y).1).face (a y).2.rev).vertex.monotone
          (Fin.le_last i))
        rw [hv₂, show Fin.last 2 = 2 from rfl, hv₂, h.isAmalgam.strictMono₀.le_iff_le] at hle
        rw [hv₀, (hK.vertex_eq_iff _ _).1 (hle.antisymm (hmax y hy)), ← hv₀]
        exact Finset.orderEmbOfFin_mem _ _ _
      · exact vertex_mem_of_faceMapping_mem hm hi
    · rw [hkeep _ hm, hs y hy]
  obtain ⟨d', hd', hs⟩ := key Finset.univ
  exact ⟨d', hd', fun x => ⟨hs (x, 0) (Finset.mem_univ _), hs (x, 1) (Finset.mem_univ _)⟩⟩

end Walls

end FurtherTheorems.GeneralisedOrbifolds

end
