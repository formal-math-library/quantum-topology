/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Mark
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Degree
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.SurfacePattern

/-!
# Paths of a mark at all points

The paths of a mark at the vertices of its triangulation are extended to paths at all points of the
surface.  They give the sides of the triangles their degrees.

## Main definitions

* `FurtherTheorems.GraphHQFT.markPath`: the paths.

## Main results

* `FurtherTheorems.GraphHQFT.deg_edgeCurve`: the degrees of the sides.
* `FurtherTheorems.GraphHQFT.exists_toSingular_eq`: the triangles of a mark cover the surface.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.DeltaSurface
open DefectTQFT.TetraSystem (edgeCurve map_edgeCurve)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Curves

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- The edges of a triangle. -/
theorem edgePath_apply (r : T.Simplex 2) (p q : Fin 3)
    (h : {r.vertex p, r.vertex q} ∈ T.complex.faces) (s : I) :
    T.edgePath h s = r.toSingular (edgeCurve p q s) := by
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
  change (T.complex.linePath _ _ _ s : Fin T.numVertices → ℝ) i =
      stdSimplex.map r.vertex (edgeCurve p q s) i
  rw [map_edgeCurve, AbstractSimplicialComplex.linePath_apply,
    AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  change _ = stdSimplex.map ![r.vertex p, r.vertex q] (stdSimplexHomeomorphUnitInterval.symm s) i
  rw [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two]
  have h₀ : stdSimplexHomeomorphUnitInterval.symm s 0 = 1 - (s : ℝ) := rfl
  have h₁ : stdSimplexHomeomorphUnitInterval.symm s 1 = (s : ℝ) := rfl
  simp [h₀, h₁, Pi.single_apply, eq_comm]

end Curves

section Norm

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {Y Y' J : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-- The factor of a colouring does not change along an injective map. -/
theorem Colouring.norm_eq_of_injective [Nonempty R.Label] {i i' : Fintype J}
    {t : J → C(stdSimplex ℝ (Fin 3), Y)} {t' : J → C(stdSimplex ℝ (Fin 3), Y')}
    {d d' : J → Fin 3 → G} {e : Y → Y'} (he : Injective e) (ht : ∀ r q, t' r q = e (t r q))
    (c : Colouring t d R) (c' : Colouring t' d' R) (h : c'.label = c.label) :
    (letI := i'; c'.norm) = letI := i; c.norm := by
  classical
  obtain rfl := Subsingleton.elim i i'
  have hs : ∀ p, Colouring.side t' p = e (Colouring.side t p) := fun p => ht _ _
  refine congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_)
  · simp only [ht]
    rw [← Finset.card_image_of_injective _ he, Finset.image_image]
    rfl
  · refine prod_image_congr (fun p q => by rw [hs, hs, he.eq_iff]) fun p => ?_
    have hf : (uncurry c.label).FactorsThrough (Colouring.side t) := fun p q => c.label_eq _ _ _ _
    have hf' : (uncurry c'.label).FactorsThrough (Colouring.side t') := fun p q =>
      c'.label_eq _ _ _ _
    rw [hf.extend_apply, hf'.extend_apply, h]

/-- Freezing a colouring sees its labels and states only. -/
theorem Region.frozen_eq_of_eq {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)
    (ι : J → P.Index) {t : J → C(stdSimplex ℝ (Fin 3), Y)} {t' : J → C(stdSimplex ℝ (Fin 3), Y')}
    {d d' : J → Fin 3 → G} {c : Colouring t d R} {c' : Colouring t' d' R} (hl : c'.label = c.label)
    (hs : c'.state = c.state) : P.frozen ι c' = P.frozen ι c := by
  funext χ s
  rw [frozen, frozen, hl, hs]

end Norm

variable {X : Type v'} [TopologicalSpace X] {x : X} {N : XManifold.{0} X x 2} (m : Mark x N)

open scoped Classical in
/-- Paths to the base point at all points of a surface that extend those of a mark. -/
def markPath (p : N.M) : Path (N.charMap p) x :=
  if h : ∃ v, m.T.vertex v = p then (m.path h.choose).cast (congrArg _ h.choose_spec.symm) rfl
  else (joined_charMap_basepoint N p).somePath

theorem markPath_eq {p : N.M} {v : Fin m.T.numVertices} (h : m.T.vertex v = p) :
    markPath m p = (m.path v).cast (congrArg _ h.symm) rfl := by
  have key : ∀ {w} (hw : m.T.vertex w = p), (m.path w).cast (congrArg N.charMap hw.symm) rfl =
      (m.path v).cast (congrArg N.charMap h.symm) rfl := fun {w} hw => by
    obtain rfl := m.T.vertex_injective (hw.trans h.symm)
    rfl
  have h' : ∃ v, m.T.vertex v = p := ⟨v, h⟩
  exact (dif_pos h').trans (key h'.choose_spec)

theorem markPath_vertex (v : Fin m.T.numVertices) : markPath m (m.T.vertex v) = m.path v :=
  markPath_eq m rfl

theorem cast_homotopic {y y' : X} {p q : Path y x} (h : p = q) (e : y' = y) :
    (p.cast e rfl).Homotopic (q.cast e rfl) :=
  h ▸ .refl _

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degree of a side of a triangle of a mark, by the paths at all points. -/
theorem deg_edgeCurve (r : m.T.Simplex 2) (i : Fin 3) :
    (pathsDegree φ N.charMap (markPath m)).deg
      ((edgeCurve (i.succAbove 1) (i.succAbove 0)).map r.toSingular.continuous) =
        markDegree m φ r i := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h : {(markEdge r i).1.1, (markEdge r i).1.2} ∈ m.T.complex.faces := (markEdge r i).2.2
  rw [DefectTQFT.SurgeryHQFT.PathDegree.deg_congr _ ((SimplyConnectedSpace.paths_homotopic
    (edgeCurve (i.succAbove 1) (i.succAbove 0))
      (edgeCurve (i.succAbove 0) (i.succAbove 1)).symm).map r.toSingular), ← Path.map_symm,
    DefectTQFT.SurgeryHQFT.PathDegree.deg_symm,
    DefectTQFT.SurgeryHQFT.PathDegree.deg_eq_of_apply_eq _ _ (m.T.edgePath h) fun s =>
      (edgePath_apply r _ _ h s).symm]
  refine Eq.trans ?_ (edgeDegree_of_mem φ m.T N.charMap m.path h).symm
  change (holonomy φ N.charMap (markPath m _) (markPath m _) _)⁻¹ = _
  rw [markPath_vertex, markPath_vertex]

/-- The triangles of a mark cover the surface. -/
theorem exists_toSingular_eq (p : N.M) :
    ∃ (r : m.T.Simplex 2) (q : stdSimplex ℝ (Fin 3)), r.toSingular q = p := by
  obtain ⟨_, _, h⟩ := exists_isTilePattern m.isOfClass (toClosedSurface N).orientation
    (fun a : Empty => a.elim) (fun a => a.elim) (fun a => a.1.elim)
  have := h.iUnion_range.ge (fun hp => (mem_iUnion.1 hp).choose.elim : p ∈ (⋃ _, _)ᶜ)
  exact mem_iUnion.1 this

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {M : XManifold.{0} X x 2}
  (R : Reps k γ)

theorem label_push (e : M.XHomeomorph N) (a : Mark x M) (c : a.Col φ R) :
    (markColouring (a.push e) φ R ((Mark.pushIso e a).colEquiv φ R c)).label =
      (markColouring a φ R c).label :=
  funext₂ fun r i => Mark.Iso.colEquiv_label (Mark.pushIso e a) c (markEdge (T := a.T) r i)

theorem markColouring_state (a : Mark x M) (c : a.Col φ R) (r : a.T.Simplex 2) :
    (markColouring a φ R c).state r = c.2 (markTriangle r) :=
  rfl

theorem state_push (e : M.XHomeomorph N) (a : Mark x M) (c : a.Col φ R) :
    (markColouring (a.push e) φ R ((Mark.pushIso e a).colEquiv φ R c)).state =
      (markColouring a φ R c).state :=
  funext fun r => (markColouring_state φ R (a.push e) _ r).trans
    ((Mark.Iso.colEquiv_triangle (Mark.pushIso e a) c (markTriangle (T := a.T) r)).trans
      (markColouring_state φ R a c r).symm)

end FurtherTheorems.GraphHQFT

end
