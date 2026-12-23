/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSweep
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkMiddles
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Colouring

/-!
# Colourings of marks as colourings of triangles

A mark of an X-surface is a triangulation with paths to the base point.  Its colourings are those of
the triangles, with the degrees that the paths give to the sides.

## Main definitions

* `FurtherTheorems.GraphHQFT.markEdge`, `markTriangle`: the edges and triangles of a triangulation.
* `FurtherTheorems.GraphHQFT.markDegree`: the degrees of the sides.
* `FurtherTheorems.GraphHQFT.markColouring`: the colourings.

## Main results

* `FurtherTheorems.GraphHQFT.isMarkValue_iff`: values at the middles of a mark.
* `FurtherTheorems.GraphHQFT.norm_markColouring`: the factor of a colouring in a gluing.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex HQFT
  HQFT.StateSum FieldTheoryResults.DeltaSurface
open DefectTQFT.TetraSystem (map_edgeMiddle)
open FieldTheoryResults.RimSystem (edgePoint trianglePoint injective_edgePoint IsMarkValue
  exists_vertices_mem)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Triangulation

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- The side of a triangle opposite a vertex, as an edge. -/
def markEdge (r : T.Simplex 2) (i : Fin 3) : T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  ⟨(r.vertex (i.succAbove 0), r.vertex (i.succAbove 1)),
    r.vertex.strictMono (Fin.strictMono_succAbove i (by decide)),
    (r.edge _ _ (Fin.strictMono_succAbove i (by decide : (0 : Fin 2) < 1))).2.1⟩

/-- A triangle with its vertices in order. -/
def markTriangle (r : T.Simplex 2) : T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨(r.vertex 0, r.vertex 1, r.vertex 2), r.vertex.strictMono (by decide),
    r.vertex.strictMono (by decide), T.down_closed _ r.2.1 _ (by
      simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
      (Finset.insert_nonempty _ _)⟩

theorem edgePoint_markEdge (r : T.Simplex 2) (i : Fin 3) :
    edgePoint T (markEdge r i) = r.toSingular (sideMiddlePoint i) := by
  refine congrArg T.toHomeomorph (Subtype.ext (congrArg
    (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ)) ?_))
  rw [← edgeMiddle_succAbove, map_edgeMiddle]
  rfl

theorem trianglePoint_markTriangle (r : T.Simplex 2) :
    trianglePoint T (markTriangle r) = r.toSingular stdSimplex.barycenter := by
  refine congrArg T.toHomeomorph (Subtype.ext (congrArg
    (fun g : Fin 3 → Fin T.numVertices =>
      (stdSimplex.map g stdSimplex.barycenter : Fin T.numVertices → ℝ)) (funext fun i => ?_)))
  fin_cases i <;> rfl

theorem markTriangle_bijective : Bijective (markTriangle (T := T)) := by
  refine ⟨fun r r' h => Subtype.ext (Finset.coe_injective ?_), fun f => ?_⟩
  · have h' : r.vertex = r'.vertex := DFunLike.coe_injective (funext fun i => by
      fin_cases i
      exacts [congrArg (fun f => f.1.1) h, congrArg (fun f => f.1.2.1) h,
        congrArg (fun f => f.1.2.2) h])
    rw [← Finset.range_orderEmbOfFin _ r.2.2, ← Finset.range_orderEmbOfFin _ r'.2.2]
    exact congrArg (fun g : Fin 3 ↪o Fin T.numVertices => range g) h'
  have hmono : StrictMono ![f.1.1, f.1.2.1, f.1.2.2] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [f.2.1, f.2.2.1]
  let r : T.Simplex 2 := ⟨_, f.2.2.2, Finset.card_eq_three.2 ⟨f.1.1, f.1.2.1, f.1.2.2,
    f.2.1.ne, (f.2.1.trans f.2.2.1).ne, f.2.2.1.ne, rfl⟩⟩
  have hv : ![f.1.1, f.1.2.1, f.1.2.2] = ⇑r.vertex := by
    refine Finset.orderEmbOfFin_unique r.2.2 (fun i => ?_) hmono
    fin_cases i <;> simp [r]
  refine ⟨r, Subtype.ext ?_⟩
  show (r.vertex 0, r.vertex 1, r.vertex 2) = f.1
  rw [← hv]
  rfl

end Triangulation

variable {X : Type v'} [TopologicalSpace X] {x : X} {N : XManifold.{0} X x 2} (m : Mark x N)

/-- Every edge of a mark is a side of a triangle. -/
theorem exists_markEdge_eq (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ r i, markEdge (T := m.T) r i = e := by
  obtain ⟨r, hr⟩ := exists_vertices_mem m e.2.2
  obtain ⟨p, hp⟩ := hr e.1.1 (Finset.mem_insert_self _ _)
  obtain ⟨q, hq⟩ := hr e.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hpq : p < q := r.vertex.lt_iff_lt.1 (hp ▸ hq ▸ e.2.1)
  obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 3, i.succAbove 0 = p ∧ i.succAbove 1 = q := by
    clear hp hq
    revert p q
    decide
  exact ⟨r, i, Subtype.ext (Prod.ext hp hq)⟩

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degree of a side of a triangle of a mark. -/
def markDegree (r : m.T.Simplex 2) (i : Fin 3) : G :=
  m.deg φ (markEdge r i).1.1 (markEdge r i).1.2

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- A colouring of a mark as one of its triangles. -/
def toColouring (c : m.Col φ R) :
    Colouring (fun r : m.T.Simplex 2 => r.toSingular) (markDegree m φ) R where
  label r i := m.label φ R c.1 (markEdge r i)
  state r := c.2 (markTriangle r)
  label_mem r i := R.mem_labelsOfDegree.2 rfl
  label_eq r i r' i' h := congrArg _ (injective_edgePoint m.T (by
    rw [edgePoint_markEdge, edgePoint_markEdge]
    exact h))
  state_lt r := (c.2 (markTriangle r)).2

theorem toColouring_bijective : Bijective (toColouring m φ R) := by
  constructor
  · rintro ⟨ℓ, σ⟩ ⟨ℓ', σ'⟩ h
    have h₁ := congrArg Colouring.label h
    have h₂ := congrArg Colouring.state h
    obtain rfl : ℓ = ℓ' := funext fun e => by
      obtain ⟨r, i, rfl⟩ := exists_markEdge_eq m e
      exact eq_of_heq (Sigma.mk.inj (congrFun₂ h₁ r i)).2
    refine Sigma.ext rfl (heq_of_eq (funext fun t => ?_))
    obtain ⟨r, rfl⟩ := markTriangle_bijective.2 t
    exact Fin.ext (congrFun h₂ r)
  · intro c
    choose r i hri using exists_markEdge_eq m
    have hdeg : ∀ e, (c.label (r e) (i e)).1 = m.deg φ e.1.1 e.1.2 := fun e => by
      refine (R.mem_labelsOfDegree.1 (c.label_mem _ _)).trans ?_
      rw [markDegree, hri]
    let ℓ : m.EdgeColouring φ R := fun e => Fin.cast (congrArg R.n (hdeg e))
      (c.label (r e) (i e)).2
    have hℓ : ∀ r' i', m.label φ R ℓ (markEdge r' i') = c.label r' i' := fun r' i' => by
      refine Eq.trans (Eq.symm (Sigma.ext (hdeg _) ((Fin.heq_ext_iff (congrArg R.n (hdeg _))).2
        rfl))) (c.label_eq _ _ _ _ ?_)
      rw [← edgePoint_markEdge, ← edgePoint_markEdge, hri]
    let s := Equiv.ofBijective _ (markTriangle_bijective (T := m.T))
    have hlt : ∀ f, c.state (s.symm f) < R.rank (m.label φ R ℓ f.edge0) (m.label φ R ℓ f.edge1)
        (m.label φ R ℓ f.edge2) := fun f => by
      obtain ⟨r', rfl⟩ := s.surjective f
      have h := c.state_lt r'
      rw [← hℓ, ← hℓ, ← hℓ] at h
      rw [s.symm_apply_apply]
      exact h
    exact ⟨⟨ℓ, fun f => ⟨_, hlt f⟩⟩, Colouring.ext (funext₂ hℓ)
      (funext fun r' => congrArg c.state (s.symm_apply_apply r'))⟩

/-- **The colourings of a mark are those of its triangles.** -/
def markColouring :
    m.Col φ R ≃ Colouring (fun r : m.T.Simplex 2 => r.toSingular) (markDegree m φ) R :=
  .ofBijective _ (toColouring_bijective m φ R)

/-- The values at the middles of a mark are those of a colouring of its triangles. -/
theorem isMarkValue_iff {W : XCobordism.{0} X x 2} (incl : N.M → W.W) (c : m.Col φ R)
    (χ : W.W → R.Label) (s : W.W → ℕ) : IsMarkValue φ R m incl c χ s ↔
      (∀ r i, χ (incl (r.toSingular (sideMiddlePoint i))) = (markColouring m φ R c).label r i) ∧
        ∀ r, s (incl (r.toSingular stdSimplex.barycenter)) = (markColouring m φ R c).state r := by
  refine and_congr ⟨fun h r i => ?_, fun h e => ?_⟩ ⟨fun h r => ?_, fun h f => ?_⟩
  · rw [← edgePoint_markEdge, h]
    rfl
  · obtain ⟨r, i, rfl⟩ := exists_markEdge_eq m e
    rw [edgePoint_markEdge, h]
    rfl
  · rw [← trianglePoint_markTriangle, h]
    rfl
  · obtain ⟨r, rfl⟩ := markTriangle_bijective.2 f
    rw [trianglePoint_markTriangle, h]
    rfl

/-- **The factor of a colouring of a mark in a gluing** is the inverse of its weights. -/
theorem norm_markColouring (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (c : m.Col φ (Reps.ofFamily hγ n S hS)) :
    (markColouring m φ _ c).norm = (gradedWeight hS m.T (m.colEquivGraded hγ hS
      (α := fun e => (m.deg φ e.1.1 e.1.2)⁻¹) (fun _ => (inv_inv _).symm) c))⁻¹ := by
  classical
  have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let := Fintype.ofFinite m.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [gradedWeight, finprod_eq_prod_of_fintype, mul_inv, inv_pow, inv_inv, Colouring.norm]
  refine congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_)
  · refine (congrArg Finset.card (Finset.ext fun y => ?_)).trans
      ((Finset.card_image_of_injective _ m.T.vertex_injective).trans (Finset.card_fin _))
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      FieldTheoryResults.Orbifold.toSingular_vertex]
    refine ⟨fun ⟨r, i, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ?_⟩
    obtain ⟨r, hr⟩ := exists_vertices_mem m (m.T.singleton_mem v)
    obtain ⟨i, rfl⟩ := hr v (Finset.mem_singleton_self v)
    exact ⟨r, i, h⟩
  · have hfac : (uncurry (markColouring m φ _ c).label).FactorsThrough
        (Colouring.side fun r : m.T.Simplex 2 => r.toSingular) := fun p q h =>
      Colouring.label_eq _ _ _ _ _ h
    have himage : (Finset.univ.image (Colouring.side fun r : m.T.Simplex 2 => r.toSingular)) =
        Finset.univ.image (edgePoint m.T) := Finset.ext fun y => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      refine ⟨fun ⟨r, i, h⟩ => ⟨markEdge r i, (edgePoint_markEdge r i).trans h⟩, fun ⟨e, h⟩ => ?_⟩
      obtain ⟨r, i, rfl⟩ := exists_markEdge_eq m e
      exact ⟨r, i, (edgePoint_markEdge r i).symm.trans h⟩
    rw [himage, Finset.prod_image fun _ _ _ _ h => injective_edgePoint m.T h]
    refine Finset.prod_congr rfl fun e _ => ?_
    obtain ⟨r, i, rfl⟩ := exists_markEdge_eq m e
    rw [edgePoint_markEdge]
    exact congrArg _ (hfac.extend_apply _ (r, i))

end FurtherTheorems.GraphHQFT

end
