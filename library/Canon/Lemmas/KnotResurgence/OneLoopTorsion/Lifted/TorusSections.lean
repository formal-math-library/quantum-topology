/-
Parallel sections over a cusp torus of a triangulated ideal gluing.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.CuspVectors
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Parallel sections over a cusp torus

The vectors of the chosen classes at the vertices of a triangulation form a parallel section over
the cusp tori.  Along a loop whose free homotopy class has a single fixed line, every parallel
section is a multiple of it.

* `TuraevViro.GluedTetrahedra.exists_conj_of_track`: the classes of freely homotopic loops.
* `TuraevViro.GluedTetrahedra.Decoration.apply_edgeLoop_mulVec_cuspVec`: the section is parallel.
* `TuraevViro.GluedTetrahedra.Decoration.exists_conj_apply_cuspVec`: conjugation to a loop based
  at a truncation triangle.
* `TuraevViro.GluedTetrahedra.Decoration.exists_eq_smul_cuspVec`: uniqueness on one vertex.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.Spinor
open scoped unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}

/-- Loops moved into each other along a track have conjugate classes. -/
theorem exists_conj_of_track {x y : M} (ℓ : Path.Homotopic.Quotient y y)
    (q : Path.Homotopic.Quotient x x) (η : Path.Homotopic.Quotient y x)
    (hcomm : ℓ.trans η = η.trans q) (cy : Path.Homotopic.Quotient x₀ y)
    (c : Path.Homotopic.Quotient x₀ x) :
    ∃ a : FundamentalGroup M x₀, (FundamentalGroup.toPath a).trans c = cy.trans η ∧
      FundamentalGroup.fromPath (c.trans (q.trans c.symm)) * a =
        a * FundamentalGroup.fromPath (cy.trans (ℓ.trans cy.symm)) := by
  refine ⟨FundamentalGroup.fromPath ((cy.trans η).trans c.symm), ?_, ?_⟩
  · simp [FundamentalGroup.toPath, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.trans_assoc]
  · simp only [FundamentalGroup.mul_def, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc c.symm c, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc cy.symm cy,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc ℓ η, hcomm, Path.Homotopic.Quotient.trans_assoc]

namespace Decoration

variable (D : T.Decoration) (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  {R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ}
  (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b)) (hloc : T.HasLocalCharts γ)
include hA hloc

/-- A loop in the tori fixes the vector of the class that it closes. -/
theorem apply_mulVec_cuspVec_of_loop {y : M} (c : Path.Homotopic.Quotient x₀ y) (ℓ : Path y y)
    (hℓ : ∀ s, ∃ h, ℓ s ∈ T.cuspTorus h) :
    R (FundamentalGroup.fromPath (c.trans ((Path.Homotopic.Quotient.mk ℓ).trans c.symm))) *ᵥ
      D.cuspVec γ R c = D.cuspVec γ R c := by
  set g := FundamentalGroup.fromPath (c.trans ((Path.Homotopic.Quotient.mk ℓ).trans c.symm))
  have h1 := D.cuspVec_trans_mk γ hA hloc c ℓ hℓ
  rw [show c.trans (Path.Homotopic.Quotient.mk ℓ) = (FundamentalGroup.toPath g).trans c by
      simp [g, FundamentalGroup.toPath, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.trans_assoc], D.cuspVec_trans_left γ hA g c] at h1
  conv_lhs => rw [← h1, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

/-- **The vectors at the vertices are parallel along the edges in the tori.** -/
theorem apply_edgeLoop_mulVec_cuspVec (K : TriangulationB M)
    (γK : ∀ x, Path.Homotopic.Quotient x₀ x) {v w : Fin K.numVertices} (hvw : {v, w} ∈ K.faces)
    (hA' : K.carrier {v, w} ⊆ ⋃ h, T.cuspTorus h) :
    R (K.edgeLoop γK v w) *ᵥ D.cuspVec γ R (γK (K.vertex v)) =
      D.cuspVec γ R (γK (K.vertex w)) := by
  have hmem : ∀ s, ∃ h, K.edgePath hvw s ∈ T.cuspTorus h := fun s => mem_iUnion.1 <| hA'
    ⟨_, show (1 - (s : ℝ)) • (K.complex.vertex v : Fin K.numVertices → ℝ) +
        (s : ℝ) • (K.complex.vertex w : Fin K.numVertices → ℝ) ∈ _ by
      rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
      exact AbstractSimplicialComplex.convex_closedFace {v, w}
        (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self v {w}))
        (AbstractSimplicialComplex.single_mem_closedFace
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
          (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _), rfl⟩
  have h1 := D.cuspVec_trans_mk γ hA hloc (γK (K.vertex v)) (K.edgePath hvw) hmem
  rw [show (γK (K.vertex v)).trans (Path.Homotopic.Quotient.mk (K.edgePath hvw)) =
      (FundamentalGroup.toPath (K.edgeLoop γK v w)).trans (γK (K.vertex w)) by
    simp [TriangulationB.edgeLoop, dif_pos hvw, FundamentalGroup.toPath,
      FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc],
    D.cuspVec_trans_left γ hA] at h1
  rw [← h1, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

/-- **Conjugation to a loop based at a truncation triangle.** -/
theorem exists_conj_apply_cuspVec {t : T.Tet} {p : truncatedTetrahedron (T.ideal t)} {a : Fin 4}
    (hp : (p : Fin 4 → ℝ) a = 2 / 3) {x y : M} (hx : T.tetMap t p = x) (ℓ : Path y y)
    (q : Path x x) (η : Path y x) (hη : ∀ s, ∃ h, η s ∈ T.cuspTorus h)
    (hcomm : (Path.Homotopic.Quotient.mk ℓ).trans (Path.Homotopic.Quotient.mk η) =
      (Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk q))
    (cy : Path.Homotopic.Quotient x₀ y) :
    ∃ b : FundamentalGroup M x₀,
      FundamentalGroup.fromPath (((T.chartClass γ t 1 p).cast rfl hx.symm).trans
        ((Path.Homotopic.Quotient.mk q).trans ((T.chartClass γ t 1 p).cast rfl hx.symm).symm)) * b =
          b * FundamentalGroup.fromPath (cy.trans ((Path.Homotopic.Quotient.mk ℓ).trans cy.symm)) ∧
      R b *ᵥ D.cuspVec γ R cy = sqVec (D.v t a) := by
  subst hx
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  obtain ⟨b, hb, hconj⟩ := exists_conj_of_track (Path.Homotopic.Quotient.mk ℓ)
    (Path.Homotopic.Quotient.mk q) (Path.Homotopic.Quotient.mk η) hcomm cy (T.chartClass γ t 1 p)
  refine ⟨b, hconj, ?_⟩
  have h1 := D.cuspVec_trans_mk γ hA hloc cy η hη
  rw [← hb, D.cuspVec_trans_left γ hA] at h1
  rw [← h1, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  have h2 := D.apply_chartLabel_mulVec_cuspVec γ hA (T.chartClass γ t 1 p) p rfl hp
  rwa [T.chartLabel_chartClass γ t 1 p, map_one, one_mulVec] at h2

omit hA hloc in
/-- **A vector fixed by a loop with a single fixed line is a multiple of the vector of the
class.** -/
theorem exists_eq_smul_cuspVec {y : M} (cy : Path.Homotopic.Quotient x₀ y) {t : T.Tet} {a : Fin 4}
    {g g' b : FundamentalGroup M x₀} (hconj : g' * b = b * g)
    (hb : R b *ᵥ D.cuspVec γ R cy = sqVec (D.v t a))
    (hfix : ∀ P, R g' *ᵥ P = P → ∃ s : ℂ, P = s • sqVec (D.v t a)) {P : Fin 3 → ℂ}
    (hP : R g *ᵥ P = P) : ∃ s : ℂ, P = s • D.cuspVec γ R cy := by
  obtain ⟨s, hs⟩ := hfix (R b *ᵥ P)
    (by rw [mulVec_mulVec, ← map_mul, hconj, map_mul, ← mulVec_mulVec, hP])
  refine ⟨s, ?_⟩
  rw [← hb, ← mulVec_smul] at hs
  have h := congrArg (fun X => R b⁻¹ *ᵥ X) hs
  simpa [mulVec_mulVec, ← map_mul] using h

end Decoration

end TuraevViro.GluedTetrahedra

end
