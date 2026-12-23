/-
The data of an adjoint torsion on the cusped triangulation of a decorated ideal gluing.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedData
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedTriangulation.Boundary
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedTriangulation.Loops
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusSections
import Canon.Lemmas.Triangulation.UniversalChains.EdgePaths

/-!
# Sections and cycles on the cusped triangulation

The cusped triangulation has the tori as subcomplexes.  With the vectors of chosen classes at its
vertices as section, edge loops along given curves and the signed triangles of the tori give
twisted cycles in degrees one and two.

* `TuraevViro.GluedTetrahedra.Decoration.exists_adjointData`: the data.
-/

noncomputable section

open Set Matrix Torsion TriangulationB
open scoped unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- Parallel closed edge paths give twisted cycles. -/
theorem twistedBoundary_mulVec_edgeLoopChain (K : TriangulationB M)
    (γK : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ρ : FundamentalGroup M x₀ →* Matrix.GeneralLinearGroup (Fin 3) ℂ) {m : ℕ}
    (v : Fin (m + 1) → Fin K.numVertices) (hv : ∀ j, {v j, v (j + 1)} ∈ K.faces)
    (u : Fin K.numVertices → Fin 3 → ℂ)
    (hu : ∀ j, coeffHom ρ (K.edgeLoop γK (v j) (v (j + 1))) *ᵥ u (v j) = u (v (j + 1))) :
    K.twistedBoundary ρ γK 0 *ᵥ K.edgeLoopChain v u = 0 := by
  classical
  rw [K.edgeLoopChain_eq_blockVec γK v (coeffHom ρ) u hu, K.twistedBoundary_eq_comp,
    comp_map_mulVec_blockVec, K.universalBoundary_mulVec_edgeWalkChain γK v hv]
  funext q
  rw [blockVec]
  by_cases hq : q.1.vertex 0 = v 0
  · rw [if_pos hq, map_sub, map_one, representationBlocks_single, one_smul, sub_mulVec,
      one_mulVec, K.mulVec_edgeWalk_closed γK v (coeffHom ρ) u hu, sub_self]
    rfl
  · rw [if_neg hq, map_zero, zero_mulVec]
    rfl

/-- Signs are supported in their subcomplex. -/
theorem IsTriangleSigning.carrier_subset {K : TriangulationB M} {A : Set M} {ε : K.Simplex 2 → ℤ}
    (h : K.IsTriangleSigning A ε) (s : K.Simplex 2) (hs : ε s ≠ 0) : K.carrier s.1 ⊆ A :=
  by_contra fun hsub => hs ((h s).2 hsub)

end TriangulationB

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}

/-- A curve represented by a loop is freely homotopic to an edge loop of the cusped triangulation
in its torus. -/
theorem exists_edgeLoop_of_represents (hI : ∀ t a, T.ideal t a) (L : T.CuspLoop) {μ : C(Circle, M)}
    {h : T.Cusp} (hμT : ∀ θ, μ θ ∈ T.cuspTorus h) (hrep : L.Represents μ) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Fin (T.cuspedTriangulation hI).numVertices) (c : C(Circle, M)),
      (T.cuspedTriangulation hI).IsEdgeLoop (T.cuspTorus h) v c ∧
        c.HomotopicWith μ fun l => ∀ θ, l θ ∈ T.cuspTorus h := by
  have hh := cuspAt_eq_of_represents hI L hμT hrep
  obtain ⟨x, q, c', hq, hc', ⟨F⟩⟩ := SpineCalculus.exists_realization_of_represents hrep
  obtain ⟨m, v, c, hv, hc⟩ := CuspedTriangulation.exists_edgeLoop T hI L hq
  rw [hh] at hv hc
  have e : c' = q.circleMap := ContinuousMap.ext fun θ => by
    obtain ⟨s, rfl⟩ := Path.exists_exp_eq θ
    rw [hc', q.circleMap_exp]
  subst e
  refine ⟨m, v, c, hv, hc.trans ⟨⟨F.toHomotopy, fun t θ => ?_⟩⟩⟩
  refine IdealDeveloping.forall_mem_cuspTorus hI F.toHomotopy.toContinuousMap
    (fun p => F.prop' p.1 p.2) (x₀ := ((1 : I), (1 : Circle))) ?_ (t, θ)
  rw [show F.toHomotopy.toContinuousMap (1, 1) = μ 1 from F.apply_one 1]
  exact hμT 1

namespace Decoration

variable (D : T.Decoration) (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  (hA : ∀ t b, D.adTrans t b =
    coeffHom (Hyperbolic.adjointPSL.comp ρ) (T.sideLoop γ t b))
  (hloc : T.HasLocalCharts γ)
include hA hloc

open Classical in
/-- **The data of an adjoint torsion** on the cusped triangulation: a subcomplex, a parallel
section, edge loops and signs for every cusp, with twisted cycles. -/
theorem exists_adjointData (hT : T.IsOrientedIdeal) {n : ℕ} (c : Fin n → T.Cusp)
    (μ : Fin n → C(Circle, M)) (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (c i)) (L : Fin n → T.CuspLoop)
    (hL : ∀ i, (L i).Represents (μ i)) :
    ∃ (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x),
      let u : Fin n → Fin K.numVertices → Fin 3 → ℂ := fun _ x =>
        D.cuspVec γ (coeffHom (Hyperbolic.adjointPSL.comp ρ)) (γK (K.vertex x))
      ∃ (m : Fin n → ℕ) (v : ∀ i, Fin (m i + 1) → Fin K.numVertices)
        (cK : Fin n → C(Circle, M)) (ε : Fin n → K.Simplex 2 → ℤ),
        (∀ i, ∀ x ∈ T.cuspTorus (c i),
          ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus (c i) ∧ x ∈ K.carrier s) ∧
        (∀ i x, K.vertex x ∈ T.cuspTorus (c i) → u i x ≠ 0) ∧
        (∀ i x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ T.cuspTorus (c i) →
          ((Hyperbolic.adjointPSL (ρ (K.edgeLoop γK x y)) : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u i x =
            u i y) ∧
        (∀ i, K.IsEdgeLoop (T.cuspTorus (c i)) (v i) (cK i) ∧
          (cK i).HomotopicWith (μ i) (fun l => ∀ θ, l θ ∈ T.cuspTorus (c i)) ∧
          K.IsTriangleSigning (T.cuspTorus (c i)) (ε i)) ∧
        ∀ i, K.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γK 0 *ᵥ
            K.edgeLoopChain (v i) (u i) = 0 ∧
          K.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γK 1 *ᵥ
            (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) = 0 := by
  set R := coeffHom (Hyperbolic.adjointPSL.comp ρ)
  set K := T.cuspedTriangulation hT.1
  choose m v cK hv hc using fun i => exists_edgeLoop_of_represents hT.1 (L i) (hμ i) (hL i)
  let γK : ∀ x, Path.Homotopic.Quotient x₀ x := fun x =>
    let h := T.exists_tetMap x
    (T.chartClass γ h.choose 1 h.choose_spec.choose).cast rfl h.choose_spec.choose_spec.symm
  have hpar : ∀ i x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ T.cuspTorus (c i) →
      R (K.edgeLoop γK x y) *ᵥ D.cuspVec γ R (γK (K.vertex x)) =
        D.cuspVec γ R (γK (K.vertex y)) := fun i x y hxy hsub =>
    D.apply_edgeLoop_mulVec_cuspVec γ hA hloc K γK hxy
      (hsub.trans (subset_iUnion T.cuspTorus (c i)))
  refine ⟨K, γK, m, v, cK, fun i => CuspedTriangulation.cuspSigning T hT.1 (c i),
    fun i x hx => CuspedTriangulation.exists_face_of_mem_cuspTorus T hT.1 (c i) hx,
    fun i x hx => D.cuspVec_ne_zero γ hA _ hx, fun i x y h h' => hpar i x y h h',
    fun i => ⟨hv i, hc i, CuspedTriangulation.isTriangleSigning_cuspSigning T hT.1 (c i)⟩,
    fun i => ?_⟩
  have hu : ∀ j, R (K.edgeLoop γK (v i j) (v i (j + 1))) *ᵥ
      D.cuspVec γ R (γK (K.vertex (v i j))) = D.cuspVec γ R (γK (K.vertex (v i (j + 1)))) :=
    fun j => hpar i _ _ (hv i j).1 (hv i j).2.1
  refine ⟨twistedBoundary_mulVec_edgeLoopChain K γK (Hyperbolic.adjointPSL.comp ρ) (v i)
      (fun j => (hv i j).1) (fun x => D.cuspVec γ R (γK (K.vertex x))) hu, ?_⟩
  exact twistedBoundary_mulVec_signing K γK (Hyperbolic.adjointPSL.comp ρ)
    (CuspedTriangulation.cuspSigning T hT.1 (c i))
    (IsTriangleSigning.carrier_subset
        (CuspedTriangulation.isTriangleSigning_cuspSigning T hT.1 (c i)))
    (CuspedTriangulation.sum_cuspSigning_incidence_eq_zero T hT.1 hT (c i))
    (fun x => D.cuspVec γ R (γK (K.vertex x))) (hpar i)

end Decoration

end TuraevViro.GluedTetrahedra

end
