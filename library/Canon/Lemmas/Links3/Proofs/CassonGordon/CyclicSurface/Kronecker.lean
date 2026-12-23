/-
The integral over the Fermat surface as the Kronecker pairing with its fundamental class.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.FundamentalClass
import Canon.Lemmas.Links3.Proofs.CassonGordon.CyclicSurface.CycleValue
import Canon.Lemmas.Links3.Proofs.CassonGordon.CyclicSurface.Triangulation
import Canon.Lemmas.Manifold.UnitCap
import Canon.Lemmas.SingularHomology.RationalRank
import Canon.Lemmas.Triangulation.LocalClass

/-!
# The integral over the Fermat surface and the fundamental class

The rational fundamental class of the Fermat surface is that of its oriented triangulation
(`TriangulationB.fundamentalClass`), with rational coefficients.

## Main results

* `Published3.Links.CyclicSurface.totalDegree_eq_kronecker`: the integral of a class of degree two
  (`Knot.CassonGordon.CyclicSurface.totalDegree`) is its value at the fundamental class, by the
  Kronecker pairing (`AlgebraicTopology.singularCohomologyB.kronecker`).
* `Published3.Links.CyclicSurface.eq_topClass_iff`: the class of integral one
  (`Knot.CassonGordon.CyclicSurface.topClass`) is the only one whose value at the fundamental class
  is one.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open Knot.CassonGordon Knot.CassonGordon.CyclicSurface

noncomputable section

namespace Published3.Links.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- A triangle of the triangulation is the affine singular simplex of the triangle. -/
theorem ofMap_toSingular_triangleFace (t : Triangle N) :
    SingularSimplex.ofMap (triangleFace t).toSingular = triangleSimplex t := by
  refine SingularSimplex.ext_toMap fun l => ?_
  rw [SingularSimplex.toMap_ofMap, toMap_affineIn]
  refine Subtype.ext (funext fun k => funext fun a => ?_)
  rw [point_apply]
  have hm : ((triangleFace t).toSingular l).1 k a =
      (stdSimplex.map (fun j : Fin 3 => vertexIndex (j, t.vertex j)) l).1 (vertexIndex (k, a)) := by
    rw [← funext (vertex_triangleFace t)]
    rfl
  have hs : (stdSimplex.map (fun j : Fin 3 => vertexIndex (j, t.vertex j)) l).1
      (vertexIndex (k, a)) = ∑ j with vertexIndex (j, t.vertex j) = vertexIndex (k, a), l j := by
    change (stdSimplex.map _ l : Fin (3 * N) → ℝ) _ = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [hm, hs, affineSimplex_apply_coe, Finset.sum_filter]
  simp only [vertexIndex.injective.eq_iff, Prod.mk.injEq]
  by_cases h : a = t.vertex k
  · subst h
    rw [if_pos rfl, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> simp [centre]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro ⟨rfl, rfl⟩
    exact h rfl

variable [Fact (1 < N)]

/-- **The rational fundamental class of the Fermat surface.** -/
def fundamentalClassRat (N : ℕ) [NeZero N] [Fact (1 < N)] :
    (singularChainComplexB ℚ (CyclicSurface N)).homology 2 :=
  homologyIntToRat (CyclicSurface N) 2 ((triangulation N).fundamentalClass (orientation N))

/-- The value of a cocycle at the fundamental class is the signed sum of its values at the
triangles. -/
theorem kronecker_mk_fundamentalClassRat (φ : singularCocyclesB ℚ (CyclicSurface N) ℚ 2) :
    singularCohomologyB.kronecker ℚ (CyclicSurface N) ℚ 2 (Submodule.Quotient.mk φ)
      (fundamentalClassRat N) = ∑ t, triangleSign t * φ.1 (triangleSimplex t) := by
  have hc := (orientation N).isCycle_chain
  have h1 : fundamentalClassRat N = cycleClass ℚ (singularChainComplexB ℚ (CyclicSurface N)) 2
      (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) (CyclicSurface N) 2
        (∑ᶠ s : (triangulation N).Simplex 2, (((orientation N).sign s : ℤˣ) : ℤ) •
          singularChainComplexB.ofSimplex ℤ 2 s.toSingular)) :=
    (congrArg (homologyIntToRat (CyclicSurface N) 2)
      (TriangulationB.fundamentalClass_eq_cycleClass (orientation N))).trans
        (homologyIntToRat_cycleClass _ hc)
  rw [h1]
  refine (singularCohomologyB.kronecker_mk_cycleClass ℚ φ _ ?_).trans ?_
  · exact hc.map_addMonoidHom _ fun _ x => singularChainComplexB.changeCoeff_d (Int.castRingHom ℚ) x
  · rw [finsum_eq_sum_of_fintype, map_sum, map_sum, ← Equiv.sum_comp triangleEquiv]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, map_zsmul, singularChainComplexB.changeCoeff_ofSimplex,
      singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainEval_singularSimplexChain]
    have hφ : φ.1 ((TopCat.toSSetObjEquiv (TopCat.of (CyclicSurface N)) (op ⦋2⦌)).symm
        (triangleEquiv t).toSingular) = φ.1 (triangleSimplex t) :=
      congrArg φ.1 (ofMap_toSingular_triangleFace t)
    have hs : (orientation N).sign (triangleEquiv t) = bif t.2 then -1 else 1 :=
      congrArg (fun s : Triangle N => (bif s.2 then -1 else 1 : ℤˣ))
        (triangleEquiv.symm_apply_apply t)
    rw [hφ, hs, triangleSign]
    cases t.2 <;> simp

/-- **The integral over the Fermat surface is the value at its fundamental class**, by the Kronecker
pairing. -/
theorem totalDegree_eq_kronecker (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) :
    totalDegree x =
      singularCohomologyB.kronecker ℚ (CyclicSurface N) ℚ 2 x (fundamentalClassRat N) := by
  obtain ⟨τ, hτ⟩ := exists_triangleData x
  obtain ⟨φ, rfl, hφ⟩ := exists_sum_eq_signedSum hτ
  rw [totalDegree_eq hτ, kronecker_mk_fundamentalClassRat, hφ]

/-- **The class of integral one is the class whose value at the fundamental class is one**, by the
Kronecker pairing. -/
theorem eq_topClass_iff (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) :
    x = topClass ↔
      singularCohomologyB.kronecker ℚ (CyclicSurface N) ℚ 2 x (fundamentalClassRat N) = 1 := by
  rw [← totalDegree_eq_kronecker]
  refine ⟨fun h => h ▸ totalDegree_topClass, fun h => ?_⟩
  rw [eq_totalDegree_smul_topClass x, h, one_smul]

end Published3.Links.CyclicSurface
