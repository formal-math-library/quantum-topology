import Canon.Lemmas.DefectTQFT.Examples.Plane.Sphere
import Canon.Lemmas.FurtherTheory.DualStrata.Flags

/-!
# The dual of the boundary of a tetrahedron

The 2-sphere is triangulated by the boundary of a tetrahedron, the face opposite the vertex `a`
with the sign `(-1) ^ a`.  The strata of its dual are oriented along a positive face, and the
middles of the faces get the labels of their signs.

## Main results

* `FurtherTheory.SurfaceDual.orient_tetrahedron`: the orientations.
* `FurtherTheory.SurfaceDual.label_tetrahedron`: the labels.
-/

open DefectTQFT Finset TriangulationB.simplexBoundaryB

noncomputable section

namespace FurtherTheory.SurfaceDual

open FurtherTheory.DualStrata PlaneModel

universe u

theorem extendSign_sphere (a : Fin 4) :
    extendSign PlaneModel.sphereBordism.sign (univ.erase a) = (-1) ^ (a : ℕ) :=
  (dif_pos (facet (n := 2) a).2).trans (orientation_sign_facet (n := 2) a)

variable {D : DefectData.{u} 2} (A : OrbifoldLabels D)

/-- The dual of the boundary of a tetrahedron on its positive face. -/
theorem orient_tetrahedron {K : PreAbstractSimplicialComplex (Fin 4)} {σ : Finset (Fin 4) → ℤˣ}
    (hK : univ.erase 0 ∈ K.faces) (hσ : σ (univ.erase 0) = 1) :
    (A.dualComplex 0 K σ).orient {14} = 1 ∧ (A.dualComplex 0 K σ).orient {6, 14} = -1 ∧
      (A.dualComplex 0 K σ).orient {2, 6, 14} = 1 := by
  have h : ∀ j : Fin 3, (A.dualComplex 0 K σ).orient (flag Fin.succ j) =
      (-1) ^ ((j : ℕ) * (2 - j)) := fun j => by
    have hu : univ.image (Fin.succ : Fin 3 → Fin 4) = univ.erase 0 := by decide
    refine (orient_flag (g := Fin.succ) (k := 3) (Fin.succ_injective 3) A (hu ▸ hK) rfl j
      ((Fin.strictMono_succ).strictMonoOn _)).trans ?_
    rw [hu, hσ, zero_mul, pow_zero, one_mul, one_mul, inversions_eq_zero (List.pairwise_ofFn.2
      fun i j hij => (Fin.strictMono_succ hij).le), pow_zero, mul_one]
  exact ⟨(h 2).trans (by decide), (h 1).trans (by decide), (h 0).trans (by decide)⟩

/-- The labels of the middles of the faces of a tetrahedron, by their signs. -/
theorem label_tetrahedron {K : PreAbstractSimplicialComplex (Fin 4)} {σ : Finset (Fin 4) → ℤˣ}
    {a : Fin 4} (hK : univ.erase a ∈ K.faces) {ε : ℤˣ} (hσ : σ (univ.erase a) = ε) :
    (A.dualComplex 0 K σ).label {barycentreNumber ((univ : Finset (Fin 4)).erase a)} =
      some ⟨0, if ε = 1 then A.pos else A.neg⟩ := by
  have hc : ((univ : Finset (Fin 4)).erase a).card = 3 := card_erase_of_mem (mem_univ a)
  rw [label_singleton A hK hc.le, hc, hσ]
  rfl

end FurtherTheory.SurfaceDual

end
