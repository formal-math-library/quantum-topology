/-
The framed local system of four lines on the sphere with four punctures.
-/
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.Surface.TetrahedralSphere
import Mathlib.Tactic.NormNum

/-!
# Four lines on the sphere with four punctures

The faces of a tetrahedron triangulate the sphere with four punctures.  Trivial transport and the
lines `∞, -1, 0, x` at the four corners make a framed local system for `PGL₂`.

## Main definitions

* `FockGoncharov.TetrahedralSystem.fourLineSystem x`: the framed local system.
* `FockGoncharov.TetrahedralSystem.edgeOrientation`, `otherSide`: an orientation of the six edges,
  and the other side of each.
-/

open Surface TetrahedralSphere Filter Topology Matrix
open scoped MatrixGroups

namespace FockGoncharov.TetrahedralSystem

/-- An invertible `2 × 2` matrix with first column `(p, q)`. -/
noncomputable def lineMatrix (p q r s : ℚ) (h : p * s - r * q ≠ 0) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![p, r; q, s] (by rwa [det_fin_two_of])

/-- The lines `∞, -1, 0, x`. -/
noncomputable def fourLines (x : ℚ) : Fin 4 → GL (Fin 2) ℚ :=
  ![lineMatrix 1 0 0 1 (by norm_num), lineMatrix (-1) 1 0 1 (by norm_num),
    lineMatrix 0 1 1 0 (by norm_num), lineMatrix x 1 1 0 (by norm_num)]

/-- The index of a corner. -/
noncomputable def cornerIndex (p : corners) : Fin 4 :=
  (Finset.mem_map.1 p.2).choose

theorem cornerIndex_corner (i : Fin 4) (h : corner i ∈ corners) :
    cornerIndex ⟨corner i, h⟩ = i :=
  corner_injective (Finset.mem_map.1 h).choose_spec.2

/-- The corners of the faces go to the corners of the tetrahedron. -/
theorem tendsto_corner (f : Fin 4) (i : Fin 3) :
    Tendsto (fun z => (triangulation.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (corner (vertex f i))) := by
  have ht : Tendsto (fun z : idealTriangle => toSimplex z)
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (𝓝 ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, tendsto_comap_iff]
    exact tendsto_comap
  rw [← map_single f i]
  exact ((continuous_map f).tendsto _).comp ht

/-- The framed local system with trivial transport and the four lines. -/
noncomputable def fourLineSystem (x : ℚ) : FramedLocalSystem ℚ 2 corners :=
  constantSystem fun p => (fourLines x (cornerIndex p) : Flag ℚ 2)

/-- A flag carried by trivial transport from near the corner `i` of the face `f` is the line at
that corner. -/
theorem eq_fourLines {x : ℚ} {f : Fin 4} {i : Fin 3} {p : corners} {G : Flag ℚ 2}
    {γ : idealTriangle → PGL(2, ℚ)} (hγ : ∀ z, γ z = 1)
    (hp : Tendsto (fun z => (triangulation.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : Space)))
    (hG : ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
      G = γ z • (fourLineSystem x).flag p (triangulation.faceMap f z)) :
    G = (fourLines x (vertex f i) : Flag ℚ 2) := by
  have := neBot_corner i
  obtain rfl : p = ⟨corner (vertex f i), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩ :=
    Subtype.ext (tendsto_nhds_unique hp (tendsto_corner f i))
  obtain ⟨z, hz⟩ := hG.exists
  rw [hz, hγ, one_smul]
  exact congrArg (fun k => (fourLines x k : Flag ℚ 2)) (cornerIndex_corner _ _)

/-- An orientation of the six edges. -/
def edgeOrientation : Fin 6 → Fin 4 × Fin 3 :=
  ![(0, 0), (2, 0), (1, 0), (0, 1), (1, 1), (2, 1)]

/-- The other side of each edge. -/
def otherSide : Fin 6 → Fin 4 × Fin 3 :=
  ![(1, 2), (0, 2), (2, 2), (3, 2), (3, 0), (3, 1)]

end FockGoncharov.TetrahedralSystem
