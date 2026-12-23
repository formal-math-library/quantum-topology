/-
A framed local system of complete flags in a three-dimensional space on the sphere with four
punctures.
-/
import Canon.Lemmas.FockGoncharov.TetrahedralSystem
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.Algebra.Field.ZMod

/-!
# Four flags of a three-dimensional space on the sphere with four punctures

Over the field with seven elements, trivial transport and four flags in general position at the
corners of a tetrahedron make a framed local system for `PGL₃`.  The triple ratio of one face is
`4` and the two functions of one edge are `2` and `3`, so none of them is a symmetric value.

## Main definitions

* `FockGoncharov.TetrahedralSystemThree.fourFlags`: frames of the four flags.
* `FockGoncharov.TetrahedralSystemThree.fourFlagSystem`: the framed local system.
-/

open Surface TetrahedralSphere FockGoncharov.TetrahedralSystem Filter Topology Matrix HigherTeichmuller
open scoped MatrixGroups

namespace FockGoncharov.TetrahedralSystemThree

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- An invertible matrix with the given columns. -/
def frameOf (u v w : Fin 3 → ZMod 7) (h : (Matrix.of ![u, v, w])ᵀ.det ≠ 0) :
    GL (Fin 3) (ZMod 7) :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![u, v, w])ᵀ h

/-- The frames of the four flags. -/
def fourFlags : Fin 4 → GL (Fin 3) (ZMod 7) :=
  ![frameOf ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] (by decide),
    frameOf ![0, 0, 1] ![0, 1, 0] ![1, 0, 0] (by decide),
    frameOf ![2, 2, 4] ![0, 4, 0] ![0, 0, 4] (by decide),
    frameOf ![1, 3, 1] ![2, 1, 0] ![3, 0, 0] (by decide)]

/-- The framed local system with trivial transport and the four flags. -/
noncomputable def fourFlagSystem : FramedLocalSystem (ZMod 7) 3 corners :=
  constantSystem fun p => (fourFlags (cornerIndex p) : Flag (ZMod 7) 3)

/-- The flag of the corner `i` of the face `f`, carried to any point, is the flag at that
corner. -/
theorem eq_fourFlags {f : Fin 4} {i : Fin 3} {p : corners} {G : Flag (ZMod 7) 3}
    {γ : idealTriangle → PGL(3, ZMod 7)} (hγ : ∀ z, γ z = 1)
    (hp : Tendsto (fun z => (triangulation.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : Space)))
    (hG : ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
      G = γ z • fourFlagSystem.flag p (triangulation.faceMap f z)) :
    G = (fourFlags (vertex f i) : Flag (ZMod 7) 3) := by
  have := neBot_corner i
  obtain rfl : p = ⟨corner (vertex f i), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩ :=
    Subtype.ext (tendsto_nhds_unique hp (tendsto_corner f i))
  obtain ⟨z, hz⟩ := hG.exists
  rw [hz, hγ, one_smul]
  exact congrArg (fun k => (fourFlags k : Flag (ZMod 7) 3)) (cornerIndex_corner _ _)

/-- The triples of exponents with sum three, tested one by one. -/
theorem forall_sum_eq_three {p : (Fin 3 → ℕ) → Prop}
    (h : ∀ a : Fin 3 → Fin 4, (a 0 : ℕ) + a 1 + a 2 = 3 → p fun i => a i) (a : Fin 3 → ℕ)
    (ha : ∑ i, a i = 3) : p a := by
  have hle : ∀ i, a i < 4 := fun i =>
    Nat.lt_succ_of_le ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
      (Finset.mem_univ i)).trans ha.le)
  exact h (fun i => ⟨a i, hle i⟩) (by simpa [Fin.sum_univ_three] using ha)

/-- The flags at the corners of each face are in general position. -/
theorem wedgeMinor_ne_zero (f : Fin 4) (a : Fin 3 → ℕ) (ha : ∑ i, a i = 3) :
    wedgeMinor (colFrames fun i => fourFlags (vertex f i)) a ≠ 0 := by
  revert a
  refine forall_sum_eq_three ?_
  revert f
  decide +kernel

/-- The triple ratio of the face with corners `0, 2, 3` is `4`. -/
theorem vertexCoordinate_face :
    vertexCoordinate (fun i => (fourFlags (vertex 2 i) : Flag (ZMod 7) 3)) ![1, 1, 1] = 4 := by
  rw [vertexCoordinate_mk]
  decide +kernel

/-- The flags met along the edge from `0` to `2`, read as `X, Y, Z, T`. -/
def edgeFrames : Fin 4 → GL (Fin 3) (ZMod 7) :=
  ![fourFlags 0, fourFlags 1, fourFlags 2, fourFlags 3]

/-- The two functions of that edge are `2` at its tail side and `3` at its head side. -/
theorem edgeCoordinate_edge :
    edgeCoordinate (fun i => (edgeFrames i : Flag (ZMod 7) 3)) 1 = 2 ∧
      edgeCoordinate (fun i => (edgeFrames i : Flag (ZMod 7) 3)) 2 = 3 := by
  rw [edgeCoordinate_mk, edgeCoordinate_mk]
  decide +kernel

end FockGoncharov.TetrahedralSystemThree
