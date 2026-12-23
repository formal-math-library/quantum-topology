/-
Trivial local systems on the disc with three special points and on the tetrahedral sphere.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.TetrahedralSystem
import Canon.Lemmas.FockGoncharov.TriangleDiscSystem

/-!
# Flags at the marked points of two triangulated surfaces

## Main definitions and statements

* `FockGoncharov.discSystem Φ`, `FockGoncharov.sphereSystem Φ`: trivial transport with the flags
  `Φ i` at the marked points.
* `FockGoncharov.eq_of_isCornerFlag_disc`, `FockGoncharov.eq_of_isCornerFlag_sphere`.
* `FockGoncharov.sphereFlags`: four integral flags of `ℚ³` for the corners of the tetrahedron.
-/

open Filter Topology Matrix Surface
open scoped MatrixGroups

namespace FockGoncharov

universe v

variable {K : Type v} [Field K] {m : ℕ}

/-- The flags `Φ` at the three special points of the disc, with trivial transport. -/
noncomputable def discSystem (Φ : Fin 3 → Flag K m) :
    FramedLocalSystem K m TriangleDisc.marks :=
  constantSystem fun p => Φ (TriangleDisc.markIndex p)

/-- The flags `Φ` at the four punctures of the tetrahedral sphere, with trivial transport. -/
noncomputable def sphereSystem (Φ : Fin 4 → Flag K m) :
    FramedLocalSystem K m TetrahedralSphere.corners :=
  constantSystem fun p => Φ (TetrahedralSystem.cornerIndex p)

theorem eq_of_isCornerFlag_disc {Φ : Fin 3 → Flag K m} {i : Fin 3} {y : idealTriangle}
    {G : Flag K m} (h : IsCornerFlag TriangleDisc.triangulation (discSystem Φ) () i y G) :
    G = Φ i := by
  have := neBot_corner i
  obtain ⟨p, hp, hG⟩ := h
  obtain rfl : p = ⟨TriangleDisc.mark i, TriangleDisc.mark_mem i⟩ :=
    Subtype.ext (tendsto_nhds_unique hp (TriangleDisc.tendsto_corner i))
  obtain ⟨z, hz⟩ := hG.exists
  rw [hz]
  simp [discSystem, constantSystem, TriangleDisc.markIndex_mark, transport]
  exact one_smul _ _

theorem eq_of_isCornerFlag_sphere {Φ : Fin 4 → Flag K m} {f : Fin 4} {i : Fin 3}
    {y : idealTriangle} {G : Flag K m}
    (h : IsCornerFlag TetrahedralSphere.triangulation (sphereSystem Φ) f i y G) :
    G = Φ (TetrahedralSphere.vertex f i) := by
  have := neBot_corner i
  obtain ⟨p, hp, hG⟩ := h
  have hm : TetrahedralSphere.corner (TetrahedralSphere.vertex f i) ∈ TetrahedralSphere.corners :=
    Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩
  obtain rfl : p = ⟨_, hm⟩ :=
    Subtype.ext (tendsto_nhds_unique hp (TetrahedralSystem.tendsto_corner f i))
  obtain ⟨z, hz⟩ := hG.exists
  rw [hz]
  exact (one_smul _ _).trans (congrArg Φ (TetrahedralSystem.cornerIndex_corner _ hm))

/-- Four flags of `ℚ³`. -/
noncomputable def sphereFlags : Fin 4 → GL (Fin 3) ℚ :=
  ![GeneralLinearGroup.mkOfDetNeZero !![2, -2, 3; 3, -1, 3; 2, 0, 0]ᵀ (by decide +kernel),
    GeneralLinearGroup.mkOfDetNeZero !![-2, -2, 1; 3, 1, -2; 0, -2, 1]ᵀ (by decide +kernel),
    GeneralLinearGroup.mkOfDetNeZero !![-1, -2, 0; 1, 1, -2; -2, 2, 2]ᵀ (by decide +kernel),
    GeneralLinearGroup.mkOfDetNeZero !![-2, 1, 3; 2, 0, 2; 0, 2, -1]ᵀ (by decide +kernel)]

end FockGoncharov
