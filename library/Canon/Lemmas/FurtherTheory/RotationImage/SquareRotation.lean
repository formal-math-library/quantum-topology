/-
The rotations of the square with its four corners.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.FurtherTheory.RotationImage.Square

/-!
# Rotations of the square with four special points

On the square with trivial transport the rotation shifts the four flags by one, whichever diagonal
is drawn; the rotation at the boundary circle is the same, and that at a point inside moves no
flag.

## Main statements

* `FurtherTheory.Square.isRotationImage_iff`,
  `FurtherTheory.Square.isRotationImage_otherDiagonal_iff`.
* `FurtherTheory.Square.isComponentRotationImage_iff`,
  `FurtherTheory.Square.isComponentRotationImage_interior_iff`.
-/

open Filter Topology Set Surface FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Square

universe v

variable {K : Type v} [Field K] {m : ℕ}

/-- The rotation on the square. -/
theorem isRotationImage_iff {Φ Ψ : Fin 4 → Flag K m} :
    IsRotationImage triangulation (system Φ) (system Ψ) ↔ ∀ j, Ψ j = Φ (j + 1) := by
  have hk : ∀ j : Fin 4, ∃ f k, k ≠ 2 ∧ vertex f k = j ∧ vertex f (k + 1) = j + 1 := by decide
  refine ⟨fun h j => ?_, fun h => ⟨rfl, fun p hp => absurd (corner_mem_boundary p) hp,
    fun f k hb => ?_⟩⟩
  · obtain ⟨f, k, hk2, rfl, hj⟩ := hk j
    obtain ⟨G, hG, hG'⟩ := h.2.2 f k ((isBoundaryEdge_iff f k).2 hk2)
    rw [← hj, ← (isCornerFlag_iff _ _ _ _ _).1 hG, (isCornerFlag_iff _ _ _ _ _).1 hG']
  · refine ⟨Φ (vertex f (k + 1)), (isCornerFlag_iff _ _ _ _ _).2 rfl,
      (isCornerFlag_iff _ _ _ _ _).2 ?_⟩
    rw [h]
    congr 1
    have hne := (isBoundaryEdge_iff f k).1 hb
    revert hne
    fin_cases f <;> fin_cases k <;> simp +decide

/-- The rotation on the square, cut along the other diagonal. -/
theorem isRotationImage_otherDiagonal_iff {Φ Ψ : Fin 4 → Flag K m} :
    IsRotationImage otherDiagonal (system Φ) (system Ψ) ↔ ∀ j, Ψ j = Φ (j + 1) := by
  have hk : ∀ j : Fin 4, ∃ f k, k ≠ 2 ∧ vertex f k + 1 = j ∧ vertex f (k + 1) + 1 = j + 1 := by
    decide
  refine ⟨fun h j => ?_, fun h => ⟨rfl, fun p hp => absurd (corner_mem_boundary p) hp,
    fun f k hb => ?_⟩⟩
  · obtain ⟨f, k, hk2, rfl, hj⟩ := hk j
    obtain ⟨G, hG, hG'⟩ := h.2.2 f k ((isBoundaryEdge_iff f k).2 hk2)
    rw [← hj, ← (isCornerFlag_otherDiagonal_iff _ _ _ _ _).1 hG,
      (isCornerFlag_otherDiagonal_iff _ _ _ _ _).1 hG']
  · refine ⟨Φ (vertex f (k + 1) + 1), (isCornerFlag_otherDiagonal_iff _ _ _ _ _).2 rfl,
      (isCornerFlag_otherDiagonal_iff _ _ _ _ _).2 ?_⟩
    rw [h]
    congr 1
    have hne : k ≠ 2 := (isBoundaryEdge_iff f k).1 hb
    revert hne
    fin_cases f <;> fin_cases k <;> simp +decide

/-- The rotation at the only boundary component is the rotation. -/
theorem isComponentRotationImage_iff {x : Space} (hx : x ∈ TopManifold.boundary 2 Space)
    {Φ Ψ : Fin 4 → Flag K m} :
    IsComponentRotationImage triangulation x (system Φ) (system Ψ) ↔
      ∀ j, Ψ j = Φ (j + 1) := by
  rw [← isRotationImage_iff]
  unfold IsComponentRotationImage IsRotationImage
  rw [connectedComponentIn_boundary hx]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun f k => forall_congr' fun hb => imp_iff_right (mid_mem_boundary hb)

/-- At a point inside the square nothing is rotated. -/
theorem isComponentRotationImage_interior_iff {x : Space}
    (hx : x ∉ TopManifold.boundary 2 Space) {Φ Ψ : Fin 4 → Flag K m} :
    IsComponentRotationImage triangulation x (system Φ) (system Ψ) ↔ Ψ = Φ := by
  unfold IsComponentRotationImage
  rw [connectedComponentIn_eq_empty hx]
  refine ⟨fun h => funext fun j => ?_, fun h => h ▸
    ⟨rfl, fun _ _ => Eventually.of_forall fun _ => rfl, fun _ _ _ he => he.elim⟩⟩
  have hv : ∀ c : Fin 4, ∃ f i, vertex f i = c := by decide
  obtain ⟨f, i, rfl⟩ := hv j
  have := neBot_corner i
  obtain ⟨z, hz⟩ := ((tendsto_comap_iff.2 (tendsto_corner f i) : Tendsto
    (fun z => triangulation.faceMap f z) _ (comap Subtype.val _)).eventually
      (h.2.1 ⟨corner (vertex f i), corner_mem _⟩ id)).exists
  simpa [system, constantSystem, cornerIndex_corner] using hz

end FurtherTheory.Square
