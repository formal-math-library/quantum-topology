/-
Two flips inside a pentagon, as a layering.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.PentagonLayering

/-!
# A layering of a pentagon by two tetrahedra

In the ball of five tetrahedra, with the corners of the pentagon `-1, 0, 1, 2, ∞` by the names of
the vertices, the tetrahedron `0` exchanges the diagonal `0, 2` for `1, ∞`, and then the tetrahedron
`3` exchanges `0, ∞` for `-1, 1`.  The sides of the first face belong to the tetrahedra `2` and `4`,
those of the last to `1` and `4`, so both tetrahedra laid are new.

## Main results

* `FurtherTheory.PillowBall.exists_isLayered_pentagon_two`: the layering by two tetrahedra, which
  carry no triangle of the two faces.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint
open Complex OnePoint

namespace FurtherTheory.PillowBall

/-- The triangles at the corner `1` cover the pentagon and meet in common faces. -/
theorem pentagon_fan :
    let K := fun S : Set (Fin 5) => convexHull ℝ ((kleinPoint ∘ corners) '' S)
    K {2, 3, 4} ∪ (K {0, 2, 4} ∪ K {0, 1, 2}) = K univ ∧
      K {2, 3, 4} ∩ K {0, 2, 4} ⊆ K ({2, 3, 4} ∩ {0, 2, 4}) ∧
      K {0, 1, 2} ∩ K {2, 3, 4} ⊆ K ({0, 1, 2} ∩ {2, 3, 4}) ∧
      K {0, 1, 2} ∩ K {0, 2, 4} ⊆ K ({0, 1, 2} ∩ {0, 2, 4}) := by
  intro K
  let P : Fin 3 → ℝ := ![-1, 0, 0]
  let A : Fin 3 → ℝ := ![0, 0, -1]
  let B : Fin 3 → ℝ := ![1, 0, 0]
  let C : Fin 3 → ℝ := ![4 / 5, 0, 3 / 5]
  let D : Fin 3 → ℝ := ![0, 0, 1]
  have hK : ∀ S, K S = convexHull ℝ ((![P, A, B, C, D] : Fin 5 → Fin 3 → ℝ) '' S) := fun S => by
    simp only [K, kleinPoint_corners, P, A, B, C, D]
  let z : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hcover := (pentagon_cover 1 3 (.inr rfl)).1
  have s1 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 1} = {2, 3, 4} := by ext k; fin_cases k <;> simp
  have s3 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 3} = {1, 2, 4} := by ext k; fin_cases k <;> simp
  have i₁ : ({2, 3, 4} : Set (Fin 5)) ∩ {0, 2, 4} = {2, 4} := by ext k; fin_cases k <;> simp
  have i₂ : ({0, 1, 2} : Set (Fin 5)) ∩ {2, 3, 4} = {2} := by ext k; fin_cases k <;> simp
  have i₃ : ({0, 1, 2} : Set (Fin 5)) ∩ {0, 2, 4} = {0, 2} := by ext k; fin_cases k <;> simp
  -- the quadrilateral `-1, 0, 1, ∞` with its two diagonals
  have q₁ : convexHull ℝ ({P, A, B} : Set _) ∪ convexHull ℝ ({P, B, D} : Set _) =
      convexHull ℝ ({P, A, B, D} : Set _) :=
    convexHull_quad (r := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [P, A, B, D] <;> norm_num)
  have q₂ : convexHull ℝ ({A, B, D} : Set _) ∪ convexHull ℝ ({A, D, P} : Set _) =
      convexHull ℝ ({A, B, D, P} : Set _) :=
    convexHull_quad (r := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [P, A, B, D] <;> norm_num)
  have e₁ : ({A, B, D, P} : Set (Fin 3 → ℝ)) = {P, A, B, D} := by ext; simp; tauto
  have e₂ : ({A, D, P} : Set (Fin 3 → ℝ)) = {P, A, D} := by ext; simp; tauto
  have e₃ : ({P, B, D} : Set (Fin 3 → ℝ)) = {B, D, P} := by ext; simp; tauto
  change K _ ∪ (K _ ∪ K _) = K univ at hcover
  rw [← hcover, s1, s3]
  simp only [hK, i₁, i₂, i₃, image_insert_eq, image_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e₂, q₂, e₁, ← q₁, union_comm (convexHull ℝ {P, B, D})]
  · rw [e₃]
    refine convexHull_quad_inter (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 + z) ?_ ?_ ?_
    all_goals simp [z, B, C, D, P]
    all_goals norm_num
  · refine (inter_subset_singleton z ?_ ?_ ?_ ?_).trans (subset_convexHull ℝ _)
    · rintro x (rfl | rfl | rfl) <;> simp [z, P, A, B]
    all_goals simp [z, B, C, D]
  · rw [inter_comm, show ({P, B, D} : Set (Fin 3 → ℝ)) = {P, D, B} by ext; simp; tauto,
      show ({P, A, B} : Set (Fin 3 → ℝ)) = {P, B, A} by ext; simp; tauto]
    refine convexHull_quad_inter z ?_ ?_ ?_
    all_goals simp [z, P, A, B, D]

/-- Three sides on the triangles at the corner `1` triangulate the pentagon. -/
theorem isPolygonTriangulation_fan
    {s₁ s₂ s₃ : triangulation.Lift DoubledBall.hyperbolicStructure × Fin 4}
    (h₁ : sideVertices cornerVertices s₁ = corners '' {2, 3, 4})
    (h₂ : sideVertices cornerVertices s₂ = corners '' {0, 2, 4})
    (h₃ : sideVertices cornerVertices s₃ = corners '' {0, 1, 2}) :
    IsPolygonTriangulation cornerVertices (range corners) {s₁, s₂, s₃} :=
  isPolygonTriangulation_three h₁ h₂ h₃
    ⟨ncard_eq_three.2 ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩,
      ncard_eq_three.2 ⟨0, 2, 4, by decide, by decide, by decide, rfl⟩,
      ncard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩⟩
    ⟨fun e => by simpa using (Set.ext_iff.1 e 0), fun e => by simpa using (Set.ext_iff.1 e 0),
      fun e => by simpa using (Set.ext_iff.1 e 1)⟩ pentagon_fan

/-- Lifts of different tetrahedra are different. -/
theorem pillowLift_ne {t u : Fin 5} (h : t ≠ u) : pillowLift t ≠ pillowLift u := fun e =>
  h (congrArg Lift.tet e)

/-- **Two flips inside the pentagon** are a layering by two tetrahedra. -/
theorem isLayered_pentagon_two :
    IsLayered cornerVertices (range corners)
      {(pillowLift 2, 0), (pillowLift 4, 0), (pillowLift 2, 2)} [pillowLift 0, pillowLift 3]
      {(pillowLift 1, 0), (pillowLift 1, 3), (pillowLift 4, 3)} := by
  have e : ∀ t a S, (∀ k : Fin 5, (k ≠ t ∧ k ≠ name t a) ↔ k ∈ S) →
      sideVertices cornerVertices (pillowLift t, a) = corners '' S := fun t a S h => by
    rw [sideVertices_corners]
    exact congrArg _ (Set.ext h)
  refine IsLayered.cons (s := (pillowLift 2, 0)) (s' := (pillowLift 4, 0)) (a := 1) (a' := 3)
    (isPolygonTriangulation_pentagon (.inl rfl)
      (e 2 0 _ (by intro k; fin_cases k <;> simp [name]))
      (e 4 0 _ (by intro k; fin_cases k <;> simp [name]))
      (e 2 2 _ (by intro k; fin_cases k <;> simp [name])))
    (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)) (by decide)
    (isGluedSide_corners 2 0) (isGluedSide_corners 4 0) ?_
  rw [show (({(pillowLift 2, 0), (pillowLift 4, 0), (pillowLift 2, 2)} : Set _) \
      {(pillowLift 2, 0), (pillowLift 4, 0)}) ∪
      {x : _ × Fin 4 | x.1 = pillowLift 0 ∧ x.2 ≠ 1 ∧ x.2 ≠ 3} =
      {(pillowLift 0, 0), (pillowLift 0, 2), (pillowLift 2, 2)} by
    ext ⟨K, b⟩
    fin_cases b <;> simp [pillowLift_ne (show (2 : Fin 5) ≠ 4 by decide)]
    tauto]
  refine IsLayered.cons (s := (pillowLift 0, 2)) (s' := (pillowLift 2, 2)) (a := 0) (a' := 3)
    (isPolygonTriangulation_pentagon (.inr rfl)
      (e 0 0 _ (by intro k; fin_cases k <;> simp [name]))
      (e 0 2 _ (by intro k; fin_cases k <;> simp [name]))
      (e 2 2 _ (by intro k; fin_cases k <;> simp [name])))
    (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
    (by decide) (isGluedSide_corners 0 2) (isGluedSide_corners 2 2) ?_
  rw [show (({(pillowLift 0, 0), (pillowLift 0, 2), (pillowLift 2, 2)} : Set _) \
      {(pillowLift 0, 2), (pillowLift 2, 2)}) ∪
      {x : _ × Fin 4 | x.1 = pillowLift 3 ∧ x.2 ≠ 0 ∧ x.2 ≠ 3} =
      {(pillowLift 0, 0), (pillowLift 3, 1), (pillowLift 3, 2)} by
    ext ⟨K, b⟩
    fin_cases b <;> simp]
  refine IsLayered.nil
    (isPolygonTriangulation_fan (e 0 0 _ (by intro k; fin_cases k <;> simp [name]))
      (e 3 1 _ (by intro k; fin_cases k <;> simp [name]))
      (e 3 2 _ (by intro k; fin_cases k <;> simp [name])))
    (isPolygonTriangulation_fan (e 1 0 _ (by intro k; fin_cases k <;> simp [name]))
      (e 1 3 _ (by intro k; fin_cases k <;> simp [name]))
      (e 4 3 _ (by intro k; fin_cases k <;> simp [name]))) ?_
  rintro x (rfl | rfl | rfl)
  exacts [⟨_, Or.inl rfl, isGluedSide_corners 0 0⟩, ⟨_, Or.inr (.inl rfl), isGluedSide_corners 3 1⟩,
    ⟨_, Or.inr (.inr rfl), isGluedSide_corners 3 2⟩]

/-- The two tetrahedra of this layering carry no triangle of the first or of the last
triangulation. -/
theorem exists_isLayered_pentagon_two :
    ∃ (L L' : triangulation.Lift DoubledBall.hyperbolicStructure)
      (X Y : Set (triangulation.Lift DoubledBall.hyperbolicStructure × Fin 4)),
      IsLayered cornerVertices (range corners) X [L, L'] Y ∧ ∀ s ∈ X ∪ Y, s.1 ∉ [L, L'] := by
  refine ⟨_, _, _, _, isLayered_pentagon_two, ?_⟩
  rintro s ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;>
    exact ⟨pillowLift_ne (by decide), pillowLift_ne (by decide)⟩

end FurtherTheory.PillowBall

end
