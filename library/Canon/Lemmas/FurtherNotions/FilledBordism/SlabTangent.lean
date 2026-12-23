import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold

/-!
# The corners of a bordism with coloured boundary between two heights

Between two heights in intervals of its last direction a bordism with coloured boundary is bounded
by the hyperplane and the two slices.  These cross each other transversally.

## Main results

* `FurtherNotions.exists_wallCoord_eq_one`: a tangent vector across the hyperplane that keeps the
  height.
* `FurtherNotions.exists_mem_tangentSpace_of_heights`: the hyperplane and the slices through a point are
  independent.
-/

open Bundle Module Set HigherBord Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {n d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0} {y : (Fin r → ℝ) × (Fin d → ℝ)}
  {i : Fin d}

/-- At a height in an interval a bordism crosses the hyperplane along a vector that keeps the
height. -/
theorem exists_wallCoord_eq_one (h : GraphInf.IsTransverse σ.I σ.graphInf)
    (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : wallCoord r d y = 0) (j : Fin (k i + 1))
    (ha : (σ.I i).a j (ExtSimplex.vertex 0) ≤ heightCoord r i y)
    (hb : heightCoord r i y ≤ (σ.I i).b j (ExtSimplex.vertex 0)) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, wallCoord r d v = 1 ∧
      heightCoord r i v = 0 := by
  obtain ⟨z, hz, hzy, hz0, hzi⟩ := h.2 i j _ ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy,
    Submodule.zero_mem _⟩, rfl⟩ ((firstCoord_apply _).symm.trans h0) ha hb
  obtain ⟨v, hv, hzv⟩ := exists_mem_tangentSpace hz hzy
  rw [hzv] at hz0 hzi
  have hv0 : wallCoord r d v ≠ 0 := fun h => hz0 ((firstCoord_apply _).symm.trans h)
  have hvi : heightCoord r i v = 0 := hzi i le_rfl
  exact ⟨(wallCoord r d v)⁻¹ • v, Submodule.smul_mem _ _ hv, by simp [hv0], by simp [hvi]⟩

/-- Those of the hyperplane and the slices at two heights in intervals that pass through a point of
a bordism are independent there. -/
theorem exists_mem_tangentSpace_of_heights (h : GraphInf.IsTransverse σ.I σ.graphInf)
    {ja jb : Fin (k i + 1)} {a b : ℝ} (hab : a < b)
    (ha : a ∈ Icc ((σ.I i).a ja (ExtSimplex.vertex 0)) ((σ.I i).b ja (ExtSimplex.vertex 0)))
    (hb : b ∈ Icc ((σ.I i).a jb (ExtSimplex.vertex 0)) ((σ.I i).b jb (ExtSimplex.vertex 0)))
    (hy : y ∈ bordismPoints σ.toPBordSimplex) (u : Fin 3 → ℝ) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y,
      (wallCoord r d y = 0 → wallCoord r d v = u 0) ∧
      (heightCoord r i y = a → heightCoord r i v = u 1) ∧
      (heightCoord r i y = b → heightCoord r i v = u 2) := by
  by_cases hj : ∃ j, heightCoord r i y ∈
      Icc ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0))
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨e, he, he1⟩ := exists_heightCoord_eq_one hy j hj.1 hj.2
    obtain ⟨w, hw, hw0, hw1⟩ : ∃ w ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y,
        (wallCoord r d y = 0 → wallCoord r d w = 1) ∧ heightCoord r i w = 0 := by
      by_cases h0 : wallCoord r d y = 0
      · exact (exists_wallCoord_eq_one h hy h0 j hj.1 hj.2).imp
          fun w hw => ⟨hw.1, fun _ => hw.2.1, hw.2.2⟩
      · exact ⟨0, Submodule.zero_mem _, fun h => (h0 h).elim, map_zero _⟩
    let c : ℝ := if heightCoord r i y = a then u 1 else u 2
    refine ⟨(u 0 - c * wallCoord r d e) • w + c • e, Submodule.add_mem _ (Submodule.smul_mem _ _ hw)
      (Submodule.smul_mem _ _ he), fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · simp [hw0 h0]
    · simp [hw1, he1, c, h1]
    · simp [hw1, he1, c, h2, hab.ne']
  · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y,
        (wallCoord r d y = 0 → wallCoord r d w = u 0) := by
      by_cases h0 : wallCoord r d y = 0
      · have h1 := ((isSubmersiveOnAt_iff_map_tangentSpace hy).1
          (isSubmersiveOnAt_bordismPoints h hy h0)).2
        exact (h1.ge (trivial : u 0 ∈ ⊤)).imp fun w hw => ⟨hw.1, fun _ => hw.2⟩
      · exact ⟨0, Submodule.zero_mem _, fun h => (h0 h).elim⟩
    exact ⟨w, hw, hw0, fun h1 => (hj ⟨ja, h1 ▸ ha⟩).elim, fun h2 => (hj ⟨jb, h2 ▸ hb⟩).elim⟩

end FurtherNotions
