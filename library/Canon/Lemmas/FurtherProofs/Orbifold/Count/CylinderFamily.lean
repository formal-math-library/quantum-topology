/-
The equation on a cylinder is that of its slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily

/-!
# The equation on a cylinder

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isCylindrical_family`: far out the equation on a cylinder is
  that of its slices.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

private theorem exists_abs_iteratedDeriv_one_le (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) t| ≤ C :=
  ⟨1, fun t => by rw [iteratedDeriv_const]; split_ifs <;> simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

omit [J.Boundaryless] in
private theorem time_cylinder_eq {p q : ℝ × N.Slice} (h : q.1 = p.1)
    (hp : 0 < N.cylinder.time p) : N.cylinder.time q = N.cylinder.time p := by
  obtain ⟨k, r, hr, rfl⟩ := N.cylinder.isEndSystem.exists_map_eq hp
  rcases k with k | k
  · have h1 := N.cylinder.isEndSystem.apply_map (.inl k) (r.1, q.2)
      (((N.cylinder.endAt (.inl k)).mem_source_map (r.1, q.2)).2
        (((N.cylinder.endAt (.inl k)).mem_source_map r).1 hr))
    refine Eq.trans ?_ (h1.trans (N.cylinder.isEndSystem.apply_map (.inl k) r hr).symm)
    exact congrArg N.cylinder.time (Prod.ext h rfl)
  · have h1 := N.cylinder.isEndSystem.apply_map (.inr k) (r.1, q.2)
      (((N.cylinder.endAt (.inr k)).mem_source_map (r.1, q.2)).2
        (((N.cylinder.endAt (.inr k)).mem_source_map r).1 hr))
    refine Eq.trans ?_ (h1.trans (N.cylinder.isEndSystem.apply_map (.inr k) r hr).symm)
    exact congrArg N.cylinder.time (Prod.ext h rfl)

/-- **The equation on a cylinder** is that of its slices. -/
theorem isCylindrical_family (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    (N.family Λ).IsCylindrical N.cylinder where
  isStraight _ _ := .one
  isAdapted := N.isAdapted_family Λ
  exists_isLocalOver := by
    refine ⟨0, fun f h p hfh => N.term.majorant_perturbation_congr contDiff_const
      exists_abs_iteratedDeriv_one_le fun _ y => hfh (p.1, y) ?_, fun m => m.elim⟩
    rcases le_or_gt (N.cylinder.time p) 0 with h1 | h1
    · refine (max_eq_left (le_of_not_gt fun h2 => ?_)).trans (max_eq_left h1).symm
      exact h1.not_gt ((N.time_cylinder_eq (p := (p.1, y)) (q := p) rfl h2).symm ▸ h2)
    · exact congrArg (max 0) (N.time_cylinder_eq rfl h1)

end FurtherProofs.Orbifold.SliceDatum
