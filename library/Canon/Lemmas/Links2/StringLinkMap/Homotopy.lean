/-
Link homotopy of families of paths in the cylinder, in terms of homotopies of paths.
-/
import Canon.Knot.DiscStringLink
import Mathlib.Topology.Homotopy.Path

/-!
# Link homotopy and homotopies of paths

Two families of paths in the cylinder are link-homotopic exactly when their members are homotopic as
paths in the cylinder, by homotopies that keep different paths disjoint at every time.
-/

open Set unitInterval

namespace DiscStringLink

variable {n : ℕ} {p : Fin n → ℂ}

/-- Link homotopy depends only on the points of the paths at the times in `[0, 1]`. -/
theorem linkHomotopic_congr {γ γ' δ δ' : Fin n → ℝ → ℂ × ℝ}
    (h : ∀ i, EqOn (γ i) (γ' i) (Icc 0 1)) (h' : ∀ i, EqOn (δ i) (δ' i) (Icc 0 1)) :
    LinkHomotopic p γ δ ↔ LinkHomotopic p γ' δ' := by
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun i =>
    forall₂_congr fun s hs => ?_
  rw [h i hs, h' i hs]

/-- Two families of paths are link-homotopic exactly when there are homotopies of paths between
their members that stay in the cylinder and keep different paths disjoint at every time. -/
theorem linkHomotopic_extend_iff {γ δ : ∀ i, Path ((p i, 0) : ℂ × ℝ) (p i, 1)} :
    LinkHomotopic p (fun i => (γ i).extend) (fun i => (δ i).extend) ↔
      ∃ H : ∀ i, (γ i).Homotopy (δ i), (∀ i w, H i w ∈ cylinder) ∧
        ∀ t i j, i ≠ j → ∀ s s', H i (t, s) ≠ H j (t, s') := by
  constructor
  · rintro ⟨H, hc, hm, he, hs, hd⟩
    refine ⟨fun i =>
      { toFun := fun w => H i (w.1, w.2)
        continuous_toFun := (hc i).comp_continuous (by fun_prop) fun w => ⟨w.1.2, w.2.2⟩
        map_zero_left := fun t => (hs i t t.2).1.trans (Path.extend_apply _ t.2)
        map_one_left := fun t => (hs i t t.2).2.trans (Path.extend_apply _ t.2)
        prop' := ?_ }, fun i w => hm i _ w.1.2 _ w.2.2,
      fun t i j hij s s' => hd t t.2 i j hij s s.2 s' s'.2⟩
    rintro t _ (rfl | rfl)
    · exact (he i t t.2).1.trans (γ i).source.symm
    · exact (he i t t.2).2.trans (γ i).target.symm
  · rintro ⟨H, hm, hd⟩
    let π (s : ℝ) : I := projIcc 0 1 zero_le_one s
    refine ⟨fun i w => H i (π w.1, π w.2), fun i => ?_, fun i _ _ _ _ => hm i _, fun i t _ => ?_,
      fun i s _ => ?_, fun t _ i j hij s _ s' _ => hd _ i j hij _ _⟩
    · have hπ : Continuous π := continuous_projIcc
      exact ((H i).continuous.comp (by fun_prop)).continuousOn
    · simp [π]
    · simp only [π, projIcc_left, projIcc_right]
      exact ⟨(H i).apply_zero _, (H i).apply_one _⟩

end DiscStringLink
