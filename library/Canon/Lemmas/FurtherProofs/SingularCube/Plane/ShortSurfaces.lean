/-
Surfaces which move for a short time.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleTube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillSurfaces

/-!
# Surfaces which move for a short time

The map of a surface between two links is also that of a surface which moves between the times `-1`
and `1` only.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.IsMap.exists_short`
-/

open Set
open scoped Topology

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L L' : Set Y} {T : LinkGroups U L₀} {D : Set (ℝ × Y)} {a b c d : ℝ}

/-- Before its first time and after its second one, a surface may stand still. -/
theorem LinkGroups.IsMap.exists_stillSurface {m : T.Group L →+ T.Group L'}
    (hm : T.IsMap D a b L L' m) (hc : c < a) (hd : b < d) : ∃ n,
      T.IsMap (stillSurface D a b) c d L L' n ∧ ∃ s : ℤˣ, ∀ x, n x = s • m x := by
  have h := T.isSurface hm
  have hab := h.lt
  have h1 {t : ℝ} (ht : t ≤ a) : ∀ᶠ s in 𝓝 t, ∀ y, (s, y) ∈ stillSurface D a b ↔ y ∈ L :=
    (h.isSurface_stillSurface ht le_rfl).eventually_left
  have h2 {t : ℝ} (ht : b ≤ t) : ∀ᶠ s in 𝓝 t, ∀ y, (s, y) ∈ stillSurface D a b ↔ y ∈ L' :=
    (h.isSurface_stillSurface le_rfl ht).eventually_right
  have hS := h.isSurface_stillSurface hc.le hd.le
  obtain ⟨n, hn⟩ := T.exists_isMap hS
  obtain ⟨i, hi⟩ := T.exists_isMap (hS.between le_rfl hc (hab.trans hd).le (h1 hc.le) (h1 le_rfl))
  obtain ⟨k, hk⟩ := T.exists_isMap (hS.between hc.le (hab.trans hd) le_rfl (h1 le_rfl) (h2 hd.le))
  obtain ⟨m', hm'⟩ := T.exists_isMap (hS.between hc.le hab hd.le (h1 le_rfl) (h2 le_rfl))
  obtain ⟨i', hi'⟩ := T.exists_isMap (hS.between (hc.trans hab).le hd le_rfl (h2 le_rfl) (h2 hd.le))
  obtain ⟨s₁, h₁⟩ := T.exists_eq_smul hi fun t ht => (h1 ht.2).self_of_nhds
  obtain ⟨s₂, h₂⟩ := T.exists_eq_smul hi' fun t ht => (h2 ht.1).self_of_nhds
  obtain ⟨s₃, h₃⟩ := hm.exists_eq_smul hm' fun t ht y =>
    (mem_stillSurface_iff (p := (t, y)) ht).symm
  obtain ⟨s₄, h₄⟩ := T.exists_apply_eq hm' hi' hk
  obtain ⟨s₅, h₅⟩ := T.exists_apply_eq hi hk hn
  refine ⟨n, hn, s₅ * s₁ * s₄ * s₂ * s₃, fun x => ?_⟩
  have h6 (s : ℤˣ) {x y : T.Group L'} (h : x = s • y) : y = s • x := by
    rw [h, smul_smul, Int.units_mul_self, one_smul]
  rw [h6 _ (h₅ x), h₁, map_units_smul, h6 _ (h₄ x), h₂, h₃]
  simp only [smul_smul, mul_assoc]

/-- **Surfaces may move for a short time.** -/
theorem LinkGroups.IsMap.exists_short {m : T.Group L →+ T.Group L'} (hm : T.IsMap D a b L L' m)
    (hc : c < -1) (hd : 1 < d) : ∃ D' n, T.IsMap D' c d L L' n ∧ (∃ s : ℤˣ, ∀ x, n x = s • m x) ∧
      ∀ t, (∃ u ∈ Icc a b, ∀ y, (t, y) ∈ D' ↔ (u, y) ∈ D) ∧ (t ≤ -1 → ∀ y, (t, y) ∈ D' ↔ y ∈ L) ∧
        (1 ≤ t → ∀ y, (t, y) ∈ D' ↔ y ∈ L') := by
  have h := T.isSurface hm
  have hab := h.lt
  have hr : 0 < (b - a) / 2 := by linarith
  have h1 : (b - a) / 2 * c + (a + b) / 2 < a := by nlinarith
  have h2 : b < (b - a) / 2 * d + (a + b) / 2 := by nlinarith
  obtain ⟨k, hk, s, hs⟩ := hm.exists_stillSurface h1 h2
  obtain ⟨n, hn⟩ := T.exists_isMap ((T.isSurface hk).comp_time hr)
  obtain ⟨s', hs'⟩ := T.exists_eq_of_time (τ := fun t => (b - a) / 2 * t + (a + b) / 2)
    (by fun_prop) (fun t => by simpa using hab) hn hk fun _ _ _ => .rfl
  refine ⟨_, n, hn, ⟨s' * s, fun x => ?_⟩, fun t =>
    ⟨⟨max a (min b ((b - a) / 2 * t + (a + b) / 2)), ?_, fun y => .rfl⟩, fun ht y => ?_,
      fun ht y => ?_⟩⟩
  · rw [mul_smul, ← hs, hs', smul_smul, Int.units_mul_self, one_smul]
  · exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  · exact (h.isSurface_stillSurface (c := (b - a) / 2 * t + (a + b) / 2) (by nlinarith)
      le_rfl).eventually_left.self_of_nhds y
  · exact (h.isSurface_stillSurface (d := (b - a) / 2 * t + (a + b) / 2) le_rfl
      (by nlinarith)).eventually_right.self_of_nhds y

end FurtherProofs.SingularCube
