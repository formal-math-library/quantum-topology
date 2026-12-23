import Canon.Lemmas.Knot.TubeTopology

/-!
# Fibrewise pushes of a tube

* `Knot.Tube.fibrePush`: the map of `M` obtained from a tube and a family `φ i t` of maps of the
  plane that depends on the component and on the circle coordinate.
* `Knot.Tube.fibrePush_apply`: the fibrewise push of a tube by a family that is periodic in the
  circle coordinate sends `T i (t, w)` to `T i (t, φ i t w)`.
* `Knot.Tube.fibrePush_of_forall_ne`: the fibrewise push of a tube fixes the points outside the
  image of the tube.
* `Knot.Tube.fibrePush_of_notMem`: the fibrewise push of a tube by a family that is the identity
  outside the discs of radius `R i` is the identity off the open solid tori of these radii.
* `Knot.Tube.exists_mem_Icc_add_int_mul`: every real number differs by an integer multiple of `2π`
  from a point of `[0, 2π]`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The map of `M` obtained from a tube and a family `φ i t` of maps of the plane that depends on
the component and on the circle coordinate: a point `T i (t, w)` of the tube goes to
`T i (t, φ i t w)`, and the points outside the image of the tube are fixed. -/
noncomputable def fibrePush (T : Tube L) (φ : Fin n → ℝ → ℂ → ℂ) (x : M) : M :=
  @dite M (∃ i, ∃ p : ℝ × ℂ, T i p = x) (Classical.propDecidable _)
    (fun h => T h.choose (h.choose_spec.choose.1,
      φ h.choose h.choose_spec.choose.1 h.choose_spec.choose.2)) (fun _ => x)

/-- The fibrewise push of a tube by a family that is periodic in the circle coordinate sends
`T i (t, w)` to `T i (t, φ i t w)`. -/
theorem fibrePush_apply (T : Tube L) {φ : Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.fibrePush φ (T i (t, w)) = T i (t, φ i t w) := by
  have key : ∀ (j : Fin n) (q : ℝ × ℂ), T j q = T i (t, w) →
      T j (q.1, φ j q.1 q.2) = T i (t, φ i t w) := by
    rintro j ⟨t', w'⟩ hs
    obtain ⟨rfl, rfl, k, hk⟩ := T.injective hs
    have hper : Function.Periodic (fun s => φ j s w') (2 * Real.pi) := fun s => hφ j s w'
    have h1 : φ j t' w' = φ j t w' := by
      have h2 : φ j (t + k * (2 * Real.pi)) w' = φ j t w' := hper.int_mul k t
      rw [← h2, show t + k * (2 * Real.pi) = t' by linarith]
    exact T.apply_eq_iff.2 ⟨rfl, h1, k, hk⟩
  have h : ∃ j, ∃ p : ℝ × ℂ, T j p = T i (t, w) := ⟨i, (t, w), rfl⟩
  rw [fibrePush, dif_pos h]
  exact key _ _ h.choose_spec.choose_spec

/-- The fibrewise push of a tube fixes the points outside the image of the tube. -/
theorem fibrePush_of_forall_ne (T : Tube L) (φ : Fin n → ℝ → ℂ → ℂ) {x : M}
    (hx : ∀ i, ∀ p : ℝ × ℂ, T i p ≠ x) : T.fibrePush φ x = x := by
  have h : ¬ ∃ i, ∃ p : ℝ × ℂ, T i p = x := by
    rintro ⟨i, p, hp⟩
    exact hx i p hp
  rw [fibrePush, dif_neg h]

/-- The fibrewise push of a tube by a family that is the identity outside the discs of radius
`R i` is the identity off the open solid tori of these radii. -/
theorem fibrePush_of_notMem (T : Tube L) {φ : Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w) {R : Fin n → ℝ}
    (hR : ∀ i t w, R i ≤ ‖w‖ → φ i t w = w) {x : M}
    (hx : x ∉ ⋃ i, T i '' (univ ×ˢ ball (0 : ℂ) (R i))) : T.fibrePush φ x = x := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    rw [T.fibrePush_apply hφ, hR i t w]
    by_contra hw
    exact hx (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hw)⟩, rfl⟩)
  · exact T.fibrePush_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩

/-- Every real number differs by an integer multiple of `2π` from a point of `[0, 2π]`. -/
theorem exists_mem_Icc_add_int_mul (t : ℝ) :
    ∃ t₀ ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, t = t₀ + k * (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩, ⌊t / (2 * Real.pi)⌋, by ring⟩
  · have h1 := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at h1
    linarith
  · have h1 := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at h1
    linarith

end Knot.Tube
