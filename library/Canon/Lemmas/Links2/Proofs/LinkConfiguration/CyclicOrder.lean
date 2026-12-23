/-
Cyclic orders of moving points on a circle.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceWeight

/-!
# Cyclic orders at small times

Points on a circle move with constant speeds.  At small positive times they are in the cyclic order
of a list exactly when, for some rotation of the list, their parameters increase at the start, and
the speeds increase among the points that start together.

## Main results

* `Published2.Links.LinkConfiguration.exists_isRotated_toIcoMod_iff`: the order of numbers does not
  depend on their representatives modulo `2π`.
* `Published2.Links.LinkConfiguration.eventually_exists_isRotated_iff`: the order at small times.
-/

open Set Filter
open scoped Topology
open Jacobi.Invariance (IsCyclicOrder offset isCyclicOrder_iff_isRotated)

namespace Published2.Links.LinkConfiguration

variable {α : Type*}

/-- Numbers less than a period apart are in cyclic order along a list when they increase along a
rotation of it. -/
theorem isCyclicOrder_get_iff {f : α → ℝ} (hf : ∀ a b, f a - f b < 2 * Real.pi) (l : List α) :
    IsCyclicOrder (fun i => f (l.get i)) ↔
      ∃ r : List α, r.IsRotated l ∧ r.Pairwise fun a b => f a < f b := by
  rcases l with _ | ⟨x, l'⟩
  · exact ⟨fun _ => ⟨[], .refl _, .nil⟩, fun _ i => i.elim0⟩
  set l := x :: l'
  have : Nonempty (Fin l.length) := ⟨⟨0, by simp [l]⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => f (l.get i)
  have h := isCyclicOrder_iff_isRotated (x := fun i => f (l.get i) - f (l.get j)) fun i =>
    ⟨sub_nonneg.2 (hj i), hf _ _⟩
  simp only [sub_lt_sub_iff_right] at h
  have h' : IsCyclicOrder (fun i => f (l.get i) - f (l.get j)) ↔
      IsCyclicOrder fun i => f (l.get i) := by
    simp [IsCyclicOrder, offset]
  rw [← h', h]
  constructor
  · rintro ⟨r, hr, hp⟩
    exact ⟨r.map l.get, by simpa using hr.map l.get, List.pairwise_map.2 hp⟩
  · rintro ⟨r, hr, hp⟩
    obtain ⟨k, rfl⟩ := hr.symm
    refine ⟨(List.finRange l.length).rotate k, .symm ⟨k, rfl⟩, ?_⟩
    rwa [← List.map_get_finRange l, ← List.map_rotate, List.pairwise_map] at hp

/-- A cyclic order does not depend on the representatives modulo `2π`. -/
theorem isCyclicOrder_toIcoMod {s : ℕ} (θ : Fin s → ℝ) :
    IsCyclicOrder (fun i => toIcoMod Real.two_pi_pos 0 (θ i)) ↔ IsCyclicOrder θ := by
  have h : ∀ z a, offset (fun i => toIcoMod Real.two_pi_pos 0 (θ i)) z a = offset θ z a := by
    intro z a
    have h : ∀ x, toIcoMod Real.two_pi_pos 0 x =
        x - toIcoDiv Real.two_pi_pos 0 x • (2 * Real.pi) := fun _ => rfl
    rw [offset, offset, h (θ a), h (θ z), sub_sub_sub_comm, ← sub_smul, toIcoMod_sub_zsmul]
  simp only [IsCyclicOrder, h]

/-- Numbers less than a period apart increase along a rotation of a list exactly when their
representatives in the first period do. -/
theorem exists_isRotated_toIcoMod_iff {f : α → ℝ} (hf : ∀ a b, f a - f b < 2 * Real.pi)
    (l : List α) :
    (∃ r : List α, r.IsRotated l ∧ r.Pairwise fun a b =>
        toIcoMod Real.two_pi_pos 0 (f a) < toIcoMod Real.two_pi_pos 0 (f b)) ↔
      ∃ r : List α, r.IsRotated l ∧ r.Pairwise fun a b => f a < f b := by
  rw [← isCyclicOrder_get_iff hf, ← isCyclicOrder_toIcoMod, ← isCyclicOrder_get_iff
    (f := fun a => toIcoMod Real.two_pi_pos 0 (f a))]
  intro a b
  have ha := toIcoMod_mem_Ico Real.two_pi_pos 0 (f a)
  have hb := toIcoMod_mem_Ico Real.two_pi_pos 0 (f b)
  linarith [ha.2, hb.1]

/-- Along small times numbers with speeds are ordered by their values, and by the speeds if the
values agree. -/
theorem eventually_add_mul_lt_iff [Finite α] (x w : α → ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ a b, x a + ε * w a < x b + ε * w b ↔ x a < x b ∨ x a = x b ∧ w a < w b := by
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  have hlim : Tendsto (fun ε : ℝ => x b - x a + ε * (w b - w a)) (𝓝[>] 0) (𝓝 (x b - x a)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ => x b - x a + ε * (w b - w a) := by fun_prop
    simpa using this.tendsto 0
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · filter_upwards [hlim.eventually (eventually_gt_nhds (sub_pos.2 h))] with ε hε
    exact iff_of_true (by linarith) (Or.inl h)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [h, mem_Ioi.1 hε]
  · filter_upwards [hlim.eventually (eventually_lt_nhds (sub_neg.2 h))] with ε hε
    exact iff_of_false (by linarith) (by simp [h.le, h.ne'])

/-- **The order at small times.**  For numbers in one period with speeds: the points of the circle
at small times are in the cyclic order of a list exactly when a rotation of the list has increasing
values, and increasing speeds where the values agree. -/
theorem eventually_exists_isRotated_iff [Finite α] {x : α → ℝ}
    (hx : ∀ a, x a ∈ Ico 0 (2 * Real.pi)) (w : α → ℝ) (l : List α) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ((∃ r : List α, r.IsRotated l ∧ r.Pairwise fun a b =>
        toIcoMod Real.two_pi_pos 0 (x a + ε * w a) < toIcoMod Real.two_pi_pos 0 (x b + ε * w b)) ↔
      ∃ r : List α, r.IsRotated l ∧ r.Pairwise fun a b =>
        x a < x b ∨ x a = x b ∧ w a < w b) := by
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, x a + ε * w a - (x b + ε * w b) < 2 * Real.pi := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have hlim : Tendsto (fun ε : ℝ => x a + ε * w a - (x b + ε * w b)) (𝓝[>] 0)
        (𝓝 (x a - x b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun ε : ℝ => x a + ε * w a - (x b + ε * w b) := by fun_prop
      simpa using this.tendsto 0
    exact hlim.eventually (eventually_lt_nhds (by linarith [(hx a).2, (hx b).1]))
  filter_upwards [hp, eventually_add_mul_lt_iff x w] with ε h1 h2
  rw [exists_isRotated_toIcoMod_iff (f := fun a => x a + ε * w a) h1]
  simp only [h2]

end Published2.Links.LinkConfiguration
