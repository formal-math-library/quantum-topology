/-
The components without crossings of a pair of turned links.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedPairReach

/-!
# Components without crossings in a turned pair

A component without crossings does not meet the wall, so its image under the map of its side is a
component without crossings of the other link.  So the two diagrams have equally many of them.

## Main results

* `Knot.TurnedPair.card_free_eq`: the numbers of components without crossings agree.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}

include hM in
/-- A component without crossings is carried onto a component without crossings. -/
theorem exists_free_image (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)
    {i : Fin n} (hi : ∀ t, D i t ∉ D.crossings) :
    ∃ i', (∀ t, D' i' t ∉ D'.crossings) ∧ (∃ t', L' i' t' = hM.move (L i 0)) ∧
      ∀ t', ∃ x, L' i' t' = hM.move (L i x) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hne : ∀ x, ‖vertProj (L i x)‖ ≠ 1 := by
    intro x hx
    rw [← hD.1] at hx
    obtain ⟨u, -, hu⟩ := hcross i x (x + 2 * Real.pi) (by linarith) hx
      (by rw [D.periodic i x, hx])
    exact hi u hu
  have hside : ∀ x, decide (‖vertProj (L i x)‖ < 1) = decide (‖vertProj (L i 0)‖ < 1) := by
    intro x
    by_contra hd
    obtain ⟨s, -, hs⟩ := exists_norm_eq_one_of_ne hd
    exact hne s hs
  obtain ⟨i', ψ, hψ, hval, hmono⟩ := hM.exists_lift (i := i) hpi fun x _ => ⟨hne x, hside x⟩
  have hval' : ∀ x ∈ Icc 0 (2 * Real.pi), L' i' (ψ x) = hM.move (L i x) := fun x hx => by
    rw [hval x hx, move, hside x]
  have h0 := left_mem_Icc.2 hpi.le
  have h2 := right_mem_Icc.2 hpi.le
  obtain ⟨-, m, hm⟩ := L'.injective (show L' i' (ψ (2 * Real.pi)) = L' i' (ψ 0) by
    rw [hval' _ h2, hval' _ h0]
    congr 1
    simpa using L.periodic i 0)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : ψ (2 * Real.pi) = ψ 0 := by push_cast at hm; linarith
    split_ifs at hmono <;> exact hpi.ne' (hmono.injOn h2 h0 this)
  have hsurj : ∀ t, ∃ x ∈ Icc 0 (2 * Real.pi), L' i' t = L' i' (ψ x) := by
    intro t
    obtain ⟨l, hl, hlψ⟩ : ∃ l : ℤ, t + l * (2 * Real.pi) ∈ uIcc (ψ 0) (ψ (2 * Real.pi)) ∧
      L' i' (t + l * (2 * Real.pi)) = L' i' t := by
      refine ⟨-toIcoDiv hpi (min (ψ 0) (ψ (2 * Real.pi))) t, ?_, (L'.periodic i').int_mul _ t⟩
      have hmod := toIcoMod_mem_Ico hpi (min (ψ 0) (ψ (2 * Real.pi))) t
      rw [toIcoMod, zsmul_eq_mul] at hmod
      push_cast
      have hspan : 2 * Real.pi ≤ |ψ (2 * Real.pi) - ψ 0| := by
        rw [hm, abs_mul, abs_of_pos hpi]
        exact le_mul_of_one_le_left hpi.le (by exact_mod_cast Int.one_le_abs hm0)
      have hmax : max (ψ 0) (ψ (2 * Real.pi)) - min (ψ 0) (ψ (2 * Real.pi)) =
          |ψ (2 * Real.pi) - ψ 0| := max_sub_min_eq_abs _ _
      exact ⟨by linarith [hmod.1], by linarith [hmod.2]⟩
    obtain ⟨x, hx, hxt⟩ := intermediate_value_uIcc (a := 0) (b := 2 * Real.pi) hψ.continuousOn hl
    rw [uIcc_of_le hpi.le] at hx
    exact ⟨x, hx, by rw [← hlψ, ← hxt]⟩
  refine ⟨i', fun t ht => ?_, ⟨ψ 0, hval' 0 h0⟩, fun t => ?_⟩
  · obtain ⟨x, hx, hxt⟩ := hsurj t
    refine hi x ((hM.mem_crossings_iff hD hD' (i := i) (s := x) (i' := i') (s' := t) ?_).1 ht)
    rw [hxt, hval' x hx, move_move]
  · obtain ⟨x, hx, hxt⟩ := hsurj t
    exact ⟨x, hxt.trans (hval' x hx)⟩

include hM in
/-- The first diagram has at most as many components without crossings as the second. -/
theorem card_free_le (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings) :
    Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings} ≤
      Nat.card {i : Fin n' // ∀ t, D' i t ∉ D'.crossings} := by
  choose φ hφ hmem hsub using fun i : {i : Fin n // ∀ t, D i t ∉ D.crossings} =>
    hM.exists_free_image hD hD' hcross i.2
  refine Nat.card_le_card_of_injective (fun i => ⟨φ i, hφ i⟩) fun i j hij => Subtype.ext ?_
  obtain ⟨t, ht⟩ := hmem j
  rw [← show φ i = φ j from congrArg Subtype.val hij] at ht
  obtain ⟨x, hx⟩ := hsub i t
  have := congrArg hM.move (hx.symm.trans ht)
  rw [move_move, move_move] at this
  exact (L.injective this).1

include hM in
/-- **The two diagrams have equally many components without crossings.** -/
theorem card_free_eq (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)
    (hcross' : ∀ i s t, s < t → ‖D' i s‖ = 1 → ‖D' i t‖ = 1 →
      ∃ u ∈ Ioo s t, D' i u ∈ D'.crossings) :
    Nat.card {i : Fin n' // ∀ t, D' i t ∉ D'.crossings} =
      Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings} :=
  le_antisymm (hM.symm.card_free_le hD' hD hcross') (hM.card_free_le hD hD' hcross)

end TurnedPair

end Knot
