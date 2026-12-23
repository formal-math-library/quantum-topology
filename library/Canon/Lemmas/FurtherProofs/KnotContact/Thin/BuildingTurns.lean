/-
Turns of buildings of discs of the quadric over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnedDiscs

/-!
# Turns of buildings over a thin knot

The words of the structures near the quadric are those of buildings of its discs.  A building that
joins short chords, or long ones, makes no turn and stays next to the slice of its top; one that
joins a long chord to short ones makes half a turn.

## Main result

* `KnotContact.Thin.IsSliced.eventually_building_turns`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ}

/-- **The turns of a building of discs of the quadric over a thin knot**, for all sliced strands
with one bound.  They are those of a disc, but the ends of a half turn may lie up to two or three
slices outside of the half. -/
theorem IsTame.eventually_building_turns (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        |∑ j, (Θ (t j) - Θ (s j))| < 1 ∧ ∑ j, n * (t j 0 - s j 0) = 0 ∧
        (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 → k = 1 ∧ ∀ i, e i = c)) ∧
      (1 ≤ c.length → (∀ i, (e i).length < 1) → ∃ σ δ : ℤˣ,
        |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 ∧
        ∑ j, n * (t j 0 - s j 0) = σ * Real.pi ∧
        (∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
          Icc (-(3 * Real.pi / (2 * m))) (Real.pi + 3 * Real.pi / (2 * m))) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 →
          ∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
            Icc (-(Real.pi / m)) (Real.pi + Real.pi / m))) := by
  filter_upwards [IsTame.eventually_isTurnedDisc hm C hk hk₀ h1] with ε hdisc ρ r z h K p i₀ hK
    S Θ hΘc hΘ F hF c k e A hw s t hs ht
  obtain ⟨ψ, hψ, hdisc⟩ := hdisc h K p i₀ hK S Θ hΘc hΘ F hF
  obtain ⟨φ, hf, -⟩ := exists_periods_prod S.isSeifertNormal hΘc hΘ
  have hB := hw.changes_induction hf (left := fun c => (F c).left) (right := fun c => (F c).right)
    (P := IsTurned (fun c => 1 ≤ c.length) (fun c => Real.cos (2 * m * (n * (F c).left 0)) < 0) ψ
      (Real.pi / (2 * m))) (fun c => ?_) fun c k e A hA l g hl =>
        (hdisc c k e A hA _ rfl).isTurned (by positivity) hl
  · set g := arcChange (fun v => (n * v 0, Θ v)) (fun c => (F c).left) (fun c => (F c).right) c e A
      with hg
    have hx (I : Finset (Fin (k + 1))) : ∑ j ∈ I, n * (t j 0 - s j 0) = (∑ j ∈ I, g j).1 := by
      rw [Prod.fst_sum, hg, hs, ht]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    have hy : ∑ j, (Θ (t j) - Θ (s j)) = (∑ j, g j).2 := by
      rw [Prod.snd_sum, hg, hs, ht]
      rfl
    have hmem {C : (ℝ × ℝ) × Chord (conormalCone K) → Prop} (hC : ∀ q ∈ List.ofFn fun i : Fin k =>
        (∑ j ∈ Finset.Iic i.castSucc, g j, e i), C q) (i : Fin k) := hC _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    have hpi := Real.pi_pos
    simp only [hx, hy]
    have hall {C : ℝ → Prop} (h2 : C (∑ j, g j).1)
        (h3 : ∀ q ∈ List.ofFn fun i : Fin k => (∑ j ∈ Finset.Iic i.castSucc, g j, e i), C q.1.1)
        (i : Fin (k + 1)) : C (∑ j ∈ Finset.Iic i, g j).1 := by
      refine Fin.lastCases ?_ (fun i => h3 _ (List.mem_ofFn.2 ⟨i, rfl⟩)) i
      rwa [show Finset.Iic (Fin.last k) = Finset.univ by ext i; simp [Fin.le_last]]
    obtain ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, σ, δ, h4, h5⟩ := hB
    · refine ⟨fun _ => ⟨?_, h3, hall (C := (|·| ≤ Real.pi / (2 * m)))
        (by rw [h3, abs_zero]; positivity) h4, fun h6 => ?_⟩,
        fun h6 h7 => ?_⟩
      · obtain ⟨-, q, -, -, h6⟩ | ⟨-, -, h6⟩ := h2
        · have h7 := _root_.abs_le.1 (hψ q.2)
          have h8 := _root_.abs_le.1 (hψ c)
          rw [h6, abs_lt]
          constructor <;> linarith
        · rw [h6, abs_zero]
          exact one_pos
      · obtain ⟨t, ht⟩ := h5 h6
        exact ⟨by simpa using congrArg List.length ht, hmem (C := fun q => q.2 = c) (by simp [ht])⟩
      · obtain ⟨-, q, hq, h8, -⟩ | ⟨h8, -⟩ := h2
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
          exact absurd h8 (h7 i).not_ge
        · exact absurd h6 h8
    · have hσ {a : ℝ} (ha : 0 ≤ a) : σ * (∑ j, g j).1 ∈ Icc (-a) (Real.pi + a) := by
        rw [h4]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> constructor <;> linarith
      refine ⟨fun h6 => ?_, fun _ _ => ⟨σ, δ, ?_, by rw [h4],
        hall (C := (σ * · ∈ Icc _ _)) ?_ fun q hq => ?_,
        fun h6 => hall (C := (σ * · ∈ Icc _ _)) ?_ fun q hq => ?_⟩⟩
      · obtain h6 | ⟨i, h6⟩ := h6
        · exact absurd h2 h6.not_ge
        · exact absurd h6 (hmem h3 i)
      · have h8 := _root_.abs_le.1 (hψ c)
        rw [h4, abs_lt]
        constructor <;> linarith
      · exact hσ (by positivity)
      · convert (h5 q hq).1 using 2 <;> ring
      · exact hσ (by positivity)
      · convert (h5 q hq).2 h6 using 2 <;> field_simp
  · by_cases hc : 1 ≤ c.length
    · exact .inl ⟨.inl ⟨hc, _, List.mem_singleton_self _, hc, by simp⟩, rfl, by simp; positivity,
        fun _ => ⟨0, rfl⟩⟩
    · exact .inl ⟨.inr ⟨hc, by simpa using hc, rfl⟩, rfl, by simp; positivity, fun _ => ⟨0, rfl⟩⟩

/-- **The turns of a building of discs of the quadric over a thin knot.** -/
theorem IsSliced.eventually_building_turns {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        |∑ j, (Θ (t j) - Θ (s j))| < 1 ∧ ∑ j, n * (t j 0 - s j 0) = 0 ∧
        (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 → k = 1 ∧ ∀ i, e i = c)) ∧
      (1 ≤ c.length → (∀ i, (e i).length < 1) → ∃ σ δ : ℤˣ,
        |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 ∧
        ∑ j, n * (t j 0 - s j 0) = σ * Real.pi ∧
        (∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
          Icc (-(3 * Real.pi / (2 * m))) (Real.pi + 3 * Real.pi / (2 * m))) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 →
          ∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
            Icc (-(Real.pi / m)) (Real.pi + Real.pi / m))) :=
  let ⟨C, _, hC⟩ := h.exists_isTame hm
  (IsTame.eventually_building_turns hm C hk hk₀ h1).mono fun _ hε => hε hC

end KnotContact.Thin

end
