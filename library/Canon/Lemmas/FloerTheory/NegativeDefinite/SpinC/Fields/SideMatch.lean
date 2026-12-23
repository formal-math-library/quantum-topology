/-
The transition on the lower side of two tuples joined by short arcs of the circles.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.TwistExtension

/-!
# Tuples joined by arcs of the lower circles

Let two tuples have their points on each lower circle inside one short rectangle of its band.
The turning function of the two tuples vanishes off those rectangles, so the factor between lifts
that leave out the tuples is there a function of the handlebody without zeros times an
exponential.  No integer function of a domain is needed.

## Main results

* `FloerTheory.NegativeDefinite.crossCount_eq_zero`: no passages outside the arc.
* `FloerTheory.NegativeDefinite.exists_side_factor`: the factor off the rectangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- A path of angles inside an arc passes no angle outside it. -/
theorem crossCount_eq_zero {θ m r a b : ℝ} {k : ℤ} (h₁ : m + r ≤ θ + k * (2 * π))
    (h₂ : θ + k * (2 * π) ≤ m - r + 2 * π) (ha : |a - m| < r) (hb : |b - m| < r) :
    crossCount θ a b = 0 := by
  have hfl : ∀ c, |c - m| < r → ⌊(c - θ) / (2 * π)⌋ = k - 1 := fun c hc => by
    obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
    rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    push_cast
    constructor <;> linarith
  rw [crossCount, hfl a ha, hfl b hb, sub_self]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [T2Space M] in
/-- Off rectangles about arcs with the two tuples the turning function vanishes. -/
theorem turn_eq_zero_of_arcs (B : F.Bands L) {θp θq θm : Fin g → ℝ} {r : Fin g → ℝ}
    (hrπ : ∀ i, r i ≤ π)
    (hp : ∀ i, |θp i - θm i| < r i) (hq : ∀ i, |θq i - θm i| < r i) {x : M}
    (hx : ∀ i, x ∉ B.openRect i (θm i) (r i)) : B.turn θp θq x = 0 := by
  by_cases hb : ∃ i, x ∈ B.band i
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨p, hps, hp2, rfl⟩ := B.exists_param_Ico i hi (θm i - r i)
    rw [B.turn_param i θp θq hps]
    by_cases he : |p.1| = B.ε i
    · exact bandTurn_edge (B.o i) (θp i) (θq i) p.2 (B.ε_pos i) he
    have hlt : |p.1| < B.ε i := lt_of_le_of_ne (abs_le.2 hps.1) he
    obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, θm i + r i ≤ p.2 + k * (2 * π) ∧
        p.2 + k * (2 * π) ≤ θm i - r i + 2 * π := by
      rcases hp2.1.eq_or_lt with e | e
      · exact ⟨1, by push_cast; linarith [hrπ i], by push_cast; linarith [hrπ i]⟩
      · refine ⟨0, ?_, by push_cast; linarith [hp2.2]⟩
        push_cast
        by_contra h
        exact hx i ⟨p, ⟨abs_lt.1 hlt, e, by linarith⟩, rfl⟩
    simp [bandTurn, crossCount_eq_zero hk₁ hk₂ (hp i) (hq i)]
  · exact B.turn_of_forall_notMem θp θq fun i hi => hb ⟨i, hi⟩

variable [CompactSpace M]

/-- **The lower side.**  Lifts of one field that leave out two tuples lying in short rectangles
of the bands differ off these rectangles by a function of the handlebody without zeros times an
exponential. -/
theorem exists_side_factor (B : F.Bands L)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty) {O : Set M}
    (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level) (hOb : ∀ i, Disjoint O (B.band i))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {η : ℝ} (hη0 : 0 < η) {r : Fin g → ℝ} (hrπ : ∀ i, r i < π) {θp θq θm : Fin g → ℝ}
    (hp : ∀ i, |θp i - θm i| + η ≤ r i) (hq : ∀ i, |θq i - θm i| + η ≤ r i)
    {s t : M → ℂ × ℂ} (hs : ContinuousOn s (F.level \ (O ∪ ⋃ i, B.openRect i (θp i) η)))
    (ht : ContinuousOn t (F.level \ (O ∪ ⋃ i, B.openRect i (θq i) η)))
    (hsp : ∀ x ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θp i) η),
      IsSpinor (L x (w x)) (s x) ∧ s x ≠ 0)
    (htp : ∀ x ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θq i) η),
      IsSpinor (L x (w x)) (t x) ∧ t x ≠ 0)
    (hse : ∀ i, B.HasEdgeTurns i s) (hte : ∀ i, B.HasEdgeTurns i t) :
    ∃ A h : M → ℂ, ContinuousOn A F.below ∧ (∀ x ∈ F.below, A x ≠ 0) ∧
      ContinuousOn h (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i))) ∧
      ∀ x ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)),
        spinorFactor (s x) (t x) = A x * Complex.exp (h x) := by
  cases isEmpty_or_nonempty (Fin g) with
  | inl hg =>
    obtain ⟨A, h, hA, hA0, hh, he⟩ := B.exists_twist_extension hLc hLi hC hne hO hOb hext
      (η := 1) one_pos (by linarith [Real.pi_gt_three]) θp θq
      (by simpa using hs) (by simpa using ht) (by simpa using hsp) (by simpa using htp) hse hte
    exact ⟨A, h, hA, hA0, by simpa using hh, fun x hx => by
      rw [he x (by simpa using hx), B.turn_of_forall_notMem θp θq fun i => isEmptyElim i]
      simp⟩
  | inr hg =>
    obtain ⟨i₀⟩ := hg
    have hηπ : η < π := by linarith [hp i₀, hrπ i₀, abs_nonneg (θp i₀ - θm i₀)]
    obtain ⟨A, h, hA, hA0, hh, he⟩ := B.exists_twist_extension hLc hLi hC hne hO hOb hext hη0 hηπ
      θp θq hs ht hsp htp hse hte
    have hsub : ∀ i, B.openRect i (θp i) η ∪ B.openRect i (θq i) η ⊆ B.openRect i (θm i) (r i) :=
      fun i => union_subset
        (image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
          (by linarith [hp i, neg_abs_le (θp i - θm i)])
              (by linarith [hp i, le_abs_self (θp i - θm i)]))))
        (image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
          (by linarith [hq i, neg_abs_le (θq i - θm i)])
              (by linarith [hq i, le_abs_self (θq i - θm i)]))))
    have hP : F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) ⊆
        F.level \ (O ∪ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)) :=
      sdiff_subset_sdiff_right (union_subset_union_right _ (iUnion_mono hsub))
    refine ⟨A, h, hA, hA0, hh.mono hP, fun x hx => ?_⟩
    rw [he x (hP hx), turn_eq_zero_of_arcs B (fun i => (hrπ i).le) (fun i => by linarith [hp i])
      (fun i => by linarith [hq i]) fun i hi => hx.2 (Or.inr (mem_iUnion.2 ⟨i, hi⟩))]
    simp

end FloerTheory.NegativeDefinite

end
