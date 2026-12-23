/-
The energy of gradient lines of the perturbed Chern-Simons function which are often far from the
critical connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Blocks

/-!
# Gradient lines with many conditions

A gradient line which is at `n` times far from the critical connections has to leave them `n` times.
In the long intervals between these times it has little energy at some time, and is near a critical
connection there.  So its energy is large if there are few classes.

## Main definitions

* `FurtherProofs.PropertyP.IsNearClass`: a connection near one of finitely many classes.
* `FurtherProofs.PropertyP.IsQuietNear`: slow gradient lines are near these classes.

## Main results

* `FurtherProofs.PropertyP.IsQuietNear.exists_mul_div_card_le_energy`: the energy of gradient
  lines which are often far from these classes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {κ : Type*} {x : κ → Form M}

/-- The connection `A` is, up to the distance `δ` and twisted gauge transformations, one of the
connections `x`. -/
def IsNearClass (e : OrientedFrame o) (q : G → ℍ[ℝ]) (x : κ → Form M) (δ : ℝ) (A : Form M) : Prop :=
  ∃ k, ∃ w ∈ PropertyP.gaugeGroup (𝓡 3) q, ∀ a y,
    ‖InstantonFloer.Closed.gaugeTransform e w A a y - x k a y‖ ≤ δ

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- A gradient line is slow and near one of the connections `x` at the times in the middle of
intervals on which it has little energy. -/
def IsQuietNear (P : PerturbationFamily e) (π : P.Element) (q : G → ℍ[ℝ]) (x : κ → Form M) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, PropertyP.IsConnection (𝓡 3) q (A t)) → ∀ t,
    (∀ s ∈ Icc (t - 1) (t + 1), formVelocity A s = vectorField P π (A s)) →
    ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε →
    (∀ a y, ‖vectorField P π (A t) a y‖ ≤ δ) ∧ IsNearClass e q x δ (A t)

variable [CompactSpace M] [T2Space M]

/-- Among many intervals there is one with little energy. -/
theorem exists_integral_le_of_mul_le {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t)) {c ε E : ℝ} {m : ℕ} (hm : 0 < m)
    (hE : E ≤ m * ε)
    (hflow : ∀ s ∈ Icc c (c + 2 * m), formVelocity A s = vectorField P π (A s))
    (h : ∫ s in Icc c (c + 2 * m), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E) :
    ∃ t ∈ Icc (c + 1) (c + 2 * m - 1),
      ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε := by
  by_contra! hcon
  set v : ℕ → ℝ := fun j => 2 * Real.pi ^ 2 * perturbedChernSimons P π (A (c + 2 * j)) with hv
  have hen : ∀ i j : ℕ, i ≤ j → j ≤ m → ∫ s in Icc (c + 2 * i) (c + 2 * j),
      l2Inner e (formVelocity A s) (formVelocity A s) = v i - v j := fun i j hij hj => by
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [integral_Icc_energy hA hA' (by linarith) fun s hs => hflow s ⟨by linarith [hs.1],
      by linarith [hs.2]⟩]
    ring
  have h1 : ∀ j ∈ Finset.range m, ε < v j - v (j + 1) := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 := hcon (c + 2 * j + 1) ⟨by linarith, by linarith⟩
    rw [← hen j (j + 1) j.le_succ (Finset.mem_range.1 hj)]
    rw [show c + 2 * (j : ℝ) + 1 - 1 = c + 2 * j by ring,
      show c + 2 * (j : ℝ) + 1 + 1 = c + 2 * (j + 1 : ℕ) by push_cast; ring] at h2
    exact h2
  have h2 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hm.ne') h1
  rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← hen 0 m m.zero_le le_rfl] at h2
  simp only [Nat.cast_zero, mul_zero, add_zero] at h2
  linarith

namespace IsQuietNear

/-- **Gradient lines which are often far from the critical connections have much energy.**  The
degrees of the twisted gauge transformations are multiples of `d`, and the conditions at the times
`T i` are separated by the intervals from `c i` to `c i + L`. -/
theorem exists_mul_div_card_le_energy [Fintype κ] (hQ : IsQuietNear P π q x)
    (hx : ∀ k, x k ∈ criticalSet P π) {d : ℕ} (hd : ∀ u ∈ PropertyP.gaugeGroup (𝓡 3) (M := M) q,
      ∃ k : ℤ, gaugeDegree e u = d * k) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (E : ℝ) :
    ∃ L > 0, ∀ (A : ℝ → Form M) (n : ℕ) (c T : ℕ → ℝ), IsSmoothPath A →
      (∀ t, PropertyP.IsConnection (𝓡 3) q (A t)) →
      (∀ s ∈ Icc (c 0) (c n + L), formVelocity A s = vectorField P π (A s)) →
      (∀ i < n, c i + L ≤ T i ∧ T i ≤ c (i + 1) ∧ ¬ IsNearClass e q x δ (A (T i))) →
      ∫ s in Icc (c 0) (c n + L), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
      Nonempty κ ∧ (2 * Real.pi ^ 2 * d - ε) * (n / Fintype.card κ : ℕ) ≤
        ∫ s in Icc (c 0) (c n + L), l2Inner e (formVelocity A s) (formVelocity A s) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hQ δ hδ
  obtain ⟨δ₂, hδ₂, hB⟩ := PropertyP.exists_mul_div_card_le_energy P π hx hd (lt_min hε hε₁)
  obtain ⟨ε₂, hε₂, h₂⟩ := hQ (min δ₂ 1) (lt_min hδ₂ one_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (E / ε₂) 0)
  have hm0 : 0 < m := by exact_mod_cast (le_max_right _ _).trans_lt hm
  have hmE : E ≤ m * ε₂ := ((div_lt_iff₀ hε₂).1 ((le_max_left _ _).trans_lt hm)).le
  refine ⟨2 * m, by positivity, fun A n c T hA hA' hflow hT hE => ?_⟩
  have hA'' : ∀ t, InstantonFloer.Closed.IsConnection (A t) := fun t i =>
    ⟨(hA' t i).1, (hA' t i).2.1⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hc : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => by linarith [ih (by omega), (hT j hj).1, (hT j hj).2.1]
  have hmono : ∀ a b a' b', a' ≤ a → b ≤ b' →
      ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤
        ∫ s in Icc a' b', l2Inner e (formVelocity A s) (formVelocity A s) := fun a b a' b' ha hb =>
    setIntegral_mono_set (continuous_energy e hA).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc ha hb).eventuallyLE
  have hs : ∀ i, ∃ s, i ≤ n → s ∈ Icc (c i + 1) (c i + 2 * m - 1) ∧
      ∫ s in Icc (s - 1) (s + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε₂ := fun i => by
    by_cases hi : i ≤ n
    · obtain ⟨s, hs, hs'⟩ := exists_integral_le_of_mul_le hA hA'' hm0 hmE (c := c i)
        (fun s hs => hflow s ⟨(hc 0 i i.zero_le hi).trans hs.1,
          hs.2.trans (by linarith [hc i n hi le_rfl])⟩)
        ((hmono _ _ _ _ (hc 0 i i.zero_le hi) (by linarith [hc i n hi le_rfl])).trans hE)
      exact ⟨s, fun _ => ⟨hs, hs'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose s hs using hs
  have hnear : ∀ i, i ≤ n → (∀ a y, ‖vectorField P π (A (s i)) a y‖ ≤ min δ₂ 1) ∧
      IsNearClass e q x (min δ₂ 1) (A (s i)) := fun i hi =>
    h₂ A hA hA' (s i) (fun t ht => hflow t
      ⟨by linarith [(hs i hi).1.1, hc 0 i i.zero_le hi, ht.1],
        by linarith [(hs i hi).1.2, hc i n hi le_rfl, ht.2]⟩) (hs i hi).2
  have hσ : ∀ i, ∃ (k : κ) (w : M → ℍ[ℝ]), i ≤ n → w ∈ PropertyP.gaugeGroup (𝓡 3) q ∧ ∀ a y,
      ‖InstantonFloer.Closed.gaugeTransform e w (A (s i)) a y - x k a y‖ ≤ min δ₂ 1 := fun i => by
    obtain ⟨k, -⟩ := (hnear 0 n.zero_le).2
    by_cases hi : i ≤ n
    · obtain ⟨k, w, hw, h⟩ := (hnear i hi).2
      exact ⟨k, w, fun _ => ⟨hw, h⟩⟩
    · exact ⟨k, 1, fun h => absurd h hi⟩
  choose σ w hσ using hσ
  have hsT : ∀ i < n, s i ≤ T i - 1 ∧ T i + 1 ≤ s (i + 1) := fun i hi =>
    ⟨by linarith [(hs i hi.le).1.2, (hT i hi).1], by linarith [(hs (i + 1) hi).1.1, (hT i hi).2.1]⟩
  have h3 := hB A n s w σ hA hA''
    (fun t ht => hflow t ⟨by linarith [(hs 0 n.zero_le).1.1, ht.1],
      by linarith [(hs n le_rfl).1.2, ht.2]⟩)
    (fun i hi => by linarith [hsT i hi]) (fun i hi => ?_) (fun i hi => (hσ i hi).1)
    (fun i hi a y => ((hnear i hi).1 a y).trans (min_le_right _ _))
    (fun i hi a y => ((hσ i hi).2 a y).trans (min_le_left _ _))
  · refine ⟨⟨σ 0⟩, le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (h3.trans
      (hmono _ _ _ _ (by linarith [(hs 0 n.zero_le).1.1]) (by linarith [(hs n le_rfl).1.2])))⟩
    linarith [min_le_left ε ε₁]
  · by_contra! hcon
    refine (hT i hi).2.2 (h₁ A hA hA' (T i) (fun t ht => hflow t
      ⟨?_, ?_⟩) ((hmono _ _ _ _ (hsT i hi).1 (hsT i hi).2).trans
        (hcon.le.trans (min_le_right _ _)))).2
    · linarith [(hT i hi).1, hc 0 i i.zero_le hi.le, ht.1]
    · linarith [(hT i hi).2.1, hc (i + 1) n hi le_rfl, ht.2]

end IsQuietNear

end FurtherProofs.PropertyP
