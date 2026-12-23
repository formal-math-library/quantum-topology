/-
Gradient lines with more conditions than their energy allows.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Conditions

/-!
# Gradient lines with too many conditions

Let the perturbed Chern-Simons function have at most two critical classes, and let the degrees of
the twisted gauge transformations be multiples of four.  A gradient line which is at `m` times far
from the critical connections, up to `k` exceptions, has about the energy of `2 (m - k)` instantons.
This is more than `m - 4 k` instantons and a constant, if `m` is large.

## Main results

* `FurtherProofs.PropertyP.IsQuietNear.exists_lt_energy`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {κ : Type*} {x : κ → Form M}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  [CompactSpace M] [T2Space M]

/-- **Too many conditions**: for large `m` a gradient line which is far from the at most two
critical classes at `m` times, with `k` exceptions, has more energy than `m - 4 k` instantons and a
constant. -/
theorem IsQuietNear.exists_lt_energy [Fintype κ] (hQ : IsQuietNear P π q x)
    (hx : ∀ k, x k ∈ criticalSet P π) (hκ : Fintype.card κ ≤ 2)
    (hd : ∀ u ∈ PropertyP.gaugeGroup (𝓡 3) (M := M) q, ∃ k : ℤ, gaugeDegree e u = 4 * k) {δ : ℝ}
    (hδ : 0 < δ) (K : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ L > 0, ∀ (A : ℝ → Form M) (a b : ℝ) (T : ℕ → ℝ) (J : Finset ℕ) (k : ℕ),
      IsSmoothPath A → (∀ t, PropertyP.IsConnection (𝓡 3) q (A t)) →
      (∀ s ∈ Icc a b, formVelocity A s = vectorField P π (A s)) →
      (∀ i < m, a + L ≤ T i ∧ T i + L ≤ b) → (∀ i j, i < j → j < m → T i + L ≤ T j) →
      (∀ i ∈ J, i < m ∧ ¬ IsNearClass e q x δ (A (T i))) → m ≤ J.card + k →
      2 * Real.pi ^ 2 * (m - 4 * k) + K <
        ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) := by
  have hπ : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|K| + 4 * Real.pi ^ 2)
  refine ⟨m₀, fun m hm => ?_⟩
  have hm' : |K| + 4 * Real.pi ^ 2 < m := hm₀.trans_le (by exact_mod_cast hm)
  obtain ⟨L, hL, h⟩ := hQ.exists_mul_div_card_le_energy hx (d := 4) hd hδ one_pos
    (2 * Real.pi ^ 2 * m + K)
  refine ⟨L, hL, fun A a b T J k hA hA' hflow hab hT hJ hcard => ?_⟩
  have hK := le_abs_self K
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hnn : ∀ s, 0 ≤ l2Inner e (formVelocity A s) (formVelocity A s) := fun s =>
    l2Inner_self_nonneg _
  rcases J.eq_empty_or_nonempty with rfl | hne
  · have h1 : (m : ℝ) ≤ k := by exact_mod_cast (by simpa using hcard)
    refine lt_of_lt_of_le ?_ (integral_nonneg hnn)
    nlinarith
  by_contra! hcon
  set n := J.card with hn
  have hn0 : 0 < n := hne.card_pos
  let σ : ℕ → ℕ := fun i => if hi : i < n then J.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have hσ : ∀ i < n, σ i ∈ J := fun i hi => by
    simp only [σ, dif_pos hi]
    exact J.orderEmbOfFin_mem rfl _
  have hσ' : ∀ i, i + 1 < n → σ i < σ (i + 1) := fun i hi => by
    simp only [σ, dif_pos hi, dif_pos (i.lt_succ_self.trans hi)]
    exact (J.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 i.lt_succ_self)
  let c : ℕ → ℝ := fun i => i.casesOn (T (σ 0) - L) fun i => T (σ i)
  have hTσ : ∀ i < n, a + L ≤ T (σ i) ∧ T (σ i) + L ≤ b := fun i hi => hab _ (hJ _ (hσ i hi)).1
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hc0 : a ≤ c 0 := by linarith [(hTσ 0 hn0).1, show c 0 = T (σ 0) - L from rfl]
  have hcn : c n + L ≤ b := by
    rw [hn']
    exact (hTσ n' (by omega)).2
  have hsub : Icc (c 0) (c n + L) ⊆ Icc a b := Icc_subset_Icc hc0 hcn
  have hle : ∫ s in Icc (c 0) (c n + L), l2Inner e (formVelocity A s) (formVelocity A s) ≤
      ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) :=
    setIntegral_mono_set (continuous_energy e hA).integrableOn_Icc (.of_forall hnn) hsub.eventuallyLE
  have hcT : ∀ i < n, c i + L ≤ T (σ i) := fun i hi => by
    rcases i with _ | i
    · exact (sub_add_cancel _ _).le
    · exact hT _ _ (hσ' i hi) (hJ _ (hσ _ hi)).1
  obtain ⟨hκ0, h1⟩ := h A n c (fun i => T (σ i)) hA hA' (fun s hs => hflow s (hsub hs))
    (fun i hi => ⟨hcT i hi, le_rfl, (hJ _ (hσ i hi)).2⟩) (hle.trans (hcon.trans (by nlinarith)))
  have h2 : ((n : ℝ) - 1) / 2 ≤ (n / Fintype.card κ : ℕ) := by
    have h3 : n / 2 ≤ n / Fintype.card κ := Nat.div_le_div_left hκ Fintype.card_pos
    have h4 : n ≤ 2 * (n / 2) + 1 := by omega
    have h5 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast h4
    have h6 : ((n / 2 : ℕ) : ℝ) ≤ (n / Fintype.card κ : ℕ) := by exact_mod_cast h3
    linarith
  have h3 : (m : ℝ) ≤ n + k := by exact_mod_cast hcard
  have h4 : (2 * Real.pi ^ 2 * (4 : ℕ) - 1) * (((m : ℝ) - k - 1) / 2) ≤
      2 * Real.pi ^ 2 * (m - 4 * k) + K := by
    refine le_trans ?_ ((h1.trans hle).trans hcon)
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  push_cast at h4
  nlinarith

end FurtherProofs.PropertyP
