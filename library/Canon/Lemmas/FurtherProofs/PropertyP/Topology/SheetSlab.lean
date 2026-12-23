/-
A part of a collar that a fibre does not separate.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Ladder

/-!
# Slabs

Let a map `G` turn often in a part of a collar.  In the band of the crossing map its fibre over `1`
goes up from each sheet to the next one, so it does not separate this part.

## Main results

* `FurtherProofs.PropertyP.IsCrossing.isPreconnected_ne_one`
* `FurtherProofs.PropertyP.IsCollar.exists_slab`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {g b : S → ℂ}

/-- **The complement of a ladder** is connected when it is higher than two sheets. -/
theorem IsCrossing.isPreconnected_ne_one (hg : IsCrossing g b) {A B : ℝ}
    (hAB : A + 4 * Real.pi ≤ B) :
    IsPreconnected {p : S × ℝ | p.2 ∈ Ioo A B ∧ g p.1 * exp (p.2 * I) ≠ 1} := by
  have hπ := Real.pi_pos
  obtain ⟨s₀, hs₀⟩ := hg.isConnected.nonempty
  have hne : ∀ {ψ : ℝ}, ψ ∈ Ioo 0 (2 * Real.pi) → exp (ψ * I) ≠ 1 := fun {ψ} hψ h => by
    have h1 := congrArg re h
    rw [exp_ofReal_mul_I_re, one_re,
      Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hψ.1]) hψ.2] at h1
    exact hψ.1.ne' h1
  -- a line between two sheets
  obtain ⟨k, hkA, hkB⟩ : ∃ k : ℤ, A ≤ k * (2 * Real.pi) ∧ (k + 1) * (2 * Real.pi) ≤ B := by
    refine ⟨⌈A / (2 * Real.pi)⌉, (div_le_iff₀ (by positivity)).1 (Int.le_ceil _), ?_⟩
    have h1 := Int.ceil_lt_add_one (A / (2 * Real.pi))
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h1
    linarith
  have hk : ∀ x : ℝ, exp ((k * (2 * Real.pi) + x : ℝ) * I) = exp (x * I) := fun x => by
    rw [ofReal_add, add_mul, exp_add, exp_eq_one_iff.2 ⟨k, by push_cast; ring⟩, one_mul]
  let l : ℝ → S × ℝ := fun x => (s₀, k * (2 * Real.pi) + x)
  have hl : IsPreconnected (l '' Ioo 0 (2 * Real.pi)) :=
    isPreconnected_Ioo.image _ (by fun_prop)
  refine isPreconnected_of_forall (l Real.pi) fun ⟨s, x⟩ hx => ?_
  -- the sheets through the other point
  obtain ⟨ψ, hψ, hψx⟩ : ∃ ψ ∈ Ioo 0 (2 * Real.pi), g s * exp (x * I) = exp (ψ * I) := by
    set z : ℂ := g s * exp (x * I) with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, norm_mul, norm_exp_ofReal_mul_I, hg.norm_eq_one, one_mul]
    have h1 := norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg, hz1, ofReal_one, one_mul] at h1
    have h2 : arg (-z) ≠ Real.pi := fun h => hx.2 <| by
      rw [h, exp_pi_mul_I] at h1
      exact (neg_injective h1).symm
    refine ⟨arg (-z) + Real.pi, ⟨by linarith [neg_pi_lt_arg (-z)], by
      linarith [(arg_le_pi (-z)).lt_of_ne h2]⟩, ?_⟩
    rw [ofReal_add, add_mul, exp_add, h1, exp_pi_mul_I, neg_mul_neg, mul_one]
  let q : S × ℝ → S × ℝ := fun p => (p.1, p.2 + ψ)
  have hq : IsPreconnected (q '' ladder g (A - ψ) (B - ψ)) :=
    (hg.isConnected_ladder (by linarith)).isPreconnected.image _ (by fun_prop)
  have hqs : ∀ y, q (y.1, y.2 - ψ) = y := fun y => Prod.ext rfl (sub_add_cancel _ _)
  refine ⟨l '' Ioo 0 (2 * Real.pi) ∪ q '' ladder g (A - ψ) (B - ψ), ?_,
    Or.inl ⟨_, ⟨hπ, by linarith⟩, rfl⟩, Or.inr ⟨_, ⟨⟨?_, ?_⟩, ?_⟩, hqs _⟩,
    hl.union (l ψ) ⟨ψ, hψ, rfl⟩ ⟨_, ⟨⟨?_, ?_⟩, ?_⟩, hqs _⟩ hq⟩
  · rintro y (⟨x', hx', rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ?_⟩
      simp only [l]
      rw [hk, show g s₀ = 1 from hs₀, one_mul]
      exact hne hx'
    · refine ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ?_⟩
      simp only [q]
      rw [ofReal_add, add_mul, exp_add, ← mul_assoc, hy.2, one_mul]
      exact hne hψ
  · linarith [hx.1.1]
  · linarith [hx.1.2]
  · simp only
    rw [ofReal_sub, sub_mul, exp_sub, ← mul_div_assoc, hψx, div_self (exp_ne_zero _)]
  · simp only [l]
    linarith [hψ.1]
  · simp only [l]
    linarith [hψ.2]
  · simp only [l]
    rw [add_sub_cancel_right, ← add_zero ((k : ℝ) * (2 * Real.pi)), hk, ofReal_zero, zero_mul,
      exp_zero, mul_one]
    exact hs₀

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {F : N → ℂ} {c : S × ℝ → N} {ρ : ℝ}

/-- **A slab in a collar** which is still connected without the fibre of `G`. -/
theorem IsCollar.exists_slab (hc : IsCollar F c ρ) (hg : IsCrossing g b) {τ η : ℝ} (hη : 0 < η)
    (hτ : -ρ < τ - η ∧ τ + η < ρ) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ {κ : ℂ} {G : N → ℂ}, ‖κ‖ = 1 →
      (∀ s, ∀ t ∈ Ioo (τ - η) (τ + η), G (c (s, t)) = g s * (κ * exp (n * t * I))) →
      ∃ O : Set N, IsOpen O ∧ O ⊆ c '' (univ ×ˢ Ioo (τ - η) (τ + η)) ∧
        (O ∩ {x | G x = 1}).Nonempty ∧ IsPreconnected (O \ {x | G x = 1}) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * Real.pi / (2 * η))
  refine ⟨K, fun n hn κ G hκ hG => ?_⟩
  have hπ := Real.pi_pos
  have hn' : 4 * Real.pi < n * (2 * η) :=
    (div_lt_iff₀ (by linarith)).1 (hK.trans_le (by exact_mod_cast hn))
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (lt_trans (by positivity) hn') (by linarith)
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, κ = exp (θ * I) := ⟨arg κ, by
    have := norm_mul_exp_arg_mul_I κ
    rwa [hκ, ofReal_one, one_mul, eq_comm] at this⟩
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  -- the angle of the second factor instead of the height
  let A : ℝ := n * (τ - η) + θ
  let B : ℝ := n * (τ + η) + θ
  have hAB : A + 4 * Real.pi < B := by
    simp only [A, B]
    linarith
  let q : S × ℝ → N := fun p => c (p.1, (p.2 - θ) / n)
  have hq : Continuous q := hc.contMDiff.continuous.comp (by fun_prop)
  have hmem : ∀ {x}, x ∈ Ioo A B ↔ (x - θ) / n ∈ Ioo (τ - η) (τ + η) := fun {x} => by
    rw [mem_Ioo, mem_Ioo, lt_div_iff₀' hn0, div_lt_iff₀' hn0, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  have hGq : ∀ p : S × ℝ, p.2 ∈ Ioo A B → G (q p) = g p.1 * exp (p.2 * I) := fun p hp => by
    rw [hG p.1 _ (hmem.1 hp), ← exp_add]
    congr 2
    push_cast
    field_simp
    ring
  refine ⟨c '' (univ ×ˢ Ioo (τ - η) (τ + η)), isOpen_iff_mem_nhds.2 ?_, subset_rfl, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c
        (univ ×ˢ Ioo (τ - η) (τ + η)) := fun p =>
      hc.isLocalDiffeomorphAt p.1.1 p.1.2 ⟨hτ.1.trans p.2.2.1, p.2.2.2.trans hτ.2⟩
    rw [← h1.isLocalHomeomorphOn.map_nhds_eq hp]
    exact Filter.image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)
  · obtain ⟨p, hp⟩ := (hg.isConnected_ladder (by linarith : A + 2 * Real.pi < B)).nonempty
    exact ⟨q p, ⟨_, ⟨mem_univ _, hmem.1 hp.1⟩, rfl⟩, (hGq p hp.1).trans hp.2⟩
  · convert (hg.isPreconnected_ne_one hAB.le).image q hq.continuousOn using 1
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      have h1 : q (p.1, n * p.2 + θ) = c p := by simp [q, hn0.ne']
      have h2 : n * p.2 + θ ∈ Ioo A B := hmem.2 (by simpa [hn0.ne'] using hp.2)
      exact ⟨_, ⟨h2, fun h => hx (h1 ▸ (hGq _ h2).trans h)⟩, h1⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, ⟨mem_univ _, hmem.1 hp.1⟩, rfl⟩, fun h => hp.2 ((hGq p hp.1).symm.trans h)⟩

end FurtherProofs.PropertyP
