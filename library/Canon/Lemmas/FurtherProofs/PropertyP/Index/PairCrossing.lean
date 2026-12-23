/-
The spectral flow when two negative terms change their signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.LineCrossing

/-!
# The flow for two terms

Let `K 0` and `K 1` be symmetric terms which are not positive, such that the operator with
combinations of both has no kernel.  If on the kernel of the operator, of dimension at least two,
each term has rank at most one, then the flow from the sum of the terms to the sum with some signs
changed is the number of these signs.

## Main results

* `FurtherProofs.PropertyP.boundedFlow_eq_card`
-/

open Set Module
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {K L : 𝓗 →L[ℝ] 𝓗}

/-- The flow when one of two terms changes its sign. -/
theorem boundedFlow_eq_one_of_rank (hT : CompactResolvent j T) (hL : L ∈ symmOps 𝓗)
    (hK : K ∈ symmOps 𝓗) (hK0 : ∀ v, ⟪K v, v⟫ ≤ 0)
    (hinj : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Function.Injective (perturbed j T (t • K + L)))
    (hker : ∀ a, perturbed j T L a = 0 → L (j a) = 0)
    (hr : ∀ a a', T a = 0 → T a' = 0 → ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ K (j (r • a + r' • a')) = 0)
    (hr' : ∀ a a', T a = 0 → T a' = 0 → ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ L (j (r • a + r' • a')) = 0)
    (h2 : 2 ≤ finrank ℝ T.ker) : boundedFlow j T (K + L) (-K + L) = 1 := by
  have hT0 : ∀ {a}, perturbed j T L a = 0 → T a = 0 := fun {a} h => by
    have h1 := h
    rwa [perturbed_apply, hker a h, add_zero] at h1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h2
  obtain ⟨s, s', hs, hp⟩ := hr' (v 0) (v 1) (v 0).2 (v 1).2
  set p : T.ker := s • v 0 + s' • v 1
  have hp0 : (p : X) ≠ 0 := fun h => by
    have h1 := Fintype.linearIndependent_iff.1 hv ![s, s'] (by simpa using Subtype.ext h)
    exact hs.elim (· (h1 0)) (· (h1 1))
  have hpL : perturbed j T L p = 0 := (congrArg₂ (· + ·) p.2 hp).trans (add_zero 0)
  have h := boundedFlow_eq_one (K := -K) hT hL (neg_one_smul ℝ K ▸ smul_mem_symmOps hK (-1))
    (fun v => by
      rw [_root_.neg_apply, inner_neg_left]
      exact neg_nonneg.2 (hK0 v))
    (fun t ht h0 => by
      have h1 := hinj (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (neg_ne_zero.2 h0)
      rwa [neg_smul, ← smul_neg, add_comm] at h1) hpL hp0 fun b hb => ?_
  · rwa [sub_neg_eq_add, add_comm, add_comm L] at h
  · obtain ⟨r, r', h1, h2⟩ := hr b _ (hT0 hb) (hT0 hpL)
    have h3 : r • b + r' • (p : X) = 0 := by
      refine (injective_iff_map_eq_zero _).1 (hinj 1 (by norm_num) one_ne_zero) _ ?_
      rw [one_smul, perturbed_apply, _root_.add_apply, h2, zero_add, ← perturbed_apply, map_add,
        map_smul, map_smul, hb, hpL, smul_zero, smul_zero, add_zero]
    have h4 : r ≠ 0 := fun h4 => by
      rw [h4, zero_smul, zero_add] at h3
      exact (smul_ne_zero (h1.resolve_left (not_not.2 h4)) hp0) h3
    exact ⟨-(r⁻¹ * r'), by
      rw [neg_smul, mul_smul, eq_neg_iff_add_eq_zero, ← smul_eq_zero_iff_right h4, smul_add,
        smul_inv_smul₀ h4, h3]⟩

/-- **The flow for two terms.** -/
theorem boundedFlow_eq_card {K : Fin 2 → 𝓗 →L[ℝ] 𝓗} (hT : CompactResolvent j T)
    (hK : ∀ m, K m ∈ symmOps 𝓗) (hK0 : ∀ m v, ⟪K m v, v⟫ ≤ 0)
    (hinj : ∀ c : Fin 2 → ℝ, (∀ m, c m ≠ 0) → (∀ m, |c m| ≤ 1) →
      Function.Injective (perturbed j T (∑ m, c m • K m)))
    (hker : ∀ m (c : ℝ) a, c ≠ 0 → perturbed j T (c • K m) a = 0 → K m (j a) = 0)
    (hr : ∀ m a a', T a = 0 → T a' = 0 → ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧
      K m (j (r • a + r' • a')) = 0) (h2 : 2 ≤ finrank ℝ T.ker) (c : Fin 2 → ℤˣ) :
    boundedFlow j T (∑ m, K m) (∑ m, ((c m : ℤ) : ℝ) • K m) = Finset.card {m | c m = -1} := by
  have hc : ∀ m, ((c m : ℤ) : ℝ) ≠ 0 ∧ |((c m : ℤ) : ℝ)| ≤ 1 := fun m => by
    rcases Int.units_eq_one_or (c m) with h | h <;> simp [h]
  have key : ∀ m (s : ℝ), s ≠ 0 → |s| ≤ 1 → boundedFlow j T (K m + s • K (m + 1))
      (((c m : ℤ) : ℝ) • K m + s • K (m + 1)) = if c m = -1 then 1 else 0 := fun m s h0 h1 => by
    have hs := smul_mem_symmOps (hK (m + 1)) s
    rcases Int.units_eq_one_or (c m) with h | h
    · rw [h, if_neg (by decide), Units.val_one, Int.cast_one, one_smul]
      exact boundedFlow_self hT (add_mem_symmOps (hK m) hs)
    · rw [h, if_pos rfl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
      refine boundedFlow_eq_one_of_rank hT hs (hK m) (hK0 m) (fun t ht ht0 => ?_)
        (fun b hb => ?_) (hr m) (fun b b' hb hb' => ?_) h2
      · have h2 := hinj (fun i => if i = m then t else s) (fun i => by split_ifs <;> assumption)
          fun i => by
            split_ifs
            exacts [abs_le.2 ht, h1]
        fin_cases m
        · simpa [Fin.sum_univ_two] using h2
        · simpa [Fin.sum_univ_two, add_comm] using h2
      · rw [_root_.smul_apply, hker (m + 1) s b h0 hb, smul_zero]
      · obtain ⟨r, r', h2, h3⟩ := hr (m + 1) b b' hb hb'
        exact ⟨r, r', h2, by rw [_root_.smul_apply, h3, smul_zero]⟩
  have h0 := key 0 1 one_ne_zero (by simp)
  have h1 := key 1 _ (hc 0).1 (hc 0).2
  have hs := fun m => smul_mem_symmOps (hK m) ((c m : ℤ) : ℝ)
  rw [Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Nat.cast_add,
    ← boundedFlow_add hT (add_mem_symmOps (hK 0) (hK 1)) (add_mem_symmOps (hs 0) (hK 1))
      (add_mem_symmOps (hs 0) (hs 1))]
  rw [one_smul] at h0
  rw [add_comm (K 1), add_comm (((c 1 : ℤ) : ℝ) • K 1)] at h1
  exact (congrArg₂ (· + ·) h0 h1).trans (by push_cast; rfl)

end FurtherProofs.PropertyP
