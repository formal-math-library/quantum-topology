import Canon.Lemmas.GarsideBaxter.Baxter.LCharacterRing

/-!
# Sums of ℓ-characters over the ℓ-weights of each weight

The map `ϖ` sums a function of `ℰ_ℓ` over the finitely many ℓ-weights of each weight; it turns the
product of `ℰ_ℓ` into that of formal sums of weights.

## Main statements

* `GarsideBaxter.Baxter.finsum_weight_lCharacterMul`
-/

open QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (lCharacterMul lCharacterGroup)

namespace GarsideBaxter.Baxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Summing over the ℓ-weights of each weight carries the product of `ℰ_ℓ` to that of
formal sums of weights. -/
theorem finsum_weight_lCharacterMul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {c d : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ lCharacterGroup C q)
    (hd : d ∈ lCharacterGroup C q) (ω : I → ℂˣ) :
    ∑ᶠ Φ ∈ {Φ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)},
      lCharacterMul c d Φ =
      ∑ᶠ μ : I → ℂˣ,
        (∑ᶠ Ψ ∈ {Ψ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Ψ i) = (μ i : ℂ)}, c Ψ) *
          ∑ᶠ Λ ∈ {Λ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Λ i) = ((μ⁻¹ * ω) i : ℂ)},
            d Λ := by
  set fib : (I → ℂˣ) → Set (I → PowerSeries ℂ) := fun ω =>
    {Ψ | ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)}
  change ∑ᶠ Φ ∈ fib ω, lCharacterMul c d Φ =
    ∑ᶠ μ : I → ℂˣ, (∑ᶠ Ψ ∈ fib μ, c Ψ) * ∑ᶠ Λ ∈ fib (μ⁻¹ * ω), d Λ
  have hfib : ∀ μ Ψ, Ψ ∈ fib μ ↔ ∀ i, PowerSeries.constantCoeff (Ψ i) = (μ i : ℂ) :=
    fun _ _ => Iff.rfl
  classical
  set A := (finite_fst_of_weight hC hq hc hd ω).toFinset
  set B := (finite_fst_of_weight hC hq hd hc ω).toFinset
  have key : ∀ {Ψ Λ}, c Ψ ≠ 0 → d Λ ≠ 0 → Ψ * Λ ∈ fib ω → Ψ ∈ A ∧ Λ ∈ B := by
    intro Ψ Λ hΨ hΛ h
    exact ⟨(Set.Finite.mem_toFinset _).2 ⟨hΨ, Λ, hΛ, h⟩,
      (Set.Finite.mem_toFinset _).2 ⟨hΛ, Ψ, hΨ, by rw [mul_comm]; exact h⟩⟩
  let w : (I → PowerSeries ℂ) → I → ℂˣ := fun Ψ i =>
    if h : PowerSeries.constantCoeff (Ψ i) = 0 then 1 else Units.mk0 _ h
  have hw : ∀ {Ψ}, (c Ψ ≠ 0 ∨ d Ψ ≠ 0) → ∀ μ, Ψ ∈ fib μ ↔ w Ψ = μ := by
    intro Ψ hΨ μ
    have h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0 := fun i =>
      hΨ.elim (fun h => (hc.1 Ψ h i).1) fun h => (hd.1 Ψ h i).1
    simp [hfib, w, h0, funext_iff, ← Units.val_inj]
  have hA : ∀ {Ψ}, Ψ ∈ A → c Ψ ≠ 0 := fun h => ((Set.Finite.mem_toFinset _).1 h).1
  have hB : ∀ {Λ}, Λ ∈ B → d Λ ≠ 0 := fun h => ((Set.Finite.mem_toFinset _).1 h).1
  set T := (A ×ˢ B).filter fun p => w p.1 * w p.2 = ω
  have hT : ∀ {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ)},
      p ∈ T ↔ c p.1 ≠ 0 ∧ d p.2 ≠ 0 ∧ p.1 * p.2 ∈ fib ω := by
    rintro ⟨Ψ, Λ⟩
    have hmul : c Ψ ≠ 0 → d Λ ≠ 0 → (Ψ * Λ ∈ fib ω ↔ w Ψ * w Λ = ω) := by
      intro hΨ hΛ
      have h1 := (hw (Or.inl hΨ) _).2 rfl
      have h2 := (hw (Or.inr hΛ) _).2 rfl
      simp only [funext_iff, hfib, Pi.mul_apply, map_mul, h1 _, h2 _,
        ← Units.val_inj, Units.val_mul]
    simp only [T, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨h1, h2⟩, h⟩ => ⟨hA h1, hB h2, (hmul (hA h1) (hB h2)).2 h⟩,
      fun ⟨h1, h2, h⟩ => ⟨key h1 h2 h, (hmul h1 h2).1 h⟩⟩
  have hmulΦ : ∀ Φ ∈ fib ω, lCharacterMul c d Φ =
      ∑ p ∈ T, if p.1 * p.2 = Φ then c p.1 * d p.2 else 0 := fun Φ hΦ => by
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨h, hp⟩ := hp
    exact Finset.mem_coe.2 (hT.2 ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp, h ▸ hΦ⟩)
  have hμ : ∀ μ, (∑ᶠ Ψ ∈ fib μ, c Ψ) * ∑ᶠ Λ ∈ fib (μ⁻¹ * ω), d Λ =
      ∑ p ∈ T.filter (fun p => w p.1 = μ), c p.1 * d p.2 := fun μ => by
    have hfc := hc.2.2 μ
    have hfd := hd.2.2 (μ⁻¹ * ω)
    rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := hfc.toFinset)
        (by ext Ψ; simp [hfib, and_comm]),
      finsum_mem_eq_sum_of_inter_support_eq _ (t := hfd.toFinset)
        (by ext Λ; simp [hfib, and_comm]),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨Ψ, Λ⟩
    simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      hT]
    refine ⟨fun ⟨⟨h1, h1'⟩, h2, h2'⟩ => ⟨⟨h1, h2, fun i => ?_⟩, (hw (Or.inl h1) μ).1 h1'⟩,
      fun ⟨⟨h1, h2, h⟩, he⟩ => ⟨⟨h1, (hw (Or.inl h1) μ).2 he⟩, h2, fun i => ?_⟩⟩
    · rw [Pi.mul_apply, map_mul, h1', h2', ← Units.val_mul, Pi.mul_apply, Pi.inv_apply,
        mul_inv_cancel_left]
    · have h' := h i
      rw [Pi.mul_apply, map_mul, (hw (Or.inl h1) μ).2 he i] at h'
      rw [Pi.mul_apply, Units.val_mul, ← h', ← mul_assoc, Pi.inv_apply, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
  simp only [hμ]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image fun p => w p.1) fun μ hμ' => ?_,
    Finset.sum_fiberwise_of_maps_to fun p hp => Finset.mem_image_of_mem _ hp,
    finsum_mem_congr rfl hmulΦ,
    finsum_mem_eq_sum_of_subset _ (t := T.image fun p => p.1 * p.2) ?_ ?_, Finset.sum_comm]
  · exact Finset.sum_congr rfl fun p hp => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hp)]
  · rintro Φ ⟨-, hΦ⟩
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΦ
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, by_contra fun h => hne (if_neg h)⟩)
  · intro Φ hΦ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΦ)
    exact (hT.1 hp).2.2
  · obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ'
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, (Finset.mem_filter.1 hp).1,
      (Finset.mem_filter.1 hp).2⟩)

end GarsideBaxter.Baxter
