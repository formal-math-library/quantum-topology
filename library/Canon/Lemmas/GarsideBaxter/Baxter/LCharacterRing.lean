import Canon.Lemmas.GarsideBaxter.Baxter.LCharacter
import Canon.Lemmas.GarsideBaxter.Borel.Weights

/-!
# The ring of formal sums of ℓ-weights

For `C` of finite type and `q` not a root of unity each coefficient of a product in
`lCharacterGroup` has finitely many terms, and the product is a commutative monoid law on it.

## Main statements

* `GarsideBaxter.Baxter.finite_pairs`
* `GarsideBaxter.Baxter.lCharacterMul_mem`
* `GarsideBaxter.Baxter.lCharacterMul_assoc`, `GarsideBaxter.Baxter.lCharacterMul_comm`
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lCharacterMul lClass lCharacterGroup rootWeight rootWeight_natCast Below)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The weight of an ℓ-weight of a function in the ring, below one of its tops. -/
theorem exists_weight_below {c : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ lCharacterGroup C q) :
    ∃ S : Finset (I → ℂˣ), ∀ Ψ, c Ψ ≠ 0 → ∃ top ∈ S, ∃ ω, Below C q ω top ∧
      ∀ i, constantCoeff (Ψ i) = (ω i : ℂ) := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hc
  refine ⟨S, fun Ψ hΨ => ?_⟩
  obtain ⟨top, htop, ω, ⟨n, rfl⟩, hω⟩ := hS Ψ hΨ
  exact ⟨top, htop, _,
    ⟨n, by rw [Finset.prod_inv_distrib, rootWeight_natCast, inv_mul_cancel_right]⟩, hω⟩

omit [Fintype I] [DecidableEq I] in
/-- The product of rational ℓ-weights is rational. -/
theorem isRationalLWeight_mul {Ψ Φ : I → PowerSeries ℂ} (hΨ : IsRationalLWeight Ψ)
    (hΦ : IsRationalLWeight Φ) : IsRationalLWeight (Ψ * Φ) := fun i => by
  obtain ⟨h, P, Q, hQ, he⟩ := hΨ i
  obtain ⟨h', P', Q', hQ', he'⟩ := hΦ i
  refine ⟨by simpa using mul_ne_zero h h', P * P', Q * Q',
    by simpa [Polynomial.mul_coeff_zero] using mul_ne_zero hQ hQ', ?_⟩
  rw [Pi.mul_apply, Polynomial.coe_mul, Polynomial.coe_mul, ← he, ← he', mul_mul_mul_comm]

variable {c d : (I → PowerSeries ℂ) → ℤ}

/-- The first factors of the terms of a coefficient of a product, of given weight, are finitely
many. -/
theorem finite_fst_of_weight (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) (ω : I → ℂˣ) :
    {Ψ | c Ψ ≠ 0 ∧ ∃ Λ, d Λ ≠ 0 ∧ ∀ i, constantCoeff ((Ψ * Λ) i) = (ω i : ℂ)}.Finite := by
  obtain ⟨S, hS⟩ := exists_weight_below hc
  obtain ⟨T, hT⟩ := exists_weight_below hd
  refine ((S.finite_toSet.prod T.finite_toSet).biUnion fun st _ =>
    (Borel.finite_setOf_between hC hq (ω * st.2⁻¹) st.1).biUnion fun ω₁ _ => hc.2.2 ω₁).subset ?_
  rintro Ψ ⟨hΨ, Λ, hΛ, hω⟩
  obtain ⟨s, hs, ω₁, hω₁, hΨω⟩ := hS Ψ hΨ
  obtain ⟨t, ht, ω₂, ⟨n, rfl⟩, hΛω⟩ := hT Λ hΛ
  have hprod : ω = ω₁ * ω₂ := funext fun i => Units.ext (by
    rw [← hω i, Pi.mul_apply, map_mul, hΨω, hΛω, Pi.mul_apply, Units.val_mul])
  refine Set.mem_biUnion (x := (s, ω₂ * rootWeight C q fun i => (n i : ℤ))) ⟨hs, ht⟩
    (Set.mem_biUnion (x := ω₁) ⟨⟨n, ?_⟩, hω₁⟩ ⟨hΨ, hΨω⟩)
  rw [hprod, mul_inv_rev, mul_assoc, mul_assoc]
  simp [mul_comm]

/-- **Each coefficient of a product has finitely many terms.** -/
theorem finite_pairs (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) (Φ : I → PowerSeries ℂ) :
    {Ψ | c Ψ ≠ 0 ∧ d (Ψ⁻¹ * Φ) ≠ 0}.Finite := by
  by_cases h : ∀ i, constantCoeff (Φ i) ≠ 0
  · refine (finite_fst_of_weight hC hq hc hd fun i => Units.mk0 _ (h i)).subset ?_
    rintro Ψ ⟨hΨ, hΦ⟩
    refine ⟨hΨ, _, hΦ, fun i => ?_⟩
    rw [← mul_assoc, mul_comm Ψ,
      inv_mul_self_of_constantCoeff_ne_zero fun i => (hc.1 Ψ hΨ i).1, one_mul]
    rfl
  · refine Set.finite_empty.subset fun Ψ ⟨hΨ, hΦ⟩ => h fun i h0 => ?_
    exact (hd.1 _ hΦ i).1 (by simp [h0])

/-- A function supported on products of ℓ-weights of two elements of the ring is in the ring. -/
theorem mem_lCharacterGroup_of_support (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) {f : (I → PowerSeries ℂ) → ℤ}
    (hf : ∀ Φ, f Φ ≠ 0 → ∃ Ψ Λ, c Ψ ≠ 0 ∧ d Λ ≠ 0 ∧ Φ = Ψ * Λ) : f ∈ lCharacterGroup C q := by
  classical
  refine ⟨fun Φ hΦ => ?_, ?_, fun ω => ?_⟩
  · obtain ⟨Ψ, Λ, hΨ, hΛ, rfl⟩ := hf Φ hΦ
    exact isRationalLWeight_mul (hc.1 Ψ hΨ) (hd.1 Λ hΛ)
  · obtain ⟨S, hS⟩ := exists_weight_below hc
    obtain ⟨T, hT⟩ := exists_weight_below hd
    refine ⟨(S ×ˢ T).image fun p => p.1 * p.2, fun Φ hΦ => ?_⟩
    obtain ⟨Ψ, Λ, hΨ, hΛ, rfl⟩ := hf Φ hΦ
    obtain ⟨s, hs, ω₁, hω₁, hΨω⟩ := hS Ψ hΨ
    obtain ⟨t, ht, ω₂, hω₂, hΛω⟩ := hT Λ hΛ
    obtain ⟨n, hn⟩ := hω₁.mul hω₂
    refine ⟨s * t, Finset.mem_image_of_mem (fun p => p.1 * p.2)
      (Finset.mem_product.2 ⟨hs, ht⟩ : (s, t) ∈ S ×ˢ T), ω₁ * ω₂, ⟨n, ?_⟩, fun i => by
        simp [hΨω, hΛω]⟩
    rw [hn, rootWeight_natCast, Finset.prod_inv_distrib, mul_inv_cancel_right]
  · refine ((finite_fst_of_weight hC hq hc hd ω).biUnion fun Ψ _ =>
      (finite_fst_of_weight hC hq hd hc ω).image (Ψ * ·)).subset ?_
    rintro Φ ⟨hΦ, hω⟩
    obtain ⟨Ψ, Λ, hΨ, hΛ, rfl⟩ := hf Φ hΦ
    exact Set.mem_biUnion (x := Ψ) ⟨hΨ, Λ, hΛ, hω⟩
      ⟨Λ, ⟨hΛ, Ψ, hΨ, fun i => by rw [mul_comm Λ]; exact hω i⟩, rfl⟩

/-- **The ring is closed under its product.** -/
theorem lCharacterMul_mem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) :
    lCharacterMul c d ∈ lCharacterGroup C q := by
  refine mem_lCharacterGroup_of_support hC hq hc hd fun Φ hΦ => ?_
  by_contra hne
  push Not at hne
  refine hΦ (finsum_eq_zero_of_forall_eq_zero fun p => ?_)
  split_ifs with hp
  · by_contra h
    exact hne p.1 p.2 (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) hp.symm
  · rfl

omit [DecidableEq I] in
/-- The product is commutative. -/
theorem lCharacterMul_comm (c d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul c d = lCharacterMul d c := by
  classical
  funext Φ
  refine finsum_eq_of_bijective Prod.swap Prod.swap_bijective fun p => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact if_congr (by rw [mul_comm]) (mul_comm _ _) rfl

/-- The product is left commutative on the ring. -/
theorem lCharacterMul_left_comm {e : (I → PowerSeries ℂ) → ℤ} (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q)
    (he : e ∈ lCharacterGroup C q) :
    lCharacterMul c (lCharacterMul d e) = lCharacterMul d (lCharacterMul c e) := by
  classical
  have key : ∀ {a b : (I → PowerSeries ℂ) → ℤ}, a ∈ lCharacterGroup C q → b ∈ lCharacterGroup C q →
      ∀ Φ, {Ψ | a Ψ ≠ 0 ∧ ∃ Θ, b Θ ≠ 0 ∧ e (Θ⁻¹ * (Ψ⁻¹ * Φ)) ≠ 0}.Finite := by
    intro a b ha hb Φ
    refine (finite_pairs hC hq ha (mem_lCharacterGroup_of_support hC hq hb he
      (f := fun X => if ∃ Θ Λ, b Θ ≠ 0 ∧ e Λ ≠ 0 ∧ X = Θ * Λ then 1 else 0)
      fun X hX => of_not_not fun h => hX (if_neg h)) Φ).subset ?_
    rintro Ψ ⟨hΨ, Θ, hΘ, hΛ⟩
    refine ⟨hΨ, ?_⟩
    rw [if_pos ⟨Θ, _, hΘ, hΛ, by rw [← mul_assoc Θ, mul_comm Θ,
      inv_mul_self_of_constantCoeff_ne_zero fun i => (hb.1 Θ hΘ i).1, one_mul]⟩]
    exact one_ne_zero
  have hswap : ∀ Φ Ψ Θ : I → PowerSeries ℂ, Θ⁻¹ * (Ψ⁻¹ * Φ) = Ψ⁻¹ * (Θ⁻¹ * Φ) :=
    fun Φ Ψ Θ => mul_left_comm _ _ _
  funext Φ
  set A := (key hc hd Φ).toFinset
  set B := (key hd hc Φ).toFinset
  have hsum : ∀ {a b : (I → PowerSeries ℂ) → ℤ} (ha : a ∈ lCharacterGroup C q)
      (hb : b ∈ lCharacterGroup C q), lCharacterMul a (lCharacterMul b e) Φ =
        ∑ Ψ ∈ (key ha hb Φ).toFinset, ∑ Θ ∈ (key hb ha Φ).toFinset,
          a Ψ * (b Θ * e (Θ⁻¹ * (Ψ⁻¹ * Φ))) := by
    intro a b ha hb
    rw [lCharacterMul_eq_finsum fun Ψ h i => (ha.1 Ψ h i).1]
    simp only [lCharacterMul_eq_finsum fun Θ h i => (hb.1 Θ h i).1]
    have hterm : ∀ Ψ Θ, a Ψ * (b Θ * e (Θ⁻¹ * (Ψ⁻¹ * Φ))) ≠ 0 →
        Ψ ∈ (key ha hb Φ).toFinset ∧ Θ ∈ (key hb ha Φ).toFinset := fun Ψ Θ h => by
      obtain ⟨hΘ, hΛ⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
      exact ⟨(Set.Finite.mem_toFinset _).2 ⟨left_ne_zero_of_mul h, Θ, hΘ, hΛ⟩,
        (Set.Finite.mem_toFinset _).2 ⟨hΘ, Ψ, left_ne_zero_of_mul h, by rwa [hswap] at hΛ⟩⟩
    have hinner : ∀ Ψ, a Ψ * ∑ᶠ Θ, b Θ * e (Θ⁻¹ * (Ψ⁻¹ * Φ)) =
        ∑ Θ ∈ (key hb ha Φ).toFinset, a Ψ * (b Θ * e (Θ⁻¹ * (Ψ⁻¹ * Φ))) := fun Ψ => by
      rcases eq_or_ne (a Ψ) 0 with h | h
      · simp [h]
      · rw [finsum_eq_sum_of_support_subset _ fun Θ hΘ =>
          (hterm Ψ Θ (mul_ne_zero h hΘ)).2, Finset.mul_sum]
    simp only [hinner]
    exact finsum_eq_sum_of_support_subset _ fun Ψ hΨ => by
      obtain ⟨Θ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΨ
      exact (hterm Ψ Θ h).1
  rw [hsum hc hd, hsum hd hc, Finset.sum_comm]
  exact Finset.sum_congr rfl fun Θ _ => Finset.sum_congr rfl fun Ψ _ => by
    rw [hswap]; ring

/-- **The product is associative on the ring.** -/
theorem lCharacterMul_assoc {e : (I → PowerSeries ℂ) → ℤ} (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q)
    (he : e ∈ lCharacterGroup C q) :
    lCharacterMul (lCharacterMul c d) e = lCharacterMul c (lCharacterMul d e) := by
  rw [lCharacterMul_comm, lCharacterMul_left_comm hC hq he hc hd, lCharacterMul_comm e d]

omit [DecidableEq I] in
/-- The class of the trivial ℓ-weight is a unit. -/
theorem lClass_one_mul (c : (I → PowerSeries ℂ) → ℤ) : lCharacterMul (lClass 1) c = c := by
  rw [lCharacterMul_lClass (fun i => by simp)]
  funext Φ
  congr 1
  exact funext fun i => by simp

omit [DecidableEq I] in
/-- The class of a rational ℓ-weight is in the ring. -/
theorem lClass_mem {Ψ : I → PowerSeries ℂ} (hΨ : IsRationalLWeight Ψ) :
    lClass Ψ ∈ lCharacterGroup C q := by
  classical
  have h : ∀ Φ, lClass Ψ Φ ≠ 0 → Φ = Ψ := fun Φ hΦ => by simpa [Borel.lClass] using hΦ
  refine ⟨fun Φ hΦ => h Φ hΦ ▸ hΨ, ⟨{fun i => Units.mk0 _ (hΨ i).1}, fun Φ hΦ => ?_⟩, fun ω =>
    (Set.finite_singleton Ψ).subset fun Φ hΦ => h Φ hΦ.1⟩
  exact ⟨_, Finset.mem_singleton_self _, fun i => Units.mk0 _ (hΨ i).1, ⟨0, by simp⟩,
    fun i => by rw [h Φ hΦ]; rfl⟩

end GarsideBaxter.Baxter
