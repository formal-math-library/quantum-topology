import Canon.Lemmas.Garside.SuperSummit

/-!
# The canonical length is the supremum minus the infimum

Under the hypotheses `Garside.Summit.Hyp` on generators `S`, an element `Δ` and a length `ℓ`,
the least number of simple factors of the positive part of `W` is the difference of the
supremum and the infimum of `W`.  The two halves are:

* `Hyp.prod_simples_le_pow`: a product of `k` simple elements is a left divisor of `Δ ^ k`;
* `Hyp.exists_simples_of_mul_eq_pow`: if `X * Y = Δ ^ k` with `X` and `Y` positive, then `X`
  is a product of `k` simple elements.

The second half rests on `Hyp.exists_simple_le`: if `Δ` is a left divisor of `X * Y`, then
it is a left divisor of `X * B` for a simple left divisor `B` of `Y`, namely the complement
of `X` in the least common right multiple of `X` and `Δ`.

The file ends with `Hyp.summit`, which collects the properties of the super summit set in
terms of the infimum and the canonical length.
-/

namespace Garside

namespace Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

namespace Hyp

/-! ### Simple elements -/

/-- The conjugate of a simple element by `Δ` is simple. -/
theorem conj_mem_simples (h : Hyp S Δ ℓ) {A : G} (hA : A ∈ simples S Δ) :
    Δ * A * Δ⁻¹ ∈ simples S Δ := by
  refine ⟨h.conj_mem' hA.1, ?_⟩
  have := h.conj_mem' hA.2
  simpa [mul_assoc] using this

/-- If `B` is simple, then so is `Δ * B⁻¹`, the element `C` with `C * B = Δ`. -/
theorem mul_inv_mem_simples (h : Hyp S Δ ℓ) {B : G} (hB : B ∈ simples S Δ) :
    Δ * B⁻¹ ∈ simples S Δ := by
  refine ⟨?_, ?_⟩
  · have := h.conj_mem' hB.2
    simpa [mul_assoc] using this
  · simpa using hB.1

/-- The product of the conjugates by `Δ` is the conjugate of the product. -/
theorem prod_map_conj (Δ : G) (l : List G) :
    (l.map fun A => Δ * A * Δ⁻¹).prod = Δ * l.prod * Δ⁻¹ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    simp [mul_assoc]

/-- If `Δ` is a left divisor of a product `X * Y` of positive elements, then it is a left
divisor of `X * B` for some simple left divisor `B` of `Y`. -/
theorem exists_simple_le (h : Hyp S Δ ℓ) {X Y : G} (hX : X ∈ Submonoid.closure S)
    (hY : Y ∈ Submonoid.closure S) (hΔ : Le S Δ (X * Y)) :
    ∃ B ∈ simples S Δ, Le S B Y ∧ Le S Δ (X * B) := by
  obtain ⟨m, hXm, hΔm, hm⟩ := h.lcm X hX Δ h.delta_mem
  have h₁ : Le S m (X * Y) := hm _ (by simpa [Le] using hY) hΔ
  have h₂ : Le S m (X * Δ) := by
    refine hm _ (by simpa [Le] using h.delta_mem) ?_
    have := h.conj_mem hX
    simpa [Le, mul_assoc] using this
  refine ⟨X⁻¹ * m, ⟨hXm, ?_⟩, ?_, ?_⟩
  · simpa [Le, mul_assoc] using h₂
  · simpa [Le, mul_assoc] using h₁
  · simpa [Le, mul_assoc] using hΔm

/-! ### Products of simple elements and divisors of powers of `Δ` -/

/-- A product of `k` simple elements is positive and is a left divisor of `Δ ^ k`. -/
theorem prod_simples_le_pow (h : Hyp S Δ ℓ) (l : List G) (hl : ∀ A ∈ l, A ∈ simples S Δ) :
    l.prod ∈ Submonoid.closure S ∧ Le S l.prod (Δ ^ l.length) := by
  induction l with
  | nil => simp [Le]
  | cons A l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun B hB => hl B (List.mem_cons_of_mem _ hB)
    have hA := hl A List.mem_cons_self
    refine ⟨by rw [List.prod_cons]; exact Submonoid.mul_mem _ hA.1 ih₁, ?_⟩
    have h₁ := h.zpow_conj_mem (-(l.length : ℤ)) hA.2
    have h₂ := Submonoid.mul_mem _ ih₂ h₁
    have e : (A * l.prod)⁻¹ * Δ ^ (l.length + 1) = l.prod⁻¹ * Δ ^ l.length *
        (Δ ^ (-(l.length : ℤ)) * (A⁻¹ * Δ) * (Δ ^ (-(l.length : ℤ)))⁻¹) := by
      rw [zpow_neg, zpow_natCast, pow_succ']
      simp [mul_assoc]
    unfold Le
    rw [List.prod_cons, List.length_cons, e]
    exact h₂

/-- If `X * Y = Δ ^ k` with `X` and `Y` positive, then `X` is a product of `k` simple
elements. -/
theorem exists_simples_of_mul_eq_pow (h : Hyp S Δ ℓ) (k : ℕ) :
    ∀ X ∈ Submonoid.closure S, ∀ Y ∈ Submonoid.closure S, X * Y = Δ ^ k →
      ∃ l : List G, l.length = k ∧ (∀ A ∈ l, A ∈ simples S Δ) ∧ l.prod = X := by
  induction k with
  | zero =>
    intro X hX Y hY hXY
    have hl := congrArg ℓ hXY
    rw [h.len_mul, pow_zero, h.len_one] at hl
    have hX0 := h.len_nonneg hX
    have hY0 := h.len_nonneg hY
    exact ⟨[], rfl, by simp, (hX0.2 (by linarith)).symm⟩
  | succ k ih =>
    intro X hX Y hY hXY
    have hΔ : Le S Δ (X * Y) := by
      unfold Le
      rw [hXY, pow_succ', inv_mul_cancel_left]
      exact Submonoid.pow_mem _ h.delta_mem k
    obtain ⟨B, hB, hBY, hΔB⟩ := h.exists_simple_le hX hY hΔ
    have hprod : Δ⁻¹ * (X * B) * (B⁻¹ * Y) = Δ ^ k := by
      have e : Δ⁻¹ * (X * B) * (B⁻¹ * Y) = Δ⁻¹ * (X * Y) := by simp [mul_assoc]
      rw [e, hXY, pow_succ', inv_mul_cancel_left]
    obtain ⟨l, hlen, hl, hlprod⟩ := ih _ hΔB _ hBY hprod
    refine ⟨(l.map fun A => Δ * A * Δ⁻¹) ++ [Δ * B⁻¹], by simp [hlen], ?_, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hA
        exact h.conj_mem_simples (hl A' hA')
      · rw [List.mem_singleton] at hA
        rw [hA]
        exact h.mul_inv_mem_simples hB
    · rw [List.prod_append, List.prod_singleton, prod_map_conj, hlprod]
      simp [mul_assoc]

/-! ### The canonical length -/

/-- The infimum is at most the supremum. -/
theorem inf_le_sup (h : Hyp S Δ ℓ) (W : G) : Garside.inf S Δ W ≤ Garside.sup S Δ W := by
  have h₁ := h.len_le_of_le (h.inf_mem W)
  have h₂ := h.len_le_of_le (h.sup_mem W)
  rw [h.len_zpow] at h₁ h₂
  have h₃ := h.len_delta_pos
  by_contra hlt
  have hlt' : Garside.sup S Δ W < Garside.inf S Δ W := not_le.mp hlt
  nlinarith

/-- The positive part of `W` is a product of `s` simple elements exactly when the supremum of
`W` exceeds its infimum by at most `s`. -/
theorem exists_simples_iff (h : Hyp S Δ ℓ) (W : G) (s : ℕ) :
    (∃ l : List G, l.length = s ∧ (∀ A ∈ l, A ∈ simples S Δ) ∧
        W = Δ ^ Garside.inf S Δ W * l.prod) ↔
      Garside.sup S Δ W ≤ Garside.inf S Δ W + s := by
  obtain ⟨r, hr⟩ : ∃ r, r = Garside.inf S Δ W := ⟨_, rfl⟩
  rw [← hr]
  constructor
  · rintro ⟨l, rfl, hl, hW⟩
    rw [h.sup_le_iff]
    have h₁ := (h.prod_simples_le_pow l hl).2
    have e : W⁻¹ * Δ ^ (r + (l.length : ℤ)) = l.prod⁻¹ * Δ ^ l.length := by
      have hW' : W⁻¹ = l.prod⁻¹ * (Δ ^ r)⁻¹ := by rw [hW, mul_inv_rev]
      rw [hW', zpow_add, zpow_natCast]
      simp [mul_assoc]
    rw [e]
    exact h₁
  · intro hs
    rw [h.sup_le_iff] at hs
    have hX := h.inf_mem W
    rw [← hr] at hX
    have hXY : (Δ ^ r)⁻¹ * W * (W⁻¹ * Δ ^ (r + (s : ℤ))) = Δ ^ s := by
      rw [zpow_add, zpow_natCast]
      simp [mul_assoc]
    obtain ⟨l, hlen, hl, hprod⟩ := h.exists_simples_of_mul_eq_pow s _ hX _ hs hXY
    exact ⟨l, hlen, hl, by rw [hprod, mul_inv_cancel_left]⟩

/-- The canonical length is the difference of the supremum and the infimum. -/
theorem canonicalLength_eq (h : Hyp S Δ ℓ) (W : G) :
    (Garside.canonicalLength S Δ W : ℤ) = Garside.sup S Δ W - Garside.inf S Δ W := by
  have hle := h.inf_le_sup W
  have hset : {s : ℕ | ∃ l : List G, l.length = s ∧ (∀ A ∈ l, A ∈ simples S Δ) ∧
      W = Δ ^ Garside.inf S Δ W * l.prod} =
      Set.Ici (Garside.sup S Δ W - Garside.inf S Δ W).toNat := by
    ext s
    refine (h.exists_simples_iff W s).trans ?_
    rw [Set.mem_Ici, Int.toNat_le]
    constructor <;> intro hs <;> linarith
  unfold Garside.canonicalLength
  rw [hset, csInf_Ici]
  exact Int.toNat_of_nonneg (by linarith)

/-! ### The super summit set in terms of the canonical length -/

/-- Among the conjugates of greatest infimum, those of least supremum are those of least
canonical length. -/
theorem sup_min_iff_canonicalLength_min (h : Hyp S Δ ℓ) {W V : G} (hV : IsConj W V)
    (hinf : ∀ V' : G, IsConj W V' → Garside.inf S Δ V' ≤ Garside.inf S Δ V) :
    (∀ V' : G, IsConj W V' → Garside.sup S Δ V ≤ Garside.sup S Δ V') ↔
      ∀ V' : G, IsConj W V' →
        Garside.canonicalLength S Δ V ≤ Garside.canonicalLength S Δ V' := by
  constructor
  · intro hsup V' hV'
    have h₁ := h.canonicalLength_eq V
    have h₂ := h.canonicalLength_eq V'
    have h₃ := hsup V' hV'
    have h₄ := hinf V' hV'
    have : (Garside.canonicalLength S Δ V : ℤ) ≤ Garside.canonicalLength S Δ V' := by linarith
    exact_mod_cast this
  · intro hcl V' hV'
    obtain ⟨V₀, hV₀, hV₀inf, hV₀sup⟩ := h.exists_isConj_inf_sup W
    have h₁ := h.canonicalLength_eq V
    have h₂ := h.canonicalLength_eq V₀
    have h₃ : (Garside.canonicalLength S Δ V : ℤ) ≤ Garside.canonicalLength S Δ V₀ := by
      exact_mod_cast hcl V₀ hV₀
    have h₄ := hinf V₀ hV₀
    have h₅ := hV₀sup V' hV'
    have h₆ := hV₀inf V hV
    linarith

/-- **ElRifai–Morton.** On the conjugacy class of `W` the infimum is bounded above; some
conjugate has at once the greatest infimum and the least canonical length; the super summit
set consists of exactly these conjugates; and it is nonempty and finite. -/
theorem summit (h : Hyp S Δ ℓ) (W : G) :
    BddAbove {r : ℤ | ∃ V : G, IsConj W V ∧ Garside.inf S Δ V = r} ∧
      (∃ V : G, IsConj W V ∧
        (∀ V' : G, IsConj W V' → Garside.inf S Δ V' ≤ Garside.inf S Δ V) ∧
        ∀ V' : G, IsConj W V' →
          Garside.canonicalLength S Δ V ≤ Garside.canonicalLength S Δ V') ∧
      (∀ V : G, V ∈ Garside.superSummitSet S Δ W ↔
        IsConj W V ∧
          (∀ V' : G, IsConj W V' → Garside.inf S Δ V' ≤ Garside.inf S Δ V) ∧
          ∀ V' : G, IsConj W V' →
            Garside.canonicalLength S Δ V ≤ Garside.canonicalLength S Δ V') ∧
      (Garside.superSummitSet S Δ W).Nonempty ∧
      (Garside.superSummitSet S Δ W).Finite := by
  refine ⟨?_, ?_, ?_, h.superSummitSet_nonempty W, h.superSummitSet_finite W⟩
  · refine ⟨max (ℓ W) 0, ?_⟩
    rintro r ⟨V, hV, rfl⟩
    have := h.inf_le_max_len V
    rwa [h.len_eq_of_isConj hV] at this
  · obtain ⟨V, hV, hinf, hsup⟩ := h.exists_isConj_inf_sup W
    exact ⟨V, hV, hinf, (h.sup_min_iff_canonicalLength_min hV hinf).1 hsup⟩
  · intro V
    constructor
    · rintro ⟨hV, hinf, hsup⟩
      exact ⟨hV, hinf, (h.sup_min_iff_canonicalLength_min hV hinf).1 hsup⟩
    · rintro ⟨hV, hinf, hcl⟩
      exact ⟨hV, hinf, (h.sup_min_iff_canonicalLength_min hV hinf).2 hcl⟩

end Hyp

end Summit

end Garside
