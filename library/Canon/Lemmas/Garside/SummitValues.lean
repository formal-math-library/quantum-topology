import Canon.Lemmas.Garside.CanonicalLength
import Canon.Lemmas.Garside.CyclingCanonicalForm

/-!
# Values of the infimum, the supremum and the super summit set

For a set of generators `S`, an element `Δ` and a length `ℓ` that satisfy the hypotheses
`Garside.Summit.Hyp`, this file records the infimum and the supremum in the form of the
sources (the greatest `r` with `W = Δ ^ r * Z`, the least `s` with `Δ ^ s = W * Z`, for `Z`
positive), their behaviour under multiplication by powers of `Δ` and under inversion, and the
super summit sets of the powers of `Δ` and of the generators.
-/

namespace Garside

namespace Summit

namespace Hyp

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- The infimum of `W` is the greatest integer `r` such that `W = Δ ^ r * Z` with `Z`
positive. -/
theorem isGreatest_inf (h : Hyp S Δ ℓ) (W : G) :
    IsGreatest {r : ℤ | ∃ Z ∈ Submonoid.closure S, W = Δ ^ r * Z} (Garside.inf S Δ W) := by
  constructor
  · exact ⟨(Δ ^ Garside.inf S Δ W)⁻¹ * W, h.inf_mem W, by group⟩
  · rintro r ⟨Z, hZ, rfl⟩
    exact h.le_inf_iff.mpr (by simpa using hZ)

/-- The supremum of `W` is the least integer `s` such that `Δ ^ s = W * Z` with `Z`
positive. -/
theorem isLeast_sup (h : Hyp S Δ ℓ) (W : G) :
    IsLeast {s : ℤ | ∃ Z ∈ Submonoid.closure S, Δ ^ s = W * Z} (Garside.sup S Δ W) := by
  constructor
  · exact ⟨W⁻¹ * Δ ^ Garside.sup S Δ W, h.sup_mem W, by group⟩
  · rintro s ⟨Z, hZ, hs⟩
    exact h.sup_le_iff.mpr (by rw [hs]; simpa using hZ)

/-- The infimum of `W` is not negative exactly when `W` is positive. -/
theorem inf_nonneg_iff (h : Hyp S Δ ℓ) (W : G) :
    0 ≤ Garside.inf S Δ W ↔ W ∈ Submonoid.closure S := by
  rw [h.le_inf_iff]
  simp

/-- The supremum of `W` is not positive exactly when the inverse of `W` is positive. -/
theorem sup_nonpos_iff (h : Hyp S Δ ℓ) (W : G) :
    Garside.sup S Δ W ≤ 0 ↔ W⁻¹ ∈ Submonoid.closure S := by
  rw [h.sup_le_iff]
  simp

/-- Multiplication on the left by `Δ ^ k` raises the infimum by `k`. -/
theorem inf_zpow_mul (h : Hyp S Δ ℓ) (k : ℤ) (W : G) :
    Garside.inf S Δ (Δ ^ k * W) = k + Garside.inf S Δ W := by
  apply _root_.le_antisymm
  · have h1 := h.inf_mem (Δ ^ k * W)
    have e : (Δ ^ (Garside.inf S Δ (Δ ^ k * W) - k))⁻¹ * W =
        (Δ ^ Garside.inf S Δ (Δ ^ k * W))⁻¹ * (Δ ^ k * W) := by
      rw [zpow_sub]
      group
    rw [← e] at h1
    have := h.le_inf_iff.mpr h1
    linarith
  · apply h.le_inf_iff.mpr
    have e : (Δ ^ (k + Garside.inf S Δ W))⁻¹ * (Δ ^ k * W) = (Δ ^ Garside.inf S Δ W)⁻¹ * W := by
      rw [zpow_add]
      group
    rw [e]
    exact h.inf_mem W

/-- Multiplication on the left by `Δ ^ k` raises the supremum by `k`. -/
theorem sup_zpow_mul (h : Hyp S Δ ℓ) (k : ℤ) (W : G) :
    Garside.sup S Δ (Δ ^ k * W) = k + Garside.sup S Δ W := by
  apply _root_.le_antisymm
  · apply h.sup_le_iff.mpr
    have e : (Δ ^ k * W)⁻¹ * Δ ^ (k + Garside.sup S Δ W) = W⁻¹ * Δ ^ Garside.sup S Δ W := by
      rw [zpow_add]
      group
    rw [e]
    exact h.sup_mem W
  · have h1 := h.sup_mem (Δ ^ k * W)
    have e : W⁻¹ * Δ ^ (Garside.sup S Δ (Δ ^ k * W) - k) =
        (Δ ^ k * W)⁻¹ * Δ ^ Garside.sup S Δ (Δ ^ k * W) := by
      rw [zpow_sub]
      group
    rw [← e] at h1
    have := h.sup_le_iff.mpr h1
    linarith

/-- The infimum of the identity is `0`. -/
theorem inf_one (h : Hyp S Δ ℓ) : Garside.inf S Δ (1 : G) = 0 := by
  apply _root_.le_antisymm
  · have h1 := (h.len_nonneg (h.inf_mem 1)).1
    rw [mul_one, h.len_inv, h.len_zpow] at h1
    have h2 := h.len_delta_pos
    by_contra hlt
    have : 0 < Garside.inf S Δ (1 : G) := not_le.mp hlt
    nlinarith
  · exact (h.inf_nonneg_iff 1).mpr (one_mem _)

/-- The supremum of the identity is `0`. -/
theorem sup_one (h : Hyp S Δ ℓ) : Garside.sup S Δ (1 : G) = 0 := by
  apply _root_.le_antisymm
  · exact (h.sup_nonpos_iff 1).mpr (by simp)
  · have h1 := (h.len_nonneg (h.sup_mem 1)).1
    rw [inv_one, one_mul, h.len_zpow] at h1
    have h2 := h.len_delta_pos
    by_contra hlt
    have : Garside.sup S Δ (1 : G) < 0 := not_le.mp hlt
    nlinarith

/-- The infimum of `Δ ^ k` is `k`. -/
theorem inf_zpow (h : Hyp S Δ ℓ) (k : ℤ) : Garside.inf S Δ (Δ ^ k) = k := by
  have := h.inf_zpow_mul k 1
  rwa [mul_one, h.inf_one, add_zero] at this

/-- The supremum of `Δ ^ k` is `k`. -/
theorem sup_zpow (h : Hyp S Δ ℓ) (k : ℤ) : Garside.sup S Δ (Δ ^ k) = k := by
  have := h.sup_zpow_mul k 1
  rwa [mul_one, h.sup_one, add_zero] at this

/-- The supremum of `W` is the opposite of the infimum of its inverse. -/
theorem sup_eq_neg_inf_inv (h : Hyp S Δ ℓ) (W : G) :
    Garside.sup S Δ W = -Garside.inf S Δ W⁻¹ := by
  have key : ∀ s : ℤ, W⁻¹ * Δ ^ s ∈ Submonoid.closure S ↔
      (Δ ^ (-s))⁻¹ * W⁻¹ ∈ Submonoid.closure S := by
    intro s
    constructor
    · intro hs
      have h1 := h.zpow_conj_mem s hs
      have e : (Δ ^ (-s))⁻¹ * W⁻¹ = Δ ^ s * (W⁻¹ * Δ ^ s) * (Δ ^ s)⁻¹ := by
        rw [zpow_neg]
        group
      rw [e]
      exact h1
    · intro hs
      have h1 := h.zpow_conj_mem (-s) hs
      have e : W⁻¹ * Δ ^ s = Δ ^ (-s) * ((Δ ^ (-s))⁻¹ * W⁻¹) * (Δ ^ (-s))⁻¹ := by
        rw [zpow_neg]
        group
      rw [e]
      exact h1
  apply _root_.le_antisymm
  · apply h.sup_le_iff.mpr
    rw [key, neg_neg]
    exact h.inf_mem W⁻¹
  · have h1 := (key _).mp (h.sup_mem W)
    have := h.le_inf_iff.mpr h1
    linarith

/-- The simple elements are also the positive right divisors of `Δ`. -/
theorem mem_simples_iff_mul_inv_mem (h : Hyp S Δ ℓ) {A : G} :
    A ∈ simples S Δ ↔ A ∈ Submonoid.closure S ∧ Δ * A⁻¹ ∈ Submonoid.closure S := by
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    have := h.conj_mem' hB
    simpa [mul_assoc] using this
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    have := h.conj_mem hB
    simpa [mul_assoc] using this

/-- The generators are simple. -/
theorem gen_mem_simples (h : Hyp S Δ ℓ) {s : G} (hs : s ∈ S) : s ∈ simples S Δ :=
  ⟨Submonoid.subset_closure hs, h.simple s hs⟩

/-- A positive element of length `1` is a generator. -/
theorem mem_of_len_eq_one (h : Hyp S Δ ℓ) {x : G} (hx : x ∈ Submonoid.closure S)
    (h1 : ℓ x = 1) : x ∈ S := by
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  rw [h.len_list_prod hl] at h1
  have h1' : l.length = 1 := by exact_mod_cast h1
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1'
  simpa using hl a (by simp)

/-- The super summit set of a power of `Δ` is that power alone. -/
theorem superSummitSet_zpow (h : Hyp S Δ ℓ) (k : ℤ) :
    Garside.superSummitSet S Δ (Δ ^ k) = {Δ ^ k} := by
  have hΔ := h.len_delta_pos
  ext V
  constructor
  · rintro ⟨-, hinf, hsup⟩
    have h1 := hinf _ (IsConj.refl _)
    have h2 := hsup _ (IsConj.refl _)
    rw [h.inf_zpow] at h1
    rw [h.sup_zpow] at h2
    have h3 : (Δ ^ k)⁻¹ * V ∈ Submonoid.closure S := h.le_inf_iff.mp h1
    have h4 : V⁻¹ * Δ ^ k ∈ Submonoid.closure S := h.sup_le_iff.mp h2
    have h5 := h.len_nonneg h3
    have h6 := (h.len_nonneg h4).1
    rw [h.len_mul, h.len_inv] at h6
    rw [h.len_mul, h.len_inv] at h5
    have h7 := h5.2 (by linarith [h5.1])
    rw [Set.mem_singleton_iff]
    exact (inv_mul_eq_one.mp h7).symm
  · intro hV
    rw [Set.mem_singleton_iff.mp hV]
    refine ⟨IsConj.refl _, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · rw [h.inf_zpow]
      have h1 := (h.len_nonneg (h.inf_mem V')).1
      rw [h.len_mul, h.len_inv, h.len_zpow, h.len_eq_of_isConj hV', h.len_zpow] at h1
      by_contra hlt
      have : k < Garside.inf S Δ V' := not_le.mp hlt
      nlinarith
    · rw [h.sup_zpow]
      have h1 := (h.len_nonneg (h.sup_mem V')).1
      rw [h.len_mul, h.len_inv, h.len_zpow, h.len_eq_of_isConj hV', h.len_zpow] at h1
      by_contra hlt
      have : Garside.sup S Δ V' < k := not_le.mp hlt
      nlinarith

/-- If `Δ` has length at least `2`, the infimum of an element of length `1` is at most `0`. -/
theorem inf_le_zero_of_len_eq_one (h : Hyp S Δ ℓ) (hΔ : 2 ≤ ℓ Δ) {V : G} (hV : ℓ V = 1) :
    Garside.inf S Δ V ≤ 0 := by
  have h1 := (h.len_nonneg (h.inf_mem V)).1
  rw [h.len_mul, h.len_inv, h.len_zpow, hV] at h1
  by_contra hlt
  have : 0 < Garside.inf S Δ V := not_le.mp hlt
  nlinarith

/-- The supremum of an element of length `1` is at least `1`. -/
theorem one_le_sup_of_len_eq_one (h : Hyp S Δ ℓ) {V : G} (hV : ℓ V = 1) :
    1 ≤ Garside.sup S Δ V := by
  have h1 := (h.len_nonneg (h.sup_mem V)).1
  have hΔ := h.len_delta_pos
  rw [h.len_mul, h.len_inv, h.len_zpow, hV] at h1
  by_contra hlt
  have : Garside.sup S Δ V ≤ 0 := by omega
  nlinarith

/-- If `Δ` has length at least `2`, the infimum of a generator is `0`. -/
theorem inf_gen (h : Hyp S Δ ℓ) (hΔ : 2 ≤ ℓ Δ) {s : G} (hs : s ∈ S) :
    Garside.inf S Δ s = 0 :=
  _root_.le_antisymm (h.inf_le_zero_of_len_eq_one hΔ (h.len_gen s hs))
    ((h.inf_nonneg_iff s).mpr (Submonoid.subset_closure hs))

/-- The supremum of a generator is `1`. -/
theorem sup_gen (h : Hyp S Δ ℓ) {s : G} (hs : s ∈ S) : Garside.sup S Δ s = 1 :=
  _root_.le_antisymm (h.sup_le_iff.mpr (by simpa using h.simple s hs))
    (h.one_le_sup_of_len_eq_one (h.len_gen s hs))

/-- If `Δ` has length at least `2`, the super summit set of a generator consists of the
generators that are conjugate to it. -/
theorem superSummitSet_gen (h : Hyp S Δ ℓ) (hΔ : 2 ≤ ℓ Δ) {s : G} (hs : s ∈ S) :
    Garside.superSummitSet S Δ s = {V : G | V ∈ S ∧ IsConj s V} := by
  ext V
  constructor
  · rintro ⟨hconj, hinf, -⟩
    have h1 := hinf _ (IsConj.refl _)
    rw [h.inf_gen hΔ hs] at h1
    have hV : V ∈ Submonoid.closure S := (h.inf_nonneg_iff V).mp h1
    have hlen : ℓ V = 1 := by rw [h.len_eq_of_isConj hconj, h.len_gen s hs]
    exact ⟨h.mem_of_len_eq_one hV hlen, hconj⟩
  · rintro ⟨hV, hconj⟩
    refine ⟨hconj, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · have hlen : ℓ V' = 1 := by rw [h.len_eq_of_isConj hV', h.len_gen s hs]
      rw [h.inf_gen hΔ hV]
      exact h.inf_le_zero_of_len_eq_one hΔ hlen
    · have hlen : ℓ V' = 1 := by rw [h.len_eq_of_isConj hV', h.len_gen s hs]
      rw [h.sup_gen hV]
      exact h.one_le_sup_of_len_eq_one hlen

/-- **A factor of a left-canonical form is a longest simple left divisor of the product of the
factors from it onwards.** If `(u, l₁ ++ A :: l₂)` is a left-canonical form and the simple
element `B` is a left divisor of `A * l₂.prod`, then `B` is a left divisor of `A`, and it is at
most as long as `A`. -/
theorem positiveLength_le_of_isLeftCanonicalForm (h : Hyp S Δ ℓ) {W : G} {u : ℤ}
    {l₁ l₂ : List G} {A : G} (hW : Garside.IsLeftCanonicalForm S Δ W u (l₁ ++ A :: l₂)) {B : G}
    (hB : B ∈ Garside.simples S Δ) (hBA : B⁻¹ * (A :: l₂).prod ∈ Submonoid.closure S) :
    B⁻¹ * A ∈ Submonoid.closure S ∧
      Garside.positiveLength S B ≤ Garside.positiveLength S A := by
  have htail : Garside.IsLeftCanonicalForm S Δ (A :: l₂).prod 0 (A :: l₂) := by
    refine ⟨fun C hC => hW.1 C (List.mem_append_right _ hC), ?_, by simp⟩
    have hchain := hW.2.1
    rw [List.isChain_append] at hchain
    exact hchain.2.1
  have hmeet := h.isMeet_of_isLeftCanonicalForm_cons htail
  rw [zpow_zero, inv_one, one_mul] at hmeet
  have hle : B⁻¹ * A ∈ Submonoid.closure S := hmeet.2.2 B hBA hB.2
  refine ⟨hle, ?_⟩
  have hA : A ∈ Submonoid.closure S := (hW.1 A (by simp)).1.1
  have h1 := h.natCast_positiveLength hA
  have h2 := h.natCast_positiveLength hB.1
  have h3 := (h.len_nonneg hle).1
  have h4 : ℓ A = ℓ B + ℓ (B⁻¹ * A) := by
    rw [← h.len_mul, mul_inv_cancel_left]
  omega

/-- After the greatest power of `Δ` has been split off from `W`, what remains is not of the form
`Z₁ * Δ * Z₂` with `Z₁` and `Z₂` positive. -/
theorem zpow_inf_inv_mul_ne_mul_delta_mul (h : Hyp S Δ ℓ) (W : G) {Z₁ Z₂ : G}
    (h₁ : Z₁ ∈ Submonoid.closure S) (h₂ : Z₂ ∈ Submonoid.closure S) :
    (Δ ^ Garside.inf S Δ W)⁻¹ * W ≠ Z₁ * Δ * Z₂ := by
  intro e
  have hmem : (Δ ^ (Garside.inf S Δ W + 1))⁻¹ * W ∈ Submonoid.closure S := by
    have e' : (Δ ^ (Garside.inf S Δ W + 1))⁻¹ * W = Δ⁻¹ * Z₁ * Δ * Z₂ := by
      rw [zpow_add_one, mul_inv_rev, mul_assoc, e]
      group
    rw [e']
    exact Submonoid.mul_mem _ (h.conj_mem h₁) h₂
  have := (h.isGreatest_inf W).2 ⟨_, hmem, by rw [mul_inv_cancel_left]⟩
  omega

/-- Two elements are conjugate exactly when their inverses are. -/
theorem isConj_inv_inv_iff (X Y : G) : IsConj X⁻¹ Y⁻¹ ↔ IsConj X Y := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have e : c * X * c⁻¹ = (c * X⁻¹ * c⁻¹)⁻¹ := by group
    rw [e, hc, inv_inv]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    group

/-- The super summit set of the inverse of `W` consists of the inverses of the elements of the
super summit set of `W`. -/
theorem inv_mem_superSummitSet_iff (h : Hyp S Δ ℓ) (W V : G) :
    V⁻¹ ∈ Garside.superSummitSet S Δ W⁻¹ ↔ V ∈ Garside.superSummitSet S Δ W := by
  have hinf : ∀ X : G, Garside.inf S Δ X⁻¹ = -Garside.sup S Δ X := fun X => by
    rw [h.sup_eq_neg_inf_inv, neg_neg]
  have hsup : ∀ X : G, Garside.sup S Δ X⁻¹ = -Garside.inf S Δ X := fun X => by
    rw [h.sup_eq_neg_inf_inv, inv_inv]
  constructor
  · rintro ⟨hc, h1, h2⟩
    refine ⟨(isConj_inv_inv_iff W V).1 hc, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · have := h2 V'⁻¹ ((isConj_inv_inv_iff W V').2 hV')
      rw [hsup, hsup] at this
      linarith
    · have := h1 V'⁻¹ ((isConj_inv_inv_iff W V').2 hV')
      rw [hinf, hinf] at this
      linarith
  · rintro ⟨hc, h1, h2⟩
    refine ⟨(isConj_inv_inv_iff W V).2 hc, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · have hV'' : IsConj W V'⁻¹ := (isConj_inv_inv_iff W V'⁻¹).1 (by rwa [inv_inv])
      have := h2 V'⁻¹ hV''
      have e := hinf V'⁻¹
      rw [inv_inv] at e
      rw [hinf, e]
      linarith
    · have hV'' : IsConj W V'⁻¹ := (isConj_inv_inv_iff W V'⁻¹).1 (by rwa [inv_inv])
      have := h1 V'⁻¹ hV''
      have e := hsup V'⁻¹
      rw [inv_inv] at e
      rw [hsup, e]
      linarith

/-- The least supremum in the conjugacy class of `W` is the opposite of the greatest infimum in
the conjugacy class of `W⁻¹` (ElRifai and Morton). -/
theorem sup_eq_neg_inf_of_mem_superSummitSet (h : Hyp S Δ ℓ) {W V V' : G}
    (hV : V ∈ Garside.superSummitSet S Δ W) (hV' : V' ∈ Garside.superSummitSet S Δ W⁻¹) :
    Garside.sup S Δ V = -Garside.inf S Δ V' := by
  have hV'' : V'⁻¹ ∈ Garside.superSummitSet S Δ W := by
    rw [← h.inv_mem_superSummitSet_iff, inv_inv]
    exact hV'
  have h1 := hV.2.2 V'⁻¹ hV''.1
  have h2 := hV''.2.2 V hV.1
  have e : Garside.sup S Δ V'⁻¹ = -Garside.inf S Δ V' := by
    rw [h.sup_eq_neg_inf_inv, inv_inv]
  rw [← e]
  exact _root_.le_antisymm h1 h2

end Hyp

end Summit

end Garside
