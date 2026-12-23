import Canon.Lemmas.Garside.Cycling
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# Cycling and decycling in terms of the left-canonical form

Let `S`, `Δ`, `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`. The cycling and the
decycling of `Canon.Lemmas.Garside.Cycling` are defined by greatest lower bounds for the prefix
relation. This file expresses them through the left-canonical form `W = Δ ^ u * (A₁ * ⋯ * Aₖ)`
of `Canon.Garside.Basic`:

* `Hyp.isMeet_delta_iff_isHead`: for positive `z`, the greatest lower bound of `z` and `Δ` is
  the head of `z`;
* `Hyp.isMeet_of_isLeftCanonicalForm_cons`: the first factor `A₁` is the greatest lower bound of
  `(Δ ^ u)⁻¹ * W` and `Δ`, so the cycling of `W` is its conjugate by `Δ ^ u * A₁ * (Δ ^ u)⁻¹`,
  which is `Δ ^ u * (A₂ * ⋯ * Aₖ) * (Δ ^ u * A₁ * (Δ ^ u)⁻¹)`
  (`Hyp.isCyclingStep_of_isLeftCanonicalForm_cons`);
* `Hyp.isMeet_of_isLeftCanonicalForm_concat`: for the last factor `Aₖ`, the element `Aₖ⁻¹ * Δ`
  is the greatest lower bound of `W⁻¹ * Δ ^ (u + k)` and `Δ`, so the decycling of `W` is
  `Aₖ * W * Aₖ⁻¹`, which is `Δ ^ u * ((Δ ^ u)⁻¹ * Aₖ * Δ ^ u) * (A₁ * ⋯ * Aₖ₋₁)`
  (`Hyp.isDecyclingStep_of_isLeftCanonicalForm_concat`);
* a power of `Δ` is its own cycling and its own decycling.

The statement on the last factor rests on `IsGarside.eq_one_of_prod_mul_prefix_pow`: if
`A₁, …, Aₖ` is greedy and `g` is a nontrivial positive prefix of `Aₖ`, then
`A₁ * ⋯ * Aₖ₋₁ * g` is not a prefix of `Δ ^ (k - 1)`.
-/

namespace Garside

variable {G : Type*} [Group G]

namespace IsGarside

variable {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- If the list `l ++ [B]` is greedy, `g` is a positive prefix of `B`, and `l.prod * g` is a
prefix of `Δ ^ l.length`, then `g = 1`: no nontrivial part of the last factor of a greedy list
can be absorbed by the factors before it. -/
theorem eq_one_of_prod_mul_prefix_pow (h : IsGarside P Δ ℓ) {l : List G} {B g : G}
    (hl : IsGreedy P Δ (l ++ [B])) (hg : g ∈ P) (hgB : Prefix P g B)
    (hpre : Prefix P (l.prod * g) (Δ ^ l.length)) : g = 1 := by
  induction l with
  | nil =>
    rw [List.prod_nil, one_mul, List.length_nil, pow_zero] at hpre
    exact h.prefix_antisymm hpre (prefix_one_iff.2 hg)
  | cons A l ih =>
    rw [List.cons_append] at hl
    have hA : IsSimple P Δ A := (hl.1 A List.mem_cons_self).1
    have hlP : l.prod ∈ P := list_prod_mem_of_isSimple fun C hC =>
      (hl.1 C (List.mem_cons_of_mem _ (List.mem_append_left _ hC))).1
    have hyP : l.prod * g ∈ P := Submonoid.mul_mem _ hlP hg
    have hxP : A * (l.prod * g) ∈ P := Submonoid.mul_mem _ hA.1 hyP
    have hxpre : Prefix P (A * (l.prod * g)) (Δ ^ (l.length + 1)) := by
      simpa [List.prod_cons, mul_assoc] using hpre
    obtain ⟨L₀, hL₀len, hL₀, hL₀prod⟩ := h.exists_simples_of_prefix_pow hxP hxpre
    obtain ⟨L, hL, hLprod⟩ := h.exists_isGreedy hxP
    have hlen : L.length ≤ l.length + 1 := by
      have := h.isGreedy_length_le hL hL₀ (hLprod.trans hL₀prod.symm)
      omega
    cases L with
    | nil =>
      exfalso
      rw [List.prod_nil] at hLprod
      have h₁ : Prefix P A 1 := by
        have e : A⁻¹ * 1 = l.prod * g := by
          rw [mul_one]
          exact inv_eq_of_mul_eq_one_right hLprod.symm
        rw [Prefix, e]
        exact hyP
      exact (hl.1 A List.mem_cons_self).2 (h.prefix_antisymm h₁ (prefix_one_iff.2 hA.1))
    | cons C L =>
      have hC : IsHead P Δ (C :: L).prod C := h.isHead_prod_of_isGreedy hL
      have hAh : IsHead P Δ (A :: (l ++ [B])).prod A := h.isHead_prod_of_isGreedy hl
      rw [hLprod] at hC
      have hxW : Prefix P (A * (l.prod * g)) (A :: (l ++ [B])).prod := by
        have e : (A * (l.prod * g))⁻¹ * (A :: (l ++ [B])).prod = g⁻¹ * B := by
          rw [List.prod_cons, List.prod_append, List.prod_singleton]
          group
        rw [Prefix, e]
        exact hgB
      have hCA : Prefix P C A := hAh.2.2 C hC.1 (hC.2.1.trans hxW)
      have hAC : Prefix P A C := hC.2.2 A hA (prefix_mul_right A hyP)
      have hAC' : A = C := h.prefix_antisymm hAC hCA
      subst hAC'
      have hLeq : L.prod = l.prod * g := by
        rw [List.prod_cons] at hLprod
        exact mul_left_cancel hLprod
      have hLpre : Prefix P L.prod (Δ ^ L.length) :=
        h.prod_simples_prefix_pow fun D hD => hL.isSimple D (List.mem_cons_of_mem _ hD)
      have hpow : Prefix P (Δ ^ L.length) (Δ ^ l.length) := by
        have := h.prefix_zpow_zpow (j := (L.length : ℤ)) (k := (l.length : ℤ))
          (by rw [List.length_cons] at hlen; omega)
        simpa using this
      rw [hLeq] at hLpre
      exact ih hl.tail (hLpre.trans hpow)

end IsGarside

namespace Summit

namespace Hyp

variable {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- For a positive element `z`, the greatest lower bounds of `z` and `Δ` for the prefix relation
are the heads of `z`. -/
theorem isMeet_delta_iff_isHead (h : Hyp S Δ ℓ) {z x : G} (hz : z ∈ Submonoid.closure S) :
    IsMeet S z Δ x ↔ IsHead (Submonoid.closure S) Δ z x := by
  constructor
  · intro hx
    exact ⟨⟨hx.mem hz h.delta_mem, hx.2.1⟩, hx.1, fun s hs hsz => hx.2.2 s hsz hs.2⟩
  · intro hx
    obtain ⟨m, hm⟩ := h.exists_isMeet z Δ
    have hmx : Le S m x := hx.2.2 m ⟨hm.mem hz h.delta_mem, hm.2.1⟩ hm.1
    have hxm : Le S x m := hm.2.2 x hx.2.1 hx.1.2
    rw [h.le_antisymm hxm hmx]
    exact hm

/-- The first factor of the left-canonical form `W = Δ ^ u * (A * ⋯)` is the greatest lower
bound of `(Δ ^ u)⁻¹ * W` and `Δ`. -/
theorem isMeet_of_isLeftCanonicalForm_cons (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {A : G}
    {l : List G} (hW : IsLeftCanonicalForm S Δ W u (A :: l)) :
    IsMeet S ((Δ ^ u)⁻¹ * W) Δ A := by
  obtain ⟨hl, -, rfl⟩ := h.isLeftCanonicalForm_iff.1 hW
  rw [inv_mul_cancel_left]
  exact (h.isMeet_delta_iff_isHead (list_prod_mem_of_isSimple hl.isSimple)).2
    (h.isGarside.isHead_prod_of_isGreedy hl)

/-- **Cycling on the left-canonical form.** The cycling of `W = Δ ^ u * (A * l.prod)` is the
conjugate of `W` by `Δ ^ u * A * (Δ ^ u)⁻¹`. -/
theorem isCyclingStep_of_isLeftCanonicalForm_cons (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {A : G}
    {l : List G} (hW : IsLeftCanonicalForm S Δ W u (A :: l)) :
    IsCyclingStep S Δ W ((Δ ^ u * A * (Δ ^ u)⁻¹)⁻¹ * W * (Δ ^ u * A * (Δ ^ u)⁻¹)) := by
  have hinf := h.inf_eq_of_isLeftCanonicalForm hW
  refine ⟨A, ?_, ?_⟩
  · rw [hinf]
    exact h.isMeet_of_isLeftCanonicalForm_cons hW
  · rw [hinf]

/-- The last factor `B` of the left-canonical form `W = Δ ^ u * (l.prod * B)` gives the greatest
lower bound `B⁻¹ * Δ` of `W⁻¹ * Δ ^ (u + l.length + 1)` and `Δ`. -/
theorem isMeet_of_isLeftCanonicalForm_concat (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {B : G}
    {l : List G} (hW : IsLeftCanonicalForm S Δ W u (l ++ [B])) :
    IsMeet S (W⁻¹ * Δ ^ (u + l.length + 1)) Δ (B⁻¹ * Δ) := by
  obtain ⟨hl, -, rfl⟩ := h.isLeftCanonicalForm_iff.1 hW
  have hg := h.isGarside
  have hBs : IsSimple (Submonoid.closure S) Δ B := hl.isSimple B (by simp)
  have hls : ∀ C ∈ l, IsSimple (Submonoid.closure S) Δ C := fun C hC =>
    hl.isSimple C (List.mem_append_left _ hC)
  have e₀ : (Δ ^ u * (l ++ [B]).prod)⁻¹ * Δ ^ (u + l.length + 1) =
      B⁻¹ * (l.prod⁻¹ * Δ ^ (l.length + 1)) := by
    have e₁ : Δ ^ ((l.length : ℤ) + 1) = Δ ^ (l.length + 1) := by
      exact_mod_cast zpow_natCast Δ (l.length + 1)
    rw [List.prod_append, List.prod_singleton, add_assoc, zpow_add, e₁]
    group
  rw [e₀]
  obtain ⟨m, hm⟩ := h.exists_isMeet (B⁻¹ * (l.prod⁻¹ * Δ ^ (l.length + 1))) Δ
  -- `B⁻¹ * Δ` is a lower bound
  have hlpre : l.prod⁻¹ * Δ ^ l.length ∈ Submonoid.closure S := hg.prod_simples_prefix_pow hls
  have hle₁ : Le S (B⁻¹ * Δ) (B⁻¹ * (l.prod⁻¹ * Δ ^ (l.length + 1))) := by
    refine Le.mul_left ?_ B⁻¹
    have := h.conj_mem hlpre
    have e : Δ⁻¹ * (l.prod⁻¹ * Δ ^ (l.length + 1)) = Δ⁻¹ * (l.prod⁻¹ * Δ ^ l.length) * Δ := by
      rw [pow_succ]
      group
    rw [Le, e]
    exact this
  have hle₂ : Le S (B⁻¹ * Δ) Δ := by
    have := h.conj_mem hBs.1
    have e : (B⁻¹ * Δ)⁻¹ * Δ = Δ⁻¹ * B * Δ := by group
    rw [Le, e]
    exact this
  have hBm : Le S (B⁻¹ * Δ) m := hm.2.2 _ hle₁ hle₂
  -- the quotient `g = B * m * Δ⁻¹` is a positive prefix of `B`
  have hgP : B * m * Δ⁻¹ ∈ Submonoid.closure S := by
    have := h.conj_mem' hBm
    have e : Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹ = B * m * Δ⁻¹ := by group
    rwa [e] at this
  have hgB : Prefix (Submonoid.closure S) (B * m * Δ⁻¹) B := by
    have := h.conj_mem' hm.2.1
    have e : (B * m * Δ⁻¹)⁻¹ * B = Δ * (m⁻¹ * Δ) * Δ⁻¹ := by group
    rw [Prefix, e]
    exact this
  have hpre : Prefix (Submonoid.closure S) (l.prod * (B * m * Δ⁻¹)) (Δ ^ l.length) := by
    have := h.conj_mem' hm.1
    have e : (l.prod * (B * m * Δ⁻¹))⁻¹ * Δ ^ l.length =
        Δ * (m⁻¹ * (B⁻¹ * (l.prod⁻¹ * Δ ^ (l.length + 1)))) * Δ⁻¹ := by
      rw [pow_succ]
      group
    rw [Prefix, e]
    exact this
  have hg1 := hg.eq_one_of_prod_mul_prefix_pow hl hgP hgB hpre
  have hmeq : m = B⁻¹ * Δ := by
    have : B * m * Δ⁻¹ * Δ = 1 * Δ := by rw [hg1]
    rw [inv_mul_cancel_right, one_mul] at this
    rw [← this]
    group
  rw [← hmeq]
  exact hm

/-- **Decycling on the left-canonical form.** The decycling of `W = Δ ^ u * (l.prod * B)` is
the conjugate `B * W * B⁻¹`. -/
theorem isDecyclingStep_of_isLeftCanonicalForm_concat (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {B : G}
    {l : List G} (hW : IsLeftCanonicalForm S Δ W u (l ++ [B])) :
    IsDecyclingStep S Δ W (B * W * B⁻¹) := by
  refine ⟨B, ?_, rfl⟩
  have hsup := h.sup_eq_of_isLeftCanonicalForm hW
  have e : u + ((l ++ [B]).length : ℤ) = u + l.length + 1 := by
    rw [List.length_append, List.length_singleton]
    push_cast
    ring
  rw [hsup, e]
  exact h.isMeet_of_isLeftCanonicalForm_concat hW

/-- An element with empty left-canonical form, that is, a power of `Δ`, is its own cycling. -/
theorem isCyclingStep_of_isLeftCanonicalForm_nil (h : Hyp S Δ ℓ) {W : G} {u : ℤ}
    (hW : IsLeftCanonicalForm S Δ W u []) : IsCyclingStep S Δ W W := by
  have hinf := h.inf_eq_of_isLeftCanonicalForm hW
  have hWeq : W = Δ ^ u := by simpa using hW.2.2
  refine ⟨1, ?_, by simp⟩
  rw [hinf, hWeq, inv_mul_cancel]
  exact ⟨Le.refl 1, (one_le_iff Δ).2 h.delta_mem, fun t ht _ => ht⟩

/-- An element with empty left-canonical form, that is, a power of `Δ`, is its own
decycling. -/
theorem isDecyclingStep_of_isLeftCanonicalForm_nil (h : Hyp S Δ ℓ) {W : G} {u : ℤ}
    (hW : IsLeftCanonicalForm S Δ W u []) : IsDecyclingStep S Δ W W := by
  have hsup := h.sup_eq_of_isLeftCanonicalForm hW
  have hWeq : W = Δ ^ u := by simpa using hW.2.2
  refine ⟨Δ, ?_, ?_⟩
  · rw [hsup, hWeq]
    simp only [List.length_nil, Nat.cast_zero, add_zero, inv_mul_cancel]
    exact ⟨Le.refl 1, (one_le_iff Δ).2 h.delta_mem, fun t ht _ => ht⟩
  · rw [hWeq]
    have hc : Δ * Δ ^ u = Δ ^ u * Δ := ((Commute.refl Δ).zpow_right u).eq
    rw [hc, mul_inv_cancel_right]

end Hyp

end Summit

end Garside
