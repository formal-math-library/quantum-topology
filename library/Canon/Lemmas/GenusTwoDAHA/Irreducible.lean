/-
The six operators of a Pieri model have no common invariant subspace.
-/
import Canon.Lemmas.GenusTwoDAHA.Relations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Irreducibility of a Pieri model

At generic parameters the three diagonal operators tell the members of the family apart, so a
subspace stable under them contains each term of each of its vectors. The lowering coefficient of
a rule does not vanish where its excess is positive, so a stable subspace that is not zero
contains the member at the origin, and the raising coefficients give the whole space from it.

* `GenusTwoDAHA.IsPieriModel.eq_top_of_stable`: a subspace stable under the six operators is
  zero or everything.
* `GenusTwoDAHA.IsPieriModel.injective_of_intertwines`: a linear map that intertwines the six
  operators with others and is not zero at the origin is injective.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The eigenvalues of different non-negative labels differ. -/
theorem IsGeneric.eigenValue_injOn {s u : K} (h : IsGeneric s u) :
    Set.InjOn (eigenValue s u) (Set.Ici 0) := by
  have hlt : ∀ i j : ℤ, 0 ≤ i → i < j → eigenValue s u i ≠ eigenValue s u j := by
    intro i j hi hij he
    have hs := h.left_ne_zero
    have hu := h.right_ne_zero
    have hn := h.bracket_ne_zero (j - i) 0 (by omega) le_rfl (by omega)
    have hm := h.bracket_ne_zero (i + j) 2 (by omega) (by omega) (by omega)
    simp only [eigenValue] at he
    have key : (s ^ j * u - s ^ i * u) * (s ^ i * u * (s ^ j * u) - 1) = 0 := by
      field_simp at he
      linear_combination (-u) * he
    rcases mul_eq_zero.1 key with h' | h'
    · refine hn ?_
      have e : s ^ j = s ^ i := mul_right_cancel₀ hu (sub_eq_zero.1 h')
      simp [qtBracket, zpow_sub₀ hs, e, zpow_ne_zero i hs]
    · refine hm ?_
      have e : s ^ (i + j) * u ^ (2 : ℤ) = 1 := by
        rw [zpow_add₀ hs, zpow_two]
        linear_combination sub_eq_zero.1 h'
      rw [qtBracket, e]
      simp
  intro i (hi : 0 ≤ i) j (hj : 0 ≤ j) he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  exacts [hlt i j hi h' he, hlt j i hj h' he.symm]

namespace IsPieriModel

variable {r u : K} {G : ℤ → ℤ → ℤ → V} {A₁ A₂ A₃ B₁ B₂ B₃ : Module.End K V}
  (h : IsPieriModel r u G A₁ A₂ A₃ B₁ B₂ B₃)

include h

/-- A subspace stable under the diagonal operators contains the terms of its vectors. -/
theorem smul_mem_of_sum_mem {W : Submodule K V} (h₁ : ∀ w ∈ W, A₁ w ∈ W) (h₂ : ∀ w ∈ W, A₂ w ∈ W)
    (h₃ : ∀ w ∈ W, A₃ w ∈ W) (S : Finset (ℕ × ℕ × ℕ)) :
    ∀ a : ℕ × ℕ × ℕ → K, (∑ d ∈ S, a d • G d.1 d.2.1 d.2.2) ∈ W →
      ∀ d ∈ S, a d • G d.1 d.2.1 d.2.2 ∈ W := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    intro a ha
    have step : ∀ (T : Module.End K V) (l : ℕ × ℕ × ℕ → ℤ), (∀ w ∈ W, T w ∈ W) →
        (∀ d, 0 ≤ l d) →
        (∀ d, T (G d.1 d.2.1 d.2.2) = eigenValue (r ^ 2) u (l d) • G d.1 d.2.1 d.2.2) →
        ∀ d ∈ S, l d ≠ l e → a d • G d.1 d.2.1 d.2.2 ∈ W := by
      intro T l hT hl hTG d hd hne
      have hmem : (∑ x ∈ S, (a x * (eigenValue (r ^ 2) u (l x) - eigenValue (r ^ 2) u (l e))) •
          G x.1 x.2.1 x.2.2) ∈ W := by
        have := sub_mem (hT _ ha) (W.smul_mem (eigenValue (r ^ 2) u (l e)) ha)
        simp only [Finset.sum_insert he, map_add, map_sum, map_smul, hTG, smul_add,
          Finset.smul_sum, smul_smul] at this
        convert this using 1
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_comm (a e)]
        simp only [mul_comm (eigenValue (r ^ 2) u (l e))]
        abel
      have hd' := ih _ hmem d hd
      have hc : eigenValue (r ^ 2) u (l d) - eigenValue (r ^ 2) u (l e) ≠ 0 :=
        sub_ne_zero.2 fun hh => hne (h.generic.eigenValue_injOn (hl d) (hl e) hh)
      have := W.smul_mem (eigenValue (r ^ 2) u (l d) - eigenValue (r ^ 2) u (l e))⁻¹ hd'
      rwa [smul_smul, mul_comm (a d), ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this
    have rest : ∀ d ∈ S, a d • G d.1 d.2.1 d.2.2 ∈ W := by
      intro d hd
      have hde : d ≠ e := fun hh => he (hh ▸ hd)
      by_cases e₁ : (d.2.1 : ℤ) + d.2.2 = e.2.1 + e.2.2
      · by_cases e₂ : (d.1 : ℤ) + d.2.2 = e.1 + e.2.2
        · refine step A₃ (fun d => d.1 + d.2.1) h₃ (fun _ => by omega) (fun d => h.eigen₃ _ _ _) d
            hd fun e₃ => hde ?_
          exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
        · exact step A₂ (fun d => d.1 + d.2.2) h₂ (fun _ => by omega) (fun d => h.eigen₂ _ _ _) d
            hd e₂
      · exact step A₁ (fun d => d.2.1 + d.2.2) h₁ (fun _ => by omega) (fun d => h.eigen₁ _ _ _) d
          hd e₁
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rw [Finset.sum_insert he] at ha
      simpa using sub_mem ha (sum_mem rest)
    · exact rest d hd

/-- A stable subspace that contains a member with positive third excess contains the member one
step below it. -/
theorem lower_mem {W : Submodule K V} (h₁ : ∀ w ∈ W, A₁ w ∈ W) (h₂ : ∀ w ∈ W, A₂ w ∈ W)
    (h₃ : ∀ w ∈ W, B₃ w ∈ W) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z)
    (hG : G x y z ∈ W) : G x y (z - 1) ∈ W := by
  have hg := h.generic
  set l := eigenValue (r ^ 2) u
  set c := lowerCoeff (r ^ 2) u x y z * (l (y + (z - 1)) - l (y + z + 1)) *
    (l (x + (z - 1)) - l (x + z + 1))
  have hmem : ((A₂ - l (x + z + 1) • 1) * (A₁ - l (y + z + 1) • 1)) (B₃ (G x y z)) ∈ W := by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    have hb := h₃ _ hG
    have hb' := sub_mem (h₁ _ hb) (W.smul_mem (l (y + z + 1)) hb)
    exact sub_mem (h₂ _ hb') (W.smul_mem _ hb')
  have e : ((A₂ - l (x + z + 1) • 1) * (A₁ - l (y + z + 1) • 1)) (B₃ (G x y z)) =
      c • G x y (z - 1) := by
    simp only [c, h.rule₃ x y z hx hy (by omega), pieriThree, pieriSum, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_sub, map_smul,
      h.eigen₁, h.eigen₂, l]
    rw [show y + (z + 1) = y + z + 1 by ring, show y + 1 + z = y + z + 1 by ring,
      show x + (z + 1) = x + z + 1 by ring, show x + 1 + z = x + z + 1 by ring]
    module
  rw [e] at hmem
  have hc : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact div_ne_zero (mul_ne_zero (hg.bracket_ne_zero z 0 (by omega) le_rfl (by omega))
        (hg.bracket_one_ne_zero (by omega))) (hg.pieriDen_ne_zero (by omega) (by omega))
    all_goals
      refine sub_ne_zero.2 fun hh => ?_
      have := hg.eigenValue_injOn (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) hh
      omega
  simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hmem

/-- A subspace stable under the rules that contains the member at the origin is everything. -/
theorem eq_top_of_origin_mem {W : Submodule K V} (h₁ : ∀ w ∈ W, B₁ w ∈ W)
    (h₂ : ∀ w ∈ W, B₂ w ∈ W) (h₃ : ∀ w ∈ W, B₃ w ∈ W) (h0 : G 0 0 0 ∈ W) : W = ⊤ := by
  have hg := h.generic
  suffices hall : ∀ n : ℕ, ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = n → G x y z ∈ W by
    rw [eq_top_iff, ← h.span_eq_top, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact hall (d.1 + d.2.1 + d.2.2) _ _ _ (by omega) (by omega) (by omega) (by push_cast; rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hx hy hz hn
    have raise : ∀ (H : ℤ → ℤ → ℤ → V) (a b c : ℤ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
        (∀ a' b' c', 0 ≤ a' → 0 ≤ b' → 0 ≤ c' → a' + b' + c' ≤ a + b + c → H a' b' c' ∈ W) →
        pieriSum (r ^ 2) u H a b c ∈ W → H a b (c + 1) ∈ W := by
      intro H a b c ha hb hc hlow hsum
      have t₂ : shiftCoeff (r ^ 2) u a b c • H (a + 1) (b - 1) c ∈ W := by
        rcases hb.lt_or_eq with hb' | rfl
        exacts [W.smul_mem _ (hlow _ _ _ (by omega) (by omega) hc (by omega)), by simp]
      have t₃ : shiftCoeff (r ^ 2) u b a c • H (a - 1) (b + 1) c ∈ W := by
        rcases ha.lt_or_eq with ha' | rfl
        exacts [W.smul_mem _ (hlow _ _ _ (by omega) (by omega) hc (by omega)), by simp]
      have t₄ : lowerCoeff (r ^ 2) u a b c • H a b (c - 1) ∈ W := by
        rcases hc.lt_or_eq with hc' | rfl
        exacts [W.smul_mem _ (hlow _ _ _ ha hb (by omega) (by omega)), by simp]
      have t₁ : raiseCoeff (r ^ 2) u a b c • H a b (c + 1) ∈ W := by
        simpa [pieriSum] using sub_mem (sub_mem (sub_mem hsum t₄) t₃) t₂
      have := W.smul_mem (raiseCoeff (r ^ 2) u a b c)⁻¹ t₁
      rwa [smul_smul, inv_mul_cancel₀ (hg.raiseCoeff_ne_zero ha hb hc), one_smul] at this
    have low : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < (n : ℤ) → G a b c ∈ W :=
      fun a b c ha hb hc hlt => ih (a + b + c).toNat (by omega) a b c ha hb hc (by omega)
    rcases hz.lt_or_eq with hz' | rfl
    · have := raise G x y (z - 1) hx hy (by omega)
        (fun a b c ha hb hc hle => low a b c ha hb hc (by omega))
        (by
          have := h₃ _ (low x y (z - 1) hx hy (by omega) (by omega))
          rwa [h.rule₃ x y (z - 1) hx hy (by omega)] at this)
      rwa [sub_add_cancel] at this
    rcases hy.lt_or_eq with hy' | rfl
    · have := raise (fun a b c => G a c b) x 0 (y - 1) hx le_rfl (by omega)
        (fun a b c ha hb hc hle => low a c b ha hc hb (by omega))
        (by
          have := h₂ _ (low x (y - 1) 0 hx (by omega) le_rfl (by omega))
          rwa [h.rule₂ x (y - 1) 0 hx (by omega) le_rfl] at this)
      simpa using this
    rcases hx.lt_or_eq with hx' | rfl
    · have := raise (fun a b c => G c a b) 0 0 (x - 1) le_rfl le_rfl (by omega)
        (fun a b c ha hb hc hle => low c a b hc ha hb (by omega))
        (by
          have := h₁ _ (low (x - 1) 0 0 (by omega) le_rfl le_rfl (by omega))
          rwa [h.rule₁ (x - 1) 0 0 (by omega) le_rfl le_rfl] at this)
      simpa using this
    exact h0

/-- **Irreducibility.** A subspace stable under the six operators is zero or everything. -/
theorem eq_top_of_stable {W : Submodule K V} (hA₁ : ∀ w ∈ W, A₁ w ∈ W)
    (hA₂ : ∀ w ∈ W, A₂ w ∈ W) (hA₃ : ∀ w ∈ W, A₃ w ∈ W) (hB₁ : ∀ w ∈ W, B₁ w ∈ W)
    (hB₂ : ∀ w ∈ W, B₂ w ∈ W) (hB₃ : ∀ w ∈ W, B₃ w ∈ W) (hW : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (h.span_eq_top ▸ Submodule.mem_top : v ∈ Submodule.span K
      (Set.range fun d : ℕ × ℕ × ℕ => G d.1 d.2.1 d.2.2))
  obtain ⟨d, hd, hne⟩ : ∃ d ∈ a.support, a d • G d.1 d.2.1 d.2.2 ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (ha.symm ▸ hv0 :)
  have hterm := h.smul_mem_of_sum_mem hA₁ hA₂ hA₃ a.support a (ha.symm ▸ hv :) d hd
  have hd0 : a d ≠ 0 := Finsupp.mem_support_iff.1 hd
  have hGd : G d.1 d.2.1 d.2.2 ∈ W := by
    simpa [smul_smul, inv_mul_cancel₀ hd0] using W.smul_mem (a d)⁻¹ hterm
  suffices hall : ∀ n : ℕ, ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = n → G x y z ∈ W →
      G 0 0 0 ∈ W from
    h.eq_top_of_origin_mem hB₁ hB₂ hB₃
      (hall (d.1 + d.2.1 + d.2.2) _ _ _ (by omega) (by omega) (by omega) (by push_cast; rfl) hGd)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hx hy hz hn hG
    rcases hz.lt_or_eq with hz' | rfl
    · exact ih (n - 1) (by omega) x y (z - 1) hx hy (by omega) (by omega)
        (h.lower_mem hA₁ hA₂ hB₃ hx hy hz' hG)
    rcases hy.lt_or_eq with hy' | rfl
    · exact ih (n - 1) (by omega) x (y - 1) 0 hx (by omega) le_rfl (by omega)
        (h.swap.lower_mem hA₁ hA₃ hB₂ hx le_rfl hy' hG)
    rcases hx.lt_or_eq with hx' | rfl
    · exact ih (n - 1) (by omega) (x - 1) 0 0 (by omega) le_rfl le_rfl (by omega)
        (h.rotate.lower_mem hA₂ hA₃ hB₁ le_rfl le_rfl hx' hG)
    exact hG

/-- A linear map that intertwines the six operators with others and is not zero at the origin is
injective. -/
theorem injective_of_intertwines {M : Type*} [AddCommGroup M] [Module K M] (f : V →ₗ[K] M)
    {T₁ T₂ T₃ S₁ S₂ S₃ : Module.End K M} (e₁ : f ∘ₗ A₁ = T₁ ∘ₗ f) (e₂ : f ∘ₗ A₂ = T₂ ∘ₗ f)
    (e₃ : f ∘ₗ A₃ = T₃ ∘ₗ f) (f₁ : f ∘ₗ B₁ = S₁ ∘ₗ f) (f₂ : f ∘ₗ B₂ = S₂ ∘ₗ f)
    (f₃ : f ∘ₗ B₃ = S₃ ∘ₗ f) (h0 : f (G 0 0 0) ≠ 0) : Function.Injective f := by
  have key : ∀ (Q : Module.End K V) (Q' : Module.End K M), f ∘ₗ Q = Q' ∘ₗ f →
      ∀ w ∈ LinearMap.ker f, Q w ∈ LinearMap.ker f := by
    intro Q Q' e w hw
    have := LinearMap.congr_fun e w
    simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hw, map_zero] at this
    exact LinearMap.mem_ker.2 this
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  refine h0 (LinearMap.mem_ker.1 ?_)
  rw [h.eq_top_of_stable (key _ _ e₁) (key _ _ e₂) (key _ _ e₃) (key _ _ f₁) (key _ _ f₂)
    (key _ _ f₃) hne]
  exact Submodule.mem_top

end IsPieriModel

end GenusTwoDAHA
