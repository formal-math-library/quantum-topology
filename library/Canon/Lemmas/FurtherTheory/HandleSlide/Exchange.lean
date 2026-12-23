/-
The slides which exchange two blocks of handles.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Compose
import Canon.Lemmas.FurtherTheory.HandleSlide.Sum

/-!
# Exchanges of blocks of handles

In a row of `n` handles, the `s` handles after the first `a` pass in front of the next `t`.  Up to
equivalence of mapping cylinders, passing two blocks in turn is passing both of them at once, and
two blocks that pass in turn pass together.

## Main definitions

* `FurtherTheory.exchangePlaces n a s t`: the path of the handles.

## Main results

* `FurtherTheory.SlidesAlong.exchange_trans`, `FurtherTheory.SlidesAlong.exchange_trans'`.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

/-- The places of `n` handles while the `s` handles after the first `a` pass in front of the next
`t`, at the depth `h`, when the part `m` of the way is done. -/
def exchangeAt (n a s t : ℕ) (m h : ℝ) (i : Fin n) : ℝ × ℝ :=
  if a ≤ i ∧ (i : ℕ) < a + s then ((i : ℕ) + t * m, -h)
  else if a + s ≤ i ∧ (i : ℕ) < a + s + t then ((i : ℕ) - s * m, 0)
  else ((i : ℕ), 0)

variable {n a s t : ℕ}

/-- Two handles of a row which are not to be exchanged stay in their order. -/
theorem add_one_le_exchangeAt {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (h : ℝ) {i j : Fin n} (hij : i < j)
    (hst : ¬ ((a ≤ i ∧ (i : ℕ) < a + s) ∧ a + s ≤ j ∧ (j : ℕ) < a + s + t)) :
    (exchangeAt n a s t m h i).1 + 1 ≤ (exchangeAt n a s t m h j).1 := by
  have hij' : (i : ℕ) < j := hij
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij'
  have hs : 0 ≤ (s : ℝ) * m := mul_nonneg (Nat.cast_nonneg s) hm.1
  have ht : 0 ≤ (t : ℝ) * m := mul_nonneg (Nat.cast_nonneg t) hm.1
  have hs' : (s : ℝ) * m ≤ s := mul_le_of_le_one_right (Nat.cast_nonneg s) hm.2
  have ht' : (t : ℝ) * m ≤ t := mul_le_of_le_one_right (Nat.cast_nonneg t) hm.2
  have hN : ∀ r : ℕ, (i : ℕ) + r + 1 ≤ j → ((i : ℕ) : ℝ) + r + 1 ≤ (j : ℕ) :=
    fun r hr => by exact_mod_cast hr
  unfold exchangeAt
  split_ifs <;> first
    | exact absurd ⟨‹_›, ‹_›⟩ hst
    | (exfalso; omega)
    | (dsimp only; linarith)
    | (have := hN t (by omega); dsimp only; linarith)
    | (have := hN s (by omega); dsimp only; linarith)

/-- **An exchange keeps the handles apart**, also when they stand in another order `π` at first. -/
theorem exchangeAt_comp_mem_blockPlaces {b : Fin n → ℤ} {π : Equiv.Perm (Fin n)}
    (hn : a + s + t ≤ n) {m h : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hh : h ∈ Icc (0 : ℝ) (1 / 2))
    (hmh : m = 0 ∨ m = 1 ∨ h = 1 / 2)
    (h1 : ∀ i j, i < j → π j < π i → b i < b j ∧
      ¬ ((a ≤ π j ∧ (π j : ℕ) < a + s) ∧ a + s ≤ π i ∧ (π i : ℕ) < a + s + t))
    (h2 : ∀ i j, i < j → (a ≤ π i ∧ (π i : ℕ) < a + s) → (a + s ≤ π j ∧ (π j : ℕ) < a + s + t) →
      b i < b j) :
    (fun i => exchangeAt n a s t m h (π i)) ∈ blockPlaces b := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · dsimp only
    generalize π i = i
    have hs : 0 ≤ (s : ℝ) * m := mul_nonneg (Nat.cast_nonneg s) hm.1
    have ht : 0 ≤ (t : ℝ) * m := mul_nonneg (Nat.cast_nonneg t) hm.1
    have hs' : (s : ℝ) * m ≤ s := mul_le_of_le_one_right (Nat.cast_nonneg s) hm.2
    have ht' : (t : ℝ) * m ≤ t := mul_le_of_le_one_right (Nat.cast_nonneg t) hm.2
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hi1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    unfold exchangeAt
    split_ifs with hi hi'
    · have hN : ((i : ℕ) : ℝ) + t + 1 ≤ n := by exact_mod_cast (by omega : (i : ℕ) + t + 1 ≤ n)
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        (abs_neg h).trans_le ((abs_of_nonneg hh.1).trans_le hh.2)⟩
    · have hN : (s : ℝ) ≤ (i : ℕ) := by exact_mod_cast (by omega : s ≤ (i : ℕ))
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, abs_zero.trans_le h12⟩
    · exact ⟨⟨hi0, by dsimp only; linarith⟩, abs_zero.trans_le h12⟩
  · rcases lt_or_gt_of_ne (fun e => hij.ne (π.injective e) : π i ≠ π j) with hlt | hlt
    · by_cases hst : (a ≤ π i ∧ (π i : ℕ) < a + s) ∧ a + s ≤ π j ∧ (π j : ℕ) < a + s + t
      · have hj : ¬ (a ≤ π j ∧ (π j : ℕ) < a + s) := fun h => by omega
        have h3 : ((π i : ℕ) : ℝ) + 1 ≤ (π j : ℕ) := by exact_mod_cast hlt
        have h4 : ((π j : ℕ) : ℝ) + 1 ≤ (π i : ℕ) + s + t := by
          exact_mod_cast (by omega : (π j : ℕ) + 1 ≤ π i + s + t)
        simp only [exchangeAt, if_pos hst.1, if_neg hj, if_pos hst.2]
        rcases hmh with rfl | rfl | rfl
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h2 i j hij hst.1 hst.2, Or.inl (by linarith)⟩
        · exact Or.inr ⟨h2 i j hij hst.1 hst.2, Or.inr (by norm_num)⟩
      · exact Or.inl (by linarith [add_one_le_exchangeAt hm h hlt hst])
    · exact Or.inr ⟨(h1 i j hij hlt).1, Or.inl (by
        linarith [add_one_le_exchangeAt hm h hlt (h1 i j hij hlt).2])⟩

theorem partTime_mem (k : ℕ) (τ : I) : partTime k τ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem partTime_one_cases (τ : I) : partTime 1 τ = 0 ∨ partTime 1 τ = 1 ∨
    partTime 0 τ = 1 ∧ partTime 2 τ = 0 := by
  simp only [partTime, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rcases le_total (3 * (τ : ℝ)) 1 with h | h
  · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
  · rcases le_total (3 * (τ : ℝ)) 2 with h' | h'
    · refine Or.inr (Or.inr ⟨?_, max_eq_left ((min_le_right _ _).trans (by linarith))⟩)
      rw [min_eq_left h, max_eq_right zero_le_one]
    · refine Or.inr (Or.inl ?_)
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem partTime_anti {k l : ℕ} (h : k ≤ l) (τ : I) : partTime l τ ≤ partTime k τ := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- The path along which, of `n` handles, the `s` after the first `a` pass in front of the next
`t`. -/
def exchangePlaces (n a s t : ℕ) (τ : I) : Fin n → ℝ × ℝ :=
  exchangeAt n a s t (partTime 1 τ) ((partTime 0 τ - partTime 2 τ) / 2)

/-- The order of the handles after the exchange. -/
def exchangeOrder (hn : a + s + t ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨if a ≤ i ∧ (i : ℕ) < a + s then i + t
    else if a + s ≤ i ∧ (i : ℕ) < a + s + t then i - s else i, by split_ifs <;> omega⟩
  invFun i := ⟨if a ≤ i ∧ (i : ℕ) < a + t then i + s
    else if a + t ≤ i ∧ (i : ℕ) < a + t + s then i - t else i, by split_ifs <;> omega⟩
  left_inv i := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv i := Fin.ext (by dsimp only; split_ifs <;> omega)

theorem exchangePlaces_zero : exchangePlaces n a s t 0 = rowPlaces (Equiv.refl _) := by
  have h : ∀ k, partTime k 0 = 0 := fun k => max_eq_left ((min_le_right _ _).trans (by simp))
  funext i
  simp only [exchangePlaces, exchangeAt, rowPlaces, h]
  split_ifs <;> simp

theorem exchangePlaces_one (hn : a + s + t ≤ n) :
    exchangePlaces n a s t 1 = rowPlaces (exchangeOrder hn) := by
  have h : ∀ k, k ≤ 2 → partTime k 1 = 1 := fun k hk => by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    rw [partTime, min_eq_left (by norm_num; linarith), max_eq_right zero_le_one]
  funext i
  simp only [exchangePlaces, exchangeAt, rowPlaces, exchangeOrder, h 0 (by norm_num),
    h 1 (by norm_num), h 2 le_rfl, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · simp
  · rw [Nat.cast_sub (by omega)]
    simp
  · rfl

theorem continuous_exchangePlaces : Continuous (exchangePlaces n a s t) := by
  have h : ∀ k, Continuous (partTime k) := fun k => by
    unfold partTime
    fun_prop
  refine continuous_pi fun i => ?_
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold exchangePlaces exchangeAt
  split_ifs <;> fun_prop

/-- An exchange takes place in the places of blocks, also when the handles stand in another order
`π` at first. -/
theorem exchangePlaces_comp_mem {b : Fin n → ℤ} {π : Equiv.Perm (Fin n)} (hn : a + s + t ≤ n)
    (h1 : ∀ i j, i < j → π j < π i → b i < b j ∧
      ¬ ((a ≤ π j ∧ (π j : ℕ) < a + s) ∧ a + s ≤ π i ∧ (π i : ℕ) < a + s + t))
    (h2 : ∀ i j, i < j → (a ≤ π i ∧ (π i : ℕ) < a + s) → (a + s ≤ π j ∧ (π j : ℕ) < a + s + t) →
      b i < b j) (τ : I) :
    (fun i => exchangePlaces n a s t τ (π i)) ∈ blockPlaces b := by
  have h := partTime_anti (show 0 ≤ 2 by norm_num) τ
  refine exchangeAt_comp_mem_blockPlaces hn (partTime_mem 1 τ) ⟨by linarith, ?_⟩ ?_ h1 h2
  · linarith [(partTime_mem 0 τ).2, (partTime_mem 2 τ).1]
  · exact (partTime_one_cases τ).imp_right (Or.imp_right fun h => by rw [h.1, h.2, sub_zero])

/-- An exchange takes place in the places of blocks, when the handles that pass are in earlier
blocks than those that are passed. -/
theorem exchangePlaces_mem {b : Fin n → ℤ} (hn : a + s + t ≤ n)
    (hb : ∀ i j : Fin n, (i : ℕ) < a + s → a + s ≤ j → b i < b j) (τ : I) :
    exchangePlaces n a s t τ ∈ blockPlaces b :=
  exchangePlaces_comp_mem (π := Equiv.refl _) hn (fun _ _ h h' => absurd h h'.not_gt)
    (fun i j _ h h' => hb i j h.2 h'.1) τ

/-- Two paths in the places of blocks, one after the other. -/
theorem joinPlaces_mem {b : Fin n → ℤ} {π : Equiv.Perm (Fin n)} {P P' : I → Fin n → ℝ × ℝ}
    (h : ∀ τ, P τ ∈ blockPlaces b) (h' : ∀ τ, (fun i => P' τ (π i)) ∈ blockPlaces b) (τ : I) :
    joinPlaces π P P' τ ∈ blockPlaces b := by
  by_cases hτ : (τ : ℝ) ≤ 1 / 2
  · rw [show joinPlaces π P P' τ = P _ from funext fun i => if_pos hτ]
    exact h _
  · rw [show joinPlaces π P P' τ = fun i => P' _ (π i) from funext fun i => if_neg hτ]
    exact h' _

theorem joinPlaces_one (π : Equiv.Perm (Fin n)) (P P' : I → Fin n → ℝ × ℝ) :
    joinPlaces π P P' 1 = fun i => P' 1 (π i) := funext fun i => by
  have e : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : I) - 1) = 1 :=
    projIcc_of_right_le _ (by norm_num)
  rw [joinPlaces, if_neg (by norm_num), e]

variable {r : ℕ} {φ ψ χ : standardSurface n ≃ₜ standardSurface n}

/-- **Passing two blocks in turn** is passing both of them. -/
theorem SlidesAlong.exchange_trans (hφ : SlidesAlong (exchangePlaces n a s t) φ)
    (hψ : SlidesAlong (exchangePlaces n (a + t) s r) ψ)
    (hχ : SlidesAlong (exchangePlaces n a s (t + r)) χ) (hn : a + s + t + r ≤ n) :
    (Cobordism.mappingCylinder (φ.trans ψ).symm (hφ.fixesRim.trans hψ.fixesRim).symm).Equivalent
      (Cobordism.mappingCylinder χ.symm hχ.fixesRim.symm) := by
  have h1 : a + s + t ≤ n := by omega
  have h2 : a + t + s + r ≤ n := by omega
  have h3 : a + s + (t + r) ≤ n := by omega
  refine (hφ.trans hψ (exchangePlaces_one h1)).equivalent hχ (π := exchangeOrder h3)
    (b := fun i => if (i : ℕ) < a + s then 0 else 1) (fun i => by split_ifs <;> norm_num)
    (joinPlaces_mem (exchangePlaces_mem h1 fun i j hi hj => ?_) (exchangePlaces_comp_mem h2 ?_ ?_))
    (exchangePlaces_mem h3 fun i j hi hj => ?_) ?_ (exchangePlaces_one h3)
  · rw [if_pos hi, if_neg (by omega)]
    norm_num
  · intro i j h h'
    simp only [exchangeOrder, Equiv.coe_fn_mk, Fin.lt_def] at h h' ⊢
    split_ifs at h' ⊢ <;> omega
  · intro i j h h' h''
    simp only [exchangeOrder, Equiv.coe_fn_mk, Fin.lt_def] at h h' h'' ⊢
    split_ifs at h' h'' ⊢ <;> omega
  · rw [if_pos (by omega), if_neg (by omega)]
    norm_num
  · rw [joinPlaces_one, exchangePlaces_one h2]
    funext i
    refine Prod.ext (congrArg (Nat.cast : ℕ → ℝ) ?_) rfl
    simp only [exchangeOrder, Equiv.coe_fn_mk]
    split_ifs <;> omega

/-- **Two blocks passing in turn** pass together. -/
theorem SlidesAlong.exchange_trans' (hφ : SlidesAlong (exchangePlaces n (a + s) t r) φ)
    (hψ : SlidesAlong (exchangePlaces n a s r) ψ)
    (hχ : SlidesAlong (exchangePlaces n a (s + t) r) χ) (hn : a + s + t + r ≤ n) :
    (Cobordism.mappingCylinder (φ.trans ψ).symm (hφ.fixesRim.trans hψ.fixesRim).symm).Equivalent
      (Cobordism.mappingCylinder χ.symm hχ.fixesRim.symm) := by
  have h2 : a + s + r ≤ n := by omega
  have h3 : a + (s + t) + r ≤ n := by omega
  refine (hφ.trans hψ (exchangePlaces_one hn)).equivalent hχ (π := exchangeOrder h3)
    (b := fun i => if (i : ℕ) < a + s + t then 0 else 1) (fun i => by split_ifs <;> norm_num)
    (joinPlaces_mem (exchangePlaces_mem hn fun i j hi hj => ?_) (exchangePlaces_comp_mem h2 ?_ ?_))
    (exchangePlaces_mem h3 fun i j hi hj => ?_) ?_ (exchangePlaces_one h3)
  · rw [if_pos hi, if_neg (by omega)]
    norm_num
  · intro i j h h'
    simp only [exchangeOrder, Equiv.coe_fn_mk, Fin.lt_def] at h h' ⊢
    split_ifs at h' ⊢ <;> omega
  · intro i j h h' h''
    simp only [exchangeOrder, Equiv.coe_fn_mk, Fin.lt_def] at h h' h'' ⊢
    split_ifs at h' h'' ⊢ <;> omega
  · rw [if_pos (by omega), if_neg (by omega)]
    norm_num
  · rw [joinPlaces_one, exchangePlaces_one h2]
    funext i
    refine Prod.ext (congrArg (Nat.cast : ℕ → ℝ) ?_) rfl
    simp only [exchangeOrder, Equiv.coe_fn_mk]
    split_ifs <;> omega

end FurtherTheory

end
