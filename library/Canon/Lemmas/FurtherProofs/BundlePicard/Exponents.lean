/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.PoleWords
import Canon.Lemmas.FurtherProofs.BundlePicard.WordFamilies

/-!
# The exponents of a character of words

The words whose simple pole at a point cancels depend on two numbers `α` and `β`.  A character of
words is a power of `1 + α β` at them, with one exponent for the point.  The exponents at the simple
zeros of a function sum to zero.

## Main results

* `HopfAlgebra.CellDatum.IsWordCharacter.exists_exponent`: **the exponent at a point.**
* `HopfAlgebra.CellDatum.IsWordCharacter.sum_exponent`: **the sum of the exponents.**
-/

noncomputable section

open TensorProduct LaurentSeries
open TorusFunctions (coord evalAt_coord evalAt_coord_inv)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {A S : Type} [CommRing A] [Algebra ℂ A]
  {ε : S → A →ₐ[ℂ] LaurentSeries ℂ} {φ : List (ι × A) → ℂˣ}

/-- The powers of all numbers determine the exponent. -/
theorem eq_of_forall_zpow_eq {m n : ℤ} (h : ∀ y : ℂˣ, y ^ m = y ^ n) : m = n := by
  have h1 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (h (Units.mk0 2 two_ne_zero))
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h1
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h1

/-- The coefficient of the last letter of a word whose simple pole cancels. -/
theorem neg_div_eq_inv_sub_one (y : ℂˣ) :
    -((y - 1 : ℂ) / (1 + (y - 1) * 1)) = ((y⁻¹ : ℂˣ) : ℂ) - 1 := by
  rw [mul_one, add_sub_cancel, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- A character has one exponent at two dual pairs at a point. -/
theorem IsWordCharacter.exists_exponent_of_isDualPair (hφ : D.IsWordCharacter ε φ) (i : ι) {s : S}
    {p z p' z' : A} (h : IsDualPair ε s p z) (h' : IsDualPair ε s p' z') : ∃ n : ℤ, ∀ y : ℂˣ,
      φ (D.poleWord i p z (y - 1) 1) = y ^ n ∧ φ (D.poleWord i p' z' (y - 1) 1) = y ^ n := by
  have h1 := h.coeff_mul_coeff
  have h2 := h'.coeff_mul_coeff
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ, (ε s p').coeff (-1) = c * (ε s p).coeff (-1) :=
    ⟨Units.mk0 _ (mul_ne_zero (left_ne_zero_of_mul_eq_one h2) (right_ne_zero_of_mul_eq_one h1)),
      by rw [Units.val_mk0, mul_assoc, mul_comm ((ε s z).coeff 1), h1, mul_one]⟩
  set q := p' - (c : ℂ) • p with hq
  set d := z' - ((c⁻¹ : ℂˣ) : ℂ) • z with hd
  have hq0 : ε s q ∈ degreeGE 0 := fun m hm => by
    rw [hq, map_sub, HahnSeries.coeff_sub, coeff_algHom_smul]
    rcases (by omega : m = -1 ∨ m < -1) with rfl | h3
    · rw [hc, sub_self]
    · rw [h'.pole_mem m h3, h.pole_mem m h3, mul_zero, sub_zero]
  have hd0 : ε s d ∈ degreeGE 2 := fun m hm => by
    rw [hd, map_sub, HahnSeries.coeff_sub, coeff_algHom_smul]
    rcases (by omega : m = 1 ∨ m < 1) with rfl | h3
    · rw [hc] at h2
      rw [sub_eq_zero, ← Units.mul_right_inj c, Units.mul_inv_cancel_left]
      linear_combination (ε s z).coeff 1 * h2 - (c * (ε s z').coeff 1) * h1
    · rw [h'.zero_mem m h3, h.zero_mem m h3, mul_zero, sub_zero]
  let P (y : Fin 3 → ℂˣ) : A := (y 1 : ℂ) • p + (y 2 - 1 : ℂ) • q
  let Z (y : Fin 3 → ℂˣ) : A := ((y 1)⁻¹ : ℂˣ).val • z + (y 2 - 1 : ℂ) • d
  have hPZ (y : Fin 3 → ℂˣ) : IsDualPair ε s (P y) (Z y) := by
    refine isDualPair_of_coeff (map_add (ε s) _ _ ▸ add_mem (algHom_smul_mem_degreeGE _ h.pole_mem)
      (algHom_smul_mem_degreeGE _ (degreeGE_anti (by norm_num) hq0))) (map_add (ε s) _ _ ▸ add_mem
      (algHom_smul_mem_degreeGE _ h.zero_mem)
      (algHom_smul_mem_degreeGE _ (degreeGE_anti (by norm_num) hd0))) ?_ fun s' hs' => ?_
    · rw [map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_algHom_smul,
        coeff_algHom_smul, coeff_algHom_smul, coeff_algHom_smul, hq0 _ (by norm_num),
        hd0 _ (by norm_num), mul_zero, add_zero, add_zero, mul_mul_mul_comm, h1, Units.mul_inv,
        one_mul]
    · have h3 := h.mem_of_ne s' hs'
      have h4 := h'.mem_of_ne s' hs'
      simp only [P, Z, hq, hd, map_add, map_sub, smul_sub]
      exact ⟨add_mem (algHom_smul_mem_degreeGE _ h3.1) (sub_mem (algHom_smul_mem_degreeGE _ h4.1)
        (algHom_smul_mem_degreeGE _ (algHom_smul_mem_degreeGE _ h3.1))),
        add_mem (algHom_smul_mem_degreeGE _ h3.2) (sub_mem (algHom_smul_mem_degreeGE _ h4.2)
        (algHom_smul_mem_degreeGE _ (algHom_smul_mem_degreeGE _ h3.2)))⟩
  let t (j : Fin 3) : TorusFunctions (Fin 3) := (coord j : (TorusFunctions (Fin 3))ˣ)
  let t' (j : Fin 3) : TorusFunctions (Fin 3) := ((coord j)⁻¹ : (TorusFunctions (Fin 3))ˣ)
  obtain ⟨k, m, hm⟩ := hφ.exists_monomial (σ := Fin 3)
    (w := [(i, ((t 0 - 1) * t 1) ⊗ₜ p + ((t 0 - 1) * (t 2 - 1)) ⊗ₜ q),
      (D.opp i, t' 1 ⊗ₜ z + (t 2 - 1) ⊗ₜ d),
      (i, ((t' 0 - 1) * t 1) ⊗ₜ p + ((t' 0 - 1) * (t 2 - 1)) ⊗ₜ q)])
    (v := fun y => D.poleWord i (P y) (Z y) (y 0 - 1) 1) (fun y => by
      simp only [List.map_cons, List.map_nil, Prod.map, id, map_add, evalParam_tmul, map_mul,
        map_sub, map_one, t, t', evalAt_coord, evalAt_coord_inv, poleWord, neg_div_eq_inv_sub_one,
        P, Z, smul_add, smul_smul, one_mul])
    fun y => isRegularWord_poleWord (hPZ y) i (by simp)
  have hk (x y : ℂˣ) : k * (x ^ m 1 * y ^ m 2) = 1 := by
    have h3 := hm ![1, x, y]
    rw [hφ.eq_one_of_mem fun r hr s' => ?_, Fin.prod_univ_three] at h3
    · simpa using h3.symm
    · have h4 := hPZ ![1, x, y]
      have h5 : ε s' (Z ![1, x, y]) ∈ degreeGE 0 := by
        by_cases hs' : s' = s
        · exact hs' ▸ degreeGE_anti (by norm_num) h4.zero_mem
        · exact (h4.mem_of_ne s' hs').2
      simp only [poleWord, List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain rfl | rfl | rfl := hr
      · simp [zero_mem]
      · exact algHom_smul_mem_degreeGE _ h5
      · simp [zero_mem]
  have h3 (u x y : ℂˣ) :
      φ (D.poleWord i (P ![u, x, y]) (Z ![u, x, y]) (u - 1) 1) = u ^ m 0 := by
    refine (hm ![u, x, y]).trans ?_
    rw [Fin.prod_univ_three, ← mul_one (u ^ m 0), ← hk x y]
    simp only [Matrix.cons_val]
    ac_rfl
  refine ⟨m 0, fun y => ⟨by simpa [P, Z] using h3 y 1 1, ?_⟩⟩
  have h4 : P ![y, c, Units.mk0 2 two_ne_zero] = p' := by
    simp only [P, Matrix.cons_val, Units.val_mk0, hq]
    norm_num
  have h5 : Z ![y, c, Units.mk0 2 two_ne_zero] = z' := by
    simp only [Z, Matrix.cons_val, Units.val_mk0, hd]
    norm_num
  rw [← h3 y c (Units.mk0 2 two_ne_zero), h4, h5]

/-- **The exponent of a character at a point**: its values at the words whose simple pole cancels
are the powers of `1 + α β`, with one exponent. -/
theorem IsWordCharacter.exists_exponent (hφ : D.IsWordCharacter ε φ) (i : ι) (s : S) :
    ∃ n : ℤ, ∀ {p z : A}, IsDualPair ε s p z → ∀ (α β : ℂ) (h : 1 + α * β ≠ 0),
      φ (D.poleWord i p z α β) = Units.mk0 _ h ^ n := by
  by_cases h0 : ∃ p z, IsDualPair ε s p z
  swap
  · exact ⟨0, fun {p z} h => (h0 ⟨p, z, h⟩).elim⟩
  obtain ⟨p₀, z₀, h0⟩ := h0
  obtain ⟨n, hn⟩ := hφ.exists_exponent_of_isDualPair i h0 h0
  refine ⟨n, fun {p z} h α β hαβ => ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    rw [show Units.mk0 (1 + α * 0) hαβ = 1 from Units.ext (by simp), one_zpow]
    refine hφ.eq_one_of_scale fun s' => ?_
    have h1 : D.word ((D.poleWord i p z α 0).map
        (Prod.map id fun a => (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] a)) = 1 := by
      simp [poleWord, word, x_zero, ← x_add, tmul_neg]
    rw [h1, map_one]
    exact one_mem _
  · have h1 : IsDualPair ε s (β⁻¹ • p) (β • z) := by
      refine isDualPair_of_coeff (algHom_smul_mem_degreeGE _ h.pole_mem)
        (algHom_smul_mem_degreeGE _ h.zero_mem) ?_ fun s' hs' =>
        ⟨algHom_smul_mem_degreeGE _ (h.mem_of_ne s' hs').1,
          algHom_smul_mem_degreeGE _ (h.mem_of_ne s' hs').2⟩
      rw [coeff_algHom_smul, coeff_algHom_smul, mul_mul_mul_comm, inv_mul_cancel₀ hβ, one_mul,
        h.coeff_mul_coeff]
    have h2 : D.poleWord i p z α β =
        D.poleWord i (β⁻¹ • p) (β • z) (Units.mk0 _ hαβ - 1) 1 := by
      simp only [poleWord, Units.val_mk0, smul_smul, add_sub_cancel_left, mul_one, one_mul,
        mul_inv_cancel_right₀ hβ, neg_mul, div_mul_eq_mul_div]
    obtain ⟨m, hm⟩ := hφ.exists_exponent_of_isDualPair i h0 h1
    rw [h2, (hm _).2, ← (hm _).1, (hn _).1]

/-- A root element at a unit between two opposite ones. -/
theorem x_mul_x_opp_mul_x {R : Type*} [CommRing R] [Algebra ℂ R] (i : ι) (a u : Rˣ) :
    D.x i ((u - 1 : R) * ↑a⁻¹) * D.x (D.opp i) (a : R) * D.x i ((↑u⁻¹ - 1 : R) * ↑a⁻¹) =
      D.x (D.opp i) (↑u⁻¹ * a : R) * D.cotor i u := by
  have h1 := D.x_neg_eq i (u⁻¹ * a)
  have h2 := D.cotor_x i u (↑u⁻¹ * ↑a⁻¹)
  have h3 : (u : R) ^ 2 * (↑u⁻¹ * ↑a⁻¹) = ↑(u⁻¹ * a)⁻¹ := by
    rw [mul_inv, inv_inv, sq, mul_assoc, Units.mul_inv_cancel_left, Units.val_mul]
  have h4 : -(u⁻¹ * a)⁻¹ * u⁻¹ = -a⁻¹ := by
    rw [mul_inv, inv_inv, neg_mul, mul_comm u, mul_inv_cancel_right]
  have h5 : (u - 1 : R) * ↑a⁻¹ + ↑a⁻¹ = ↑(u⁻¹ * a)⁻¹ := by
    rw [mul_inv, inv_inv, Units.val_mul]
    ring
  have h6 : (↑a⁻¹ : R) + (↑u⁻¹ - 1 : R) * ↑a⁻¹ = ↑u⁻¹ * ↑a⁻¹ := by ring
  rw [h3, mul_inv_eq_iff_eq_mul] at h2
  rw [D.x_neg_eq i a, ← Units.val_mul, h1, mul_assoc _ (D.x i _) (D.cotor i u), ← h2,
    ← mul_assoc _ (D.cotor i u), mul_assoc _ (D.w i) (D.cotor i u), w_cotor, ← h4, cotor_mul,
    ← h5, ← h6, x_add, x_add]
  simp only [mul_assoc]

/-- The word of three letters with a unit in the middle is equivalent to a word of constants and of
multiples of the unit. -/
theorem exists_word_eq_of_unit (i : ι) (a : Aˣ) (x : ℂˣ) :
    ∃ r : List (ι × A), (∀ q ∈ r, ∃ c : ℂ, q.2 = algebraMap ℂ A c ∨ q.2 = c • (a : A)) ∧
      D.word r = D.word [(i, (x - 1 : ℂ) • (↑a⁻¹ : A)), (D.opp i, (a : A)),
        (i, (((x⁻¹ : ℂˣ) : ℂ) - 1) • (↑a⁻¹ : A))] := by
  let u : Aˣ := Units.map (algebraMap ℂ A : ℂ →* A) x
  refine ⟨[(D.opp i, ↑u⁻¹ * (a : A)), (i, (u : A)), (D.opp i, -(↑u⁻¹ : A)), (i, (u : A)), (i, -1),
    (D.opp i, 1), (i, -1)], ?_, ?_⟩
  · have h1 : (↑u⁻¹ : A) = algebraMap ℂ A ↑x⁻¹ := rfl
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hq
    · exact ⟨↑x⁻¹, Or.inr (by rw [h1, Algebra.smul_def])⟩
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨-↑x⁻¹, Or.inl (by rw [h1, map_neg])⟩
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨-1, Or.inl (by simp)⟩
    · exact ⟨1, Or.inl (by simp)⟩
    · exact ⟨-1, Or.inl (by simp)⟩
  · have h1 : (D.w i : Points ℂ H A)⁻¹ = D.x i (-1) * D.x (D.opp i) 1 * D.x i (-1) := by
      rw [w, mul_inv_rev, mul_inv_rev, x_inv, x_inv, neg_neg, mul_assoc]
    have h2 := D.x_mul_x_opp_mul_x i a u
    rw [← mul_inv_cancel_right (D.cotor i u) (D.w i), ← x_mul_x_mul_x, h1] at h2
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Algebra.smul_def, map_sub, map_one]
    simp only [mul_assoc] at h2
    exact h2.symm

/-- **The sum of the exponents** of a character at the simple zeros of a function `a` is zero, if
`a` has no other zeros and the character is `1` at the relations. -/
theorem IsWordCharacter.sum_exponent (hφ : D.IsWordCharacter ε φ)
    (hrel : ∀ w, D.word w = 1 → φ w = 1) (i : ι) {n : S → ℤ}
    (hn : ∀ (s : S) (p z : A), IsDualPair ε s p z → ∀ (α β : ℂ) (h : 1 + α * β ≠ 0),
      φ (D.poleWord i p z α β) = Units.mk0 _ h ^ n s) {F : Finset S} {b : S → A} {a : A}
    (hb : ∀ s ∈ F, IsDualPair ε s (b s) a) (hab : a * ∑ s ∈ F, b s = 1) :
    ∑ s ∈ F, n s = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rfl
  have ha (s : S) : ε s a ∈ degreeGE 0 := by
    by_cases hs : s = s₀
    · exact hs ▸ degreeGE_anti (by norm_num) (hb s₀ hs₀).zero_mem
    · exact ((hb s₀ hs₀).mem_of_ne s hs).2
  have hbs {s s' : S} (hs : s ∈ F) (h : s' ≠ s) : ε s' (b s) ∈ degreeGE 0 :=
    ((hb s hs).mem_of_ne s' h).1
  let t (j : F) : TorusFunctions F := (coord j : (TorusFunctions F)ˣ)
  let t' (j : F) : TorusFunctions F := ((coord j)⁻¹ : (TorusFunctions F)ˣ)
  let v (y : F → ℂˣ) : List (ι × A) := [(i, ∑ s : F, (y s - 1 : ℂ) • b s), (D.opp i, a),
    (i, ∑ s : F, (((y s)⁻¹ : ℂˣ) - 1 : ℂ) • b s)]
  have hv (y : F → ℂˣ) : D.IsRegularWord ε (v y) := fun s => by
    by_cases hs : s ∈ F
    · have h1 (c : F → ℂ) : ε s (∑ s : F, c s • b s) ∈ degreeGE (-1) := by
        rw [map_sum]
        refine sum_mem fun s' _ => algHom_smul_mem_degreeGE _ ?_
        by_cases h : s = s'
        · exact h ▸ (hb s hs).pole_mem
        · exact degreeGE_anti (by norm_num) (hbs s'.2 h)
      refine pointsMap_word_mem_range_of_pole (y ⟨s, hs⟩).ne_zero (h1 _) (hb s hs).zero_mem ?_ ?_
      · rw [← neg_add_cancel (1 : ℤ), coeff_mul_add (h1 _) (hb s hs).zero_mem, map_sum,
          HahnSeries.coeff_sum, Finset.sum_eq_single ⟨s, hs⟩ (fun s' _ h => ?_) (by simp),
          coeff_algHom_smul, mul_assoc, (hb s hs).coeff_mul_coeff, mul_one, add_sub_cancel]
        rw [coeff_algHom_smul, hbs s'.2 (fun h' => h (Subtype.ext h'.symm)) _ (by norm_num),
          mul_zero]
      · rw [Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
        refine sum_mem fun s' _ => ?_
        by_cases h : s = s'
        · subst h
          rw [smul_smul, ← add_smul, mul_sub, Units.val_inv_eq_inv_val,
            inv_mul_cancel₀ (y s').ne_zero]
          simp [zero_mem]
        · rw [map_add]
          exact add_mem (algHom_smul_mem_degreeGE _ (hbs s'.2 h))
            (algHom_smul_mem_degreeGE _ (algHom_smul_mem_degreeGE _ (hbs s'.2 h)))
    · have h1 (c : F → ℂ) : ε s (∑ s : F, c s • b s) ∈ degreeGE 0 := by
        rw [map_sum]
        exact sum_mem fun s' _ => algHom_smul_mem_degreeGE _ (hbs s'.2 fun h => hs (h ▸ s'.2))
      refine pointsMap_word_mem_range fun q hq => ?_
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain rfl | rfl | rfl := hq
      exacts [h1 _, ha s, h1 _]
  obtain ⟨k, m, hm⟩ := hφ.exists_monomial (σ := F) (v := v)
    (w := [(i, ∑ s : F, (t s - 1) ⊗ₜ b s), (D.opp i, 1 ⊗ₜ a), (i, ∑ s : F, (t' s - 1) ⊗ₜ b s)])
    (fun y => by
      simp only [List.map_cons, List.map_nil, Prod.map, id, map_sum, evalParam_tmul, map_sub,
        map_one, t, t', evalAt_coord, evalAt_coord_inv, one_smul, v]) hv
  have hk : k = 1 := by
    have h1 := hm 1
    rw [hφ.eq_one_of_mem fun q hq s => ?_] at h1
    · simpa using h1.symm
    · simp only [v, Pi.one_apply, Units.val_one, inv_one, sub_self, zero_smul,
        Finset.sum_const_zero, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain rfl | rfl | rfl := hq
      exacts [(_root_.map_zero (ε s)).symm ▸ zero_mem _, ha s,
        (_root_.map_zero (ε s)).symm ▸ zero_mem _]
  have hms (s : F) : m s = n s := eq_of_forall_zpow_eq fun x => by
    classical
    have h1 : v (Pi.mulSingle s x) = D.poleWord i (b s) a (x - 1) 1 := by
      have h2 (f : ℂˣ → ℂ) (hf : f 1 = 0) :
          ∑ s' : F, f (Pi.mulSingle (M := fun _ : F => ℂˣ) s x s') • b s' = f x • b s := by
        rw [Finset.sum_eq_single s (fun s' _ h => ?_) (by simp), Pi.mulSingle_eq_same]
        rw [Pi.mulSingle_eq_of_ne h, hf, zero_smul]
      simp only [v, poleWord, one_smul]
      rw [h2 (fun y => y - 1) (by simp), h2 (fun y => ((y⁻¹ : ℂˣ) : ℂ) - 1) (by simp),
        neg_div_eq_inv_sub_one]
    have h3 : 1 + (x - 1 : ℂ) * 1 ≠ 0 := by simp
    have h4 := hn s _ _ (hb s s.2) (x - 1) 1 h3
    rw [show Units.mk0 _ h3 = x from Units.ext (by simp), ← h1, hm, hk, one_mul] at h4
    rw [← h4, Finset.prod_eq_single s (fun s' _ h => ?_) (by simp), Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne h, one_zpow]
  refine eq_of_forall_zpow_eq fun x => ?_
  have h1 : x ^ ∑ s ∈ F, n s = φ (v fun _ => x) := by
    rw [hm, hk, one_mul, ← Finset.sum_coe_sort]
    simp only [hms]
    exact (congrArg (zpowersHom ℂˣ x) (ofAdd_sum _ _)).trans (map_prod _ _ _)
  obtain ⟨r, hr, h2⟩ := exists_word_eq_of_unit (D := D) i
    (⟨a, ∑ s ∈ F, b s, hab, mul_comm a _ ▸ hab⟩ : Aˣ) x
  have h3 : D.word r = D.word (v fun _ => x) := by
    rw [h2]
    simp only [v, ← Finset.smul_sum, Finset.sum_coe_sort F b]
    rfl
  have h4 : ∀ q ∈ inverseWord r, ∀ s, ε s q.2 ∈ degreeGE 0 := fun q hq s => by
    obtain ⟨p, hp, rfl⟩ := mem_inverseWord.1 hq
    rw [map_neg]
    refine neg_mem ?_
    obtain ⟨c, hc | hc⟩ := hr p hp
    · rw [hc, AlgHom.commutes]
      exact algebraMap_mem_degreeGE c
    · rw [hc]
      exact algHom_smul_mem_degreeGE c (ha s)
  have h5 := hrel (v (fun _ => x) ++ inverseWord r)
    (by rw [word_append, word_inverseWord, h3, mul_inv_cancel])
  rw [hφ.map_append (hv _) fun s => pointsMap_word_mem_range fun q hq => h4 q hq s,
    hφ.eq_one_of_mem h4, mul_one] at h5
  rw [h1, h5, zpow_zero]

end HopfAlgebra.CellDatum
