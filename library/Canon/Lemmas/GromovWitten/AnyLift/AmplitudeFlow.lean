/-
The flow of amplitudes with marked points in the weights of the torus.
-/
import Canon.Lemmas.GromovWitten.AnyLift.FlowTerms

/-!
# The flow of amplitudes with marked points

The derivative of the amplitude of flags `L` and marked points `k` in the weights of the torus is a
linear combination of amplitudes of the same flags with one or two marked points more or one marked
point raised, of the amplitude times a sum over its flags, and of the amplitude times a series that
does not depend on `L` and `k`.

## Main results

* `GromovWitten.AnyLift.amplitudeFlow_map`: the terms as amplitudes.
* `GromovWitten.AnyLift.coeff_coeffDerivation_markedAmplitude`: **the flow**.
-/

noncomputable section

open Finset GraphSum SplitProduct TopologicalVertex.Continuation TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ))
  (k : Multiset ℕ)

/-- One Chern character inserted into an amplitude with marked points. -/
theorem characterTerm_map (p : ℕ) (Q : ℕ → ℕ → LaurentSeries K) :
    characterTerm w p (gatheringSum (markedSeries w)) Q (L.map .inl + k.map .inr) =
      HahnSeries.single (-1) (∏ i, w i)⁻¹ * markedAmplitude w L ((2 * p + 2) ::ₘ k) -
        (k.map fun j => markedAmplitude w L ((j + (2 * p + 1)) ::ₘ k.erase j)).sum -
        HahnSeries.C (L.map fun y => flagParameter w y ^ (2 * p + 1)).sum * markedAmplitude w L k -
        HahnSeries.C (2 * ∏ i, w i)⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a * Q a (2 * p - a) := by
  set M : Multiset ((Fin 3 × ℕ) ⊕ ℕ) := L.map .inl + k.map .inr with hM
  have h1 : (L.map fun y => HahnSeries.C (raiseFactor w (2 * p + 1) (.inl y)) *
      gatheringSum (markedSeries w) (raiseMark (2 * p + 1) (.inl y) ::ₘ M.erase (.inl y))).sum =
      HahnSeries.C (L.map fun y => flagParameter w y ^ (2 * p + 1)).sum *
        markedAmplitude w L k := by
    rw [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg _ (Multiset.map_congr rfl fun y hy => ?_)
    rw [raiseMark, Sum.map_inl, id, Multiset.cons_erase
      (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hy))), ← markedAmplitude]
    rfl
  have h2 : (k.map fun j => HahnSeries.C (raiseFactor w (2 * p + 1) (.inr j)) *
      gatheringSum (markedSeries w) (raiseMark (2 * p + 1) (.inr j) ::ₘ M.erase (.inr j))).sum =
      (k.map fun j => markedAmplitude w L ((j + (2 * p + 1)) ::ₘ k.erase j)).sum := by
    refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
    rw [hM, Multiset.erase_add_right_neg _ (by simp), ← Multiset.map_erase _ Sum.inr_injective,
      raiseMark, Sum.map_inr, ← Multiset.add_cons, ← Multiset.map_cons, ← markedAmplitude]
    simp [raiseFactor]
  rw [characterTerm, hM, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map,
    ← hM]
  simp only [Function.comp_def, h1, h2]
  rw [hM, ← Multiset.add_cons, ← Multiset.map_cons, ← markedAmplitude]
  ring

/-- **The terms of the derivative** as amplitudes of the same flags. -/
theorem amplitudeFlow_map (D : Derivation ℚ K K) (N : ℕ) :
    amplitudeFlow D w N (L.map .inl + k.map .inr) =
      ∑ p ∈ range N, HahnSeries.C (algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
        ∑ i, D (w i) / w i ^ (2 * p + 2)) *
        (HahnSeries.single (-1) (∏ i, w i)⁻¹ * markedAmplitude w L ((2 * p + 2) ::ₘ k) -
          (k.map fun j => markedAmplitude w L ((j + (2 * p + 1)) ::ₘ k.erase j)).sum -
          HahnSeries.C (L.map fun y => flagParameter w y ^ (2 * p + 1)).sum *
            markedAmplitude w L k -
          HahnSeries.C (2 * ∏ i, w i)⁻¹ * ∑ a ∈ range (2 * p + 1),
            (-1) ^ a * markedAmplitude w L (a ::ₘ (2 * p - a) ::ₘ k)) +
      HahnSeries.C (∑ i, D (w i) / w i) *
        (HahnSeries.single (-1) (2 * ∏ i, w i)⁻¹ * markedAmplitude w L (1 ::ₘ k) +
          HahnSeries.C (((L.card + k.card : ℕ) : K) / 2) * markedAmplitude w L k) := by
  simp only [amplitudeFlow, flowTerms, characterTerm_map, ← Multiset.add_cons, ← Multiset.map_cons,
    Multiset.card_add, Multiset.card_map]
  rfl

section Order

variable {A : Type*} {φ f : Multiset A → LaurentSeries K}

omit [Algebra ℚ K] in
/-- The first powers in a product. -/
theorem coeff_mul_eq_zero_of_lt {x y : LaurentSeries K} {n a b : ℤ}
    (hx : ∀ i < a, x.coeff i = 0) (hy : ∀ i < b, y.coeff i = 0) (h : n < a + b) :
    (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have hp := (mem_antidiagonal.1 hp).2.2
  by_cases h1 : p.1 < a
  · rw [hx _ h1, zero_mul]
  · rw [hy _ (by omega), mul_zero]

omit [Algebra ℚ K] in
/-- The first powers in a split product. -/
theorem coeff_splitMul_eq_zero {g : Multiset A → LaurentSeries K} {M : Multiset A} {n : ℤ}
    {a b : Multiset A → ℤ} (hf : ∀ S ≤ M, ∀ i < a S, (f S).coeff i = 0)
    (hg : ∀ S ≤ M, ∀ i < b S, (g S).coeff i = 0) (h : ∀ S T, S + T = M → n < a S + b T) :
    (splitMul f g M).coeff n = 0 := by
  rw [splitMul, ← HahnSeries.coeff.addMonoidHom_apply, map_multiset_sum, Multiset.map_map]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  have hp := Multiset.mem_antidiagonal.1 hp
  exact coeff_mul_eq_zero_of_lt (hf _ (hp ▸ Multiset.le_add_right _ _))
    (hg _ (hp ▸ Multiset.le_add_left _ _)) (h _ _ hp)

/-- If no vertex has a power before `x⁻¹`, the gatherings of `m` flags have none before `x⁻ᵐ`. -/
theorem coeff_gatheringSum_eq_zero (h0 : φ 0 = 0) (hφ : ∀ S, ∀ i < -1, (φ S).coeff i = 0)
    (M : Multiset A) {n : ℤ} (hn : n < -M.card) : (gatheringSum φ M).coeff n = 0 := by
  induction hm : M.card using Nat.strong_induction_on generalizing M n with
  | _ m ih =>
    rcases M.empty_or_exists_mem with rfl | ⟨y, hy⟩
    · rw [gatheringSum_zero, HahnSeries.coeff_one, if_neg]
      simpa using hn.ne
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.card_cons] at hn hm
    rw [gatheringSum_cons h0]
    refine coeff_splitMul_eq_zero (a := fun _ => -1) (b := fun S => -S.card)
      (fun S _ => hφ _) (fun S hS i hi => ih S.card ?_ S hi rfl) fun S T hST => ?_
    · have := Multiset.card_le_card hS
      omega
    · have := congrArg Multiset.card hST
      rw [Multiset.card_add] at this
      omega

/-- **From one vertex to all gatherings**, up to a power of `x`: a formula `f` for a derivation of
the vertices up to `x^B` gives one for the gatherings of `M` up to `x^(B - |M|)`. -/
theorem coeff_derivation_gatheringSum {E : Type*} [FunLike E (LaurentSeries K) (LaurentSeries K)]
    [AddMonoidHomClass E (LaurentSeries K) (LaurentSeries K)] (D : E)
    (hD : ∀ x y, D (x * y) = x • D y + y • D x) (h0 : φ 0 = 0)
    (hφ : ∀ S, ∀ i < -1, (φ S).coeff i = 0) {M : Multiset A} {B : ℤ}
    (hf : ∀ S ≤ M, S ≠ 0 → ∀ i ≤ B, (D (φ S)).coeff i = (f S).coeff i) {n : ℤ}
    (hn : n + M.card ≤ B) :
    (D (gatheringSum φ M)).coeff n =
      (splitMul f (gatheringSum φ) M - f 0 * gatheringSum φ M).coeff n := by
  classical
  rw [derivation_gatheringSum h0 D hD, ← splitMul_ite_zero, ← splitMul_sub_left, ← sub_eq_zero,
    ← HahnSeries.coeff_sub, ← splitMul_sub_left]
  refine coeff_splitMul_eq_zero (a := fun _ => B + 1) (b := fun S => -S.card)
    (fun S hS i hi => ?_) (fun S _ i hi => coeff_gatheringSum_eq_zero h0 hφ S hi) fun S T hST => ?_
  · split_ifs with h
    · rw [h, h0, map_zero, sub_self, sub_self, HahnSeries.coeff_zero]
    · rw [sub_zero, HahnSeries.coeff_sub, hf S hS h i (by omega), sub_self]
  · have := congrArg Multiset.card hST
    rw [Multiset.card_add] at this
    omega

end Order

/-- A connected vertex has no power before `x⁻¹`. -/
theorem coeff_markedSeries_eq_zero (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) {i : ℤ} (hi : i < -1) :
    (markedSeries w M).coeff i = 0 := by
  rw [markedSeries]
  split_ifs with h
  · rfl
  have := Multiset.card_pos.2 h
  exact coeff_mul_eq_zero_of_lt (a := M.card - 2) (b := 0)
    (fun j hj => HahnSeries.coeff_single_of_ne hj.ne) (fun j hj => coeff_toLaurent_of_neg _ hj)
    (by omega)

variable {w L k}

/-- **The flow of an amplitude with marked points.**  If the derivative of the vertices with some of
the flags `L` and marked points `k` is `vertexFlow` up to `x^B`, that of the amplitude is
`amplitudeFlow` less a multiple of the amplitude, up to `x^(B - m)` for `m` flags and points. -/
theorem coeff_coeffDerivation_markedAmplitude {D : Derivation ℚ K K} {N : ℕ} {B : ℤ}
    (h : ∀ M ≤ L.map .inl + k.map .inr, M ≠ 0 → ∀ i ≤ B,
      (coeffDerivation D (markedSeries w M)).coeff i = (vertexFlow D w N M).coeff i)
    {n : ℤ} (hn : n + (L.card + k.card) ≤ B) :
    (coeffDerivation D (markedAmplitude w L k)).coeff n =
      (amplitudeFlow D w N (L.map .inl + k.map .inr) -
        vertexFlow D w N 0 * markedAmplitude w L k).coeff n := by
  rw [← splitMul_vertexFlow]
  exact coeff_derivation_gatheringSum (coeffDerivation D) (coeffDerivation D).leibniz
    (markedSeries_zero w) (fun S _ => coeff_markedSeries_eq_zero w S) h (by simpa using hn)

end GromovWitten.AnyLift
