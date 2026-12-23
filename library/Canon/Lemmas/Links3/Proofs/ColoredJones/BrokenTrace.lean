import Canon.Bridge.Proofs.KnotPolynomial.ColouredTrace
import Canon.ColoredJones.BrokenQuantumTrace

/-!
# The state sum of a braid cut at its first strand

A proof of the library cuts the state sum of a closed braid in integral colours at one position and
fixes the label there. For the first position and the largest label this is the official broken
quantum trace, up to the factor of the cut strand: the labels of the two state sums are counted from
opposite ends, and the variable `A` of the first is `T⁻¹`.

## Main results

* `Published3.Links.BrokenTrace.toA_sum_tau`: the sum of the diagonal entries with a fixed label in
  any position.
* `Published3.Links.BrokenTrace.brokenQuantumTrace_eq_cutValue`
-/

noncomputable section

open LaurentPolynomial ColoredJones

namespace Published3.Links.BrokenTrace

open Canon.QHolonomicity (bracketUnit)

variable {m : ℕ} {C : Type*} [Fintype C]

/-- The cut state sum commutes with homomorphisms. -/
theorem map_cutValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ)
    (w : List (Fin (m - 1) × Bool)) (c : Fin m → C) (n : C → ℕ) (p₀ : Fin m) (a : ℤ) :
    φ (Canon.BraidWord.cutValue A w c n p₀ a) =
      Canon.BraidWord.cutValue (Units.map (φ : R →* S) A) w c n p₀ a := by
  simp only [Canon.BraidWord.cutValue, Canon.BraidWord.closedSum, Canon.BraidWord.pivot, map_sum,
    map_mul, map_prod, apply_ite φ, map_zero, Canon.BraidWord.map_stateTerm, ← map_pow, ← map_zpow]
  rfl

/-- The variable `T⁻¹` of the Laurent polynomials as a unit. -/
def invT : (ℤ[T;T⁻¹])ˣ where
  val := T (-1)
  inv := T 1
  val_inv := by rw [← T_add]; exact T_zero
  inv_val := by rw [← T_add]; exact T_zero

/-- The reading of Laurent polynomials at `A = T⁻¹` sends `T⁻¹` to `A`. -/
theorem map_invT : Units.map (toA : ℤ[T;T⁻¹] →* RatFunc ℚ) invT = bracketUnit :=
  Units.ext ((toA_T (-1)).trans (by simp))

/-- Laurent polynomials are determined by their reading at `A = T⁻¹`. -/
theorem toA_injective : Function.Injective toA := fun p q h => by
  rw [toA_apply, toA_apply] at h
  exact invert.injective (Canon.QHolonomicity.intLaurentToRatFunc_injective h)

/-- The state sum cut at a position, with the factor of the cut strand, is the sum of the diagonal
entries of the official operator of the word over the states with a fixed label in that position.
The labels are counted from opposite ends. -/
theorem toA_sum_tau [DecidableEq C] (w : List (Fin (m - 1) × Bool)) (c : Fin m → C) (n : C → ℕ)
    (hc : colourAfter w c = c) (p₀ : Fin m) (b : ℕ) :
    toA (∑ a ∈ states (n ∘ c) with a p₀ = b,
      tau w (n ∘ c) a a * T (-(2 * ∑ i, (((n ∘ c) i : ℤ) - 1 - 2 * (a i : ℤ))))) =
      Canon.BraidWord.pivot bracketUnit (n (c p₀)) ((n (c p₀) : ℤ) - 1 - b) *
        Canon.BraidWord.cutValue bracketUnit w c n p₀ ((n (c p₀) : ℤ) - 1 - b) := by
  have hA : ∀ k : ℤ, bracketUnit ^ k = 1 → k = 0 := Canon.QHolonomicity.bracketUnit_zpow_inj
  have hperm : c ∘ Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = c := by
    conv_lhs => rw [← hc]
    exact colourAfter_comp_toPerm w c
  have hcut : Canon.BraidWord.pivot bracketUnit (n (c p₀)) ((n (c p₀) : ℤ) - 1 - b) *
      Canon.BraidWord.cutValue bracketUnit w c n p₀ ((n (c p₀) : ℤ) - 1 - b) =
      ∑ x ∈ Canon.BraidWord.colourBox c n, (if x p₀ = (n (c p₀) : ℤ) - 1 - b then
        ∏ q, Canon.BraidWord.pivot bracketUnit (n (c q)) (x q) else 0) *
          Canon.BraidWord.closedSum bracketUnit w c n x := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Canon.BraidWord.cutValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀), (Finset.mem_filter.1 hx).2, mul_assoc]
  rw [hcut, ← Canon.BraidWord.sum_mul_wordMatrix_colourWeight hA w c hperm
    (fun x => if x p₀ = (n (c p₀) : ℤ) - 1 - b then
      ∏ q, Canon.BraidWord.pivot bracketUnit (n (c q)) (x q) else 0), map_sum]
  simp only [ite_mul, zero_mul, ← ite_and]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun s _ => revLabels n s) (fun s hs => ?_) ?_ ?_ ?_
  · rw [Finset.mem_filter] at hs
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_range.2 ?_, ?_⟩
    · rw [Function.comp_apply, ← congrFun hs.2.1 p]
      exact (s p).2.rev.isLt
    · have h1 := hs.2.2
      rw [← congrFun hs.2.1 p₀] at h1
      have h2 := (s p₀).2.isLt
      simp only [revLabels, Fin.val_rev]
      omega
  · intro q hq q' hq' h
    rw [Finset.mem_filter] at hq hq'
    have e := hq.2.1.trans hq'.2.1.symm
    funext p
    refine Sigma.ext (congrFun e p) ((Fin.heq_ext_iff (congrArg n (congrFun e p))).2 ?_)
    have h' := congrFun h p
    simp only [revLabels, Fin.val_rev] at h'
    have := congrArg n (congrFun e p)
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hx' : ∀ p, x p < n (c p) := fun p => Finset.mem_range.1 (Fintype.mem_piFinset.1 hx.1 p)
    refine ⟨fun p => ⟨c p, (⟨x p, hx' p⟩ : Fin (n (c p))).rev⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩, funext fun p => ?_⟩
    · have := hx' p₀
      simp only [Fin.val_rev]
      omega
    · simp [revLabels]
  · intro s hs
    obtain rfl := (Finset.mem_filter.1 hs).2.1
    have h := wordMatrix_colourWeight_mul_colourGauge n w s s
    rw [if_pos hc.symm, mul_comm] at h
    rw [mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun p _ => colourGauge_ne_zero _ _) h,
      map_mul, toA_T, mul_comm]
    congr 1
    simp only [Canon.BraidWord.pivot]
    rw [Canon.MelvinMorton.prod_val_zpow, neg_neg]
    congr 1
    rw [show (bracketUnit ^ 2 : (RatFunc ℚ)ˣ) = bracketUnit ^ (2 : ℤ) from (zpow_ofNat _ _).symm,
      ← zpow_mul, Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp_apply, revLabels, Fin.val_rev]
    have := (s q).2.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The official broken quantum trace of a word whose strands carry the colours of their components
is the state sum cut at the first position, with the largest label there, read at `A = T⁻¹` and
multiplied by the factor `T ^ (-2 (n₀ - 1))` of the cut strand, of colour `n₀`. -/
theorem brokenQuantumTrace_eq_cutValue [NeZero m] (w : List (Fin (m - 1) × Bool)) (c : Fin m → C)
    (n : C → ℕ) (hc : colourAfter w c = c) :
    brokenQuantumTrace w (n ∘ c) = T (-(2 * ((n (c 0) : ℤ) - 1))) *
      Canon.BraidWord.cutValue invT w c n 0 ((n (c 0) : ℤ) - 1) := by
  classical
  apply toA_injective
  have h := toA_sum_tau w c n hc 0 0
  rw [Nat.cast_zero, sub_zero] at h
  have hp : Canon.BraidWord.pivot bracketUnit (n (c 0)) ((n (c 0) : ℤ) - 1) =
      toA (T (-(2 * ((n (c 0) : ℤ) - 1)))) := by
    rw [toA_T, Canon.BraidWord.pivot, ← zpow_natCast, ← zpow_mul]
    congr 2
    push_cast
    ring
  rw [map_mul, map_cutValue, map_invT, ← hp, ← h]
  refine congrArg toA (Finset.sum_congr (Finset.filter_congr fun a ha => ?_) fun _ _ => rfl)
  rw [colourAfter_comp, hc]
  exact ⟨fun h => h.1 0 rfl, fun h => ⟨fun i hi => (Fin.ext hi : i = 0) ▸ h, ha⟩⟩

end Published3.Links.BrokenTrace
