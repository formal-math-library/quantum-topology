/-
A marked point of a vertex as a combination of parts on the second axis.
-/
import Canon.Lemmas.GromovWitten.AnyLift.IntegerValues
import Canon.Lemmas.GromovWitten.AnyLift.StableParts

/-!
# Parts in the place of a marked point

Up to high powers of the coupling a marked point of a connected vertex is a combination of parts on
the second axis.  So it is the same combination in the sum over all gatherings into vertices.

## Main definitions

* `GromovWitten.AnyLift.startAt n`: the Laurent series without terms before `x^n`.

## Main results

* `GromovWitten.AnyLift.gatheringSum_mem_startAt`: the gatherings are bounded below.
* `GromovWitten.AnyLift.gatheringSum_sub_mem_startAt`: the combination for the gatherings.
-/

noncomputable section

open GraphSum SplitProduct TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

section Start

variable {K : Type*} [CommRing K] {m n : ℤ} {f g : LaurentSeries K}

/-- The Laurent series without terms before `x^n`. -/
def startAt (K : Type*) [CommRing K] (n : ℤ) : AddSubgroup (LaurentSeries K) where
  carrier := {f | ∀ i < n, f.coeff i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg := fun i hi => by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]
  neg_mem' hf := fun i hi => by rw [HahnSeries.coeff_neg, hf i hi, neg_zero]

/-- The bound may drop. -/
theorem startAt_anti (h : m ≤ n) : startAt K n ≤ startAt K m := fun _ hf i hi =>
  hf i (hi.trans_le h)

/-- The bounds add in products. -/
theorem mul_mem_startAt (hf : f ∈ startAt K m) (hg : g ∈ startAt K n) :
    f * g ∈ startAt K (m + n) := fun i hi => by
  rw [coeff_mul_eq_sum_Icc hf hg, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The bounds add in split products. -/
theorem splitMul_mem_startAt {A : Type*} {φ ψ : Multiset A → LaurentSeries K} {M : Multiset A}
    (h : ∀ U V, U + V = M → φ U * ψ V ∈ startAt K n) : splitMul φ ψ M ∈ startAt K n :=
  multiset_sum_mem _ fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    exact h _ _ (Multiset.mem_antidiagonal.1 hp)

variable [Algebra ℚ K] {A : Type*} {φ : Multiset A → LaurentSeries K}

/-- **The gatherings are bounded below** if the vertices are. -/
theorem gatheringSum_mem_startAt (h0 : φ 0 = 0) (hφ : ∀ M, φ M ∈ startAt K (-1)) (M : Multiset A) :
    gatheringSum φ M ∈ startAt K (-M.card) := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    induction M using Multiset.induction_on with
    | empty =>
      subst hn
      rw [gatheringSum_zero]
      intro i hi
      exact HahnSeries.coeff_single_of_ne (by simp at hi; omega)
    | cons a M _ =>
      rw [gatheringSum_cons h0]
      refine splitMul_mem_startAt fun U V h => ?_
      subst hn
      have hV : V.card ≤ M.card := by rw [← h, Multiset.card_add]; omega
      refine startAt_anti ?_ (mul_mem_startAt (hφ _) (ih V.card (by
        rw [Multiset.card_cons]
        omega) V rfl))
      rw [Multiset.card_cons]
      omega

/-- **A combination of elements at one vertex** is one for the gatherings. -/
theorem gatheringSum_sub_mem_startAt (h0 : φ 0 = 0) (hφ : ∀ M, φ M ∈ startAt K (-1)) {ι : Type*}
    (s : Finset ι) {x : A} {y : ι → A} {r : LaurentSeries K} {c : ι → LaurentSeries K}
    {M : Multiset A} (h : ∀ U ≤ M, r * φ (x ::ₘ U) - ∑ i ∈ s, c i * φ (y i ::ₘ U) ∈ startAt K n) :
    r * gatheringSum φ (x ::ₘ M) - ∑ i ∈ s, c i * gatheringSum φ (y i ::ₘ M) ∈
      startAt K (n - M.card) := by
  simp only [gatheringSum_cons h0, ← splitMul_const_mul_left, ← splitMul_finsetSum_left,
    ← splitMul_sub_left]
  refine splitMul_mem_startAt fun U V hUV => ?_
  have hV : V.card ≤ M.card := by rw [← hUV, Multiset.card_add]; omega
  exact startAt_anti (by omega) (mul_mem_startAt (h U (hUV ▸ Multiset.le_add_right _ _))
    (gatheringSum_mem_startAt h0 hφ V))

end Start

/-- The vertices are bounded below. -/
theorem stableSeries_mem_startAt {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 3 → K)
    (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : stableSeries w M ∈ startAt K (-1) := fun i hi => by
  obtain rfl | hM := eq_or_ne M 0
  · rw [stableSeries_zero, HahnSeries.coeff_zero]
  · have := Multiset.card_pos.2 hM
    exact coeff_stableSeries_eq_zero w fun g => by omega

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- **A marked point is a combination of parts** in the sum over the gatherings, up to high powers
of the coupling, if the first two weights have the ratio `X`. -/
theorem exists_sum_parts_sub_mem_startAt {w : Fin 3 → LaurentSeries F} (hw : ∀ i, w i ≠ 0)
    (h01 : ((PowerSeries.X : PowerSeries F) : LaurentSeries F) * w 1 = w 0) (N d k : ℕ) :
    ∃ c : ℕ → PowerSeries F,
      (∀ j < N, ∑ b ∈ Finset.Icc 1 (N + d), c b * (b : PowerSeries F) ^ (j + 1) =
        if j = k then 1 else 0) ∧
      ∀ S : Multiset ((Fin 3 × ℕ) ⊕ ℕ), (∀ p, Sum.inl p ∈ S → 0 < p.2) →
        (∀ m, Sum.inl (0, m) ∈ S → m ≤ d) →
        HahnSeries.C ((w 1)⁻¹ ^ (k + 1)) * gatheringSum (stableSeries w) (Sum.inr k ::ₘ S) -
            ∑ b ∈ Finset.Icc 1 (N + d), HahnSeries.C ((c b : PowerSeries F) : LaurentSeries F) *
              gatheringSum (stableSeries w) (Sum.inl (1, b) ::ₘ S) ∈
          startAt (LaurentSeries F) (N / 2 - S.card) := by
  obtain ⟨c, h1, h2⟩ := exists_coeff_functional (HahnSeries.ofPowerSeries ℤ F)
    (PowerSeries.X : PowerSeries F) N d k
  have hne : ∀ m b : ℕ, (1 : LaurentSeries F) +
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.X : PowerSeries F) * b / m ≠ 0 := fun m b h => by
    rw [HahnSeries.ofPowerSeries_X, mul_div_assoc, ← map_natCast HahnSeries.C, ← map_natCast
      HahnSeries.C, ← map_div₀, HahnSeries.C_apply, HahnSeries.single_mul_single] at h
    simpa using congrArg (fun f : LaurentSeries F => f.coeff 0) h
  refine ⟨c, h1, fun S hS hd => gatheringSum_sub_mem_startAt (stableSeries_zero w)
    (stableSeries_mem_startAt w) _ fun U hU i hi => ?_⟩
  have hU' : ∀ {x}, x ∈ U → x ∈ S := fun hx => Multiset.mem_of_le hU hx
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  exact coeff_stableSeries_mark (HahnSeries.ofPowerSeries ℤ F) hw h01 h1
    (fun m hm => h2 m (Finset.mem_Icc.2 ⟨hS _ (hU' hm), hd _ (hU' hm)⟩) fun b _ => hne m b)
    (fun p hp => hS p (hU' hp)) (fun m _ b _ => hne m b) (by omega)

end GromovWitten.AnyLift
