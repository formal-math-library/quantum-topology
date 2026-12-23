import Canon.Lemmas.FurtherTheorems.PointedHopf.Presentation
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootPower

/-!
# The values of the powers of the root vectors

The elements `u_β(μ)` of the group algebra are combinations, with sum of coefficients zero, of group
elements on which all characters of the datum are one.

## Main statements

* `FurtherTheorems.PointedHopf.IsRootValue.mem_centralAlgebra`.
* `FurtherTheorems.PointedHopf.IsRootValue.lift_one_eq_zero`.
-/

noncomputable section

open GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

/-- The combinations of group elements on which all characters of a datum are one. -/
def centralAlgebra {k : Type*} [Field k] {ι : Type} {Γ : Type*} [CommGroup Γ] (D : Datum k Γ ι) :
    Subalgebra k (MonoidAlgebra k Γ) where
  carrier := {v | ∀ a ∈ v.coeff.support, a ∈ centralPart D}
  mul_mem' {v w} hv hw a ha := by
    classical
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset v w ha)
    exact mul_mem (hv b hb) (hw c hc)
  add_mem' {v w} hv hw a ha := by
    classical
    exact (Finset.mem_union.1 (Finsupp.support_add ha)).elim (hv a) (hw a)
  algebraMap_mem' r a ha := by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact one_mem _

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}
  [D.HasOddOrders]
  {h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3}
  {lam : D.LinkingParameters} {w : List (Fin θ)} {hw : D.IsLongestWord w}

/-- The characters are one on the group element of a power of a root vector when the power of the
character of the root is one. -/
theorem powerGroup_mem_centralPart {r : Fin w.length}
    (h : D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1) :
    D.powerGroup w r ∈ centralPart D.toDatum := by
  refine mem_centralPart_iff.2 fun j => ?_
  have h1 : D.characterAt (D.wordRoot w r) (D.g j) ^ D.rootOrder w r = 1 :=
    DFunLike.congr_fun h (D.g j)
  refine (mul_one _).symm.trans ((congrArg (_ * ·) h1.symm).trans ?_)
  change D.χ j (D.groupAt (D.wordRoot w r) ^ D.rootOrder w r) * _ = 1
  rw [map_pow, ← mul_pow, FiniteCartanDatum.groupAt, FiniteCartanDatum.characterAt, map_prod,
    MonoidHom.finsetProd_apply, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : D.wordRoot w r i = 0
  · simp [hi]
  · have e : orderOf (D.χ i (D.g i)) = D.rootOrder w r :=
      D.isOddCartanType.orderOf_eq (component_of_wordRoot_ne_zero hi)
    rw [map_zpow, MonoidHom.zpow_apply, ← mul_zpow, D.cartan_condition, ← zpow_natCast, ← e,
      zpow_comm, zpow_comm (D.χ i (D.g i)), zpow_natCast, pow_orderOf_eq_one, one_zpow, one_zpow]

/-- The height of the root at a position of the word. -/
def wordHeight (D : FiniteCartanDatum θ Γ k) (w : List (Fin θ)) (r : Fin w.length) : ℕ :=
  ∑ i, (D.wordRoot w r i).toNat

section Height

variable (hw)
omit [D.HasOddOrders]
include hw

/-- The height is the sum of the coefficients. -/
theorem cast_wordHeight (r : Fin w.length) : (wordHeight D w r : ℤ) = ∑ i, D.wordRoot w r i := by
  rw [wordHeight, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg
    (QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg _ hw.1 r i)

/-- The height of a root is positive. -/
theorem wordHeight_pos (r : Fin w.length) : 0 < wordHeight D w r := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (D.wordRoot_ne_zero w r)
  have h := QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg _ hw.1 r i
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i, Finset.mem_univ i, Int.pos_iff_toNat_pos.1 (h.lt_of_ne' hi)⟩

/-- A summand of a sum of roots is lower when there is another one. -/
theorem wordHeight_lt {r : Fin w.length} {b c : Fin w.length → ℕ} (hb : b ≠ 0)
    (h : ∑ s, (b s + c s) • D.wordRoot w s = D.wordRoot w r) {s : Fin w.length} (hs : c s ≠ 0) :
    wordHeight D w s < wordHeight D w r := by
  have e : ∑ s, b s * wordHeight D w s + ∑ s, c s * wordHeight D w s = wordHeight D w r := by
    rw [← Finset.sum_add_distrib]
    zify
    simp only [cast_wordHeight hw, ← h, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hb
  have h1 := Finset.single_le_sum (f := fun s => b s * wordHeight D w s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have h2 := Finset.single_le_sum (f := fun s => c s * wordHeight D w s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have h3 := Nat.mul_pos (Nat.pos_of_ne_zero ht) (wordHeight_pos hw t)
  have h4 := Nat.le_mul_of_pos_left (wordHeight D w s) (Nat.pos_of_ne_zero hs)
  omega

end Height

variable {μ : Fin w.length → k} {u : Fin w.length → MonoidAlgebra k Γ}

/-- The values of the powers are combinations of group elements on which all characters are one. -/
theorem IsRootValue.mem_centralAlgebra (hu : IsRootValue h3 lam hw μ u) (hμ : ∀ r, μ r ≠ 0 →
    D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1) (r : Fin w.length) :
    u r ∈ centralAlgebra D.toDatum := by
  induction hn : wordHeight D w r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  obtain ⟨t, ht, -, e⟩ := hu r
  rw [e]
  refine add_mem ?_ (sum_mem fun p hp => ?_)
  · by_cases h : μ r = 0
    · rw [h, zero_smul]
      exact zero_mem _
    · have h1 : MonoidAlgebra.single (D.powerGroup w r) 1 ∈ centralAlgebra D.toDatum :=
        fun a ha => by
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
          exact powerGroup_mem_centralPart (hμ r h)
      exact Subalgebra.smul_mem _ (sub_mem (one_mem _) h1) _
  · refine (centralAlgebra D.toDatum).smul_mem (prod_mem fun s _ => ?_) _
    obtain ⟨hb, -, hsum⟩ := ht p hp
    by_cases hs : p.2 s = 0
    · rw [hs, pow_zero]
      exact one_mem _
    · exact pow_mem (ih _ (hn ▸ wordHeight_lt hw hb hsum hs) s rfl) _

/-- Without parameters the values are zero. -/
theorem IsRootValue.eq_zero (hu : IsRootValue h3 lam hw 0 u) : u = 0 := funext fun r => by
  obtain ⟨t, ht, -, e⟩ := hu r
  rw [e, Pi.zero_apply, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (ht p hp).1
  have h0 : ∏ s, (-(0 : Fin w.length → k) s) ^ p.1 s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) (by simpa using hs)
  simp only [h0, neg_zero, mul_zero, zero_smul]

/-- The sum of the coefficients of the values is zero. -/
theorem IsRootValue.lift_one_eq_zero (hu : IsRootValue h3 lam hw μ u) (r : Fin w.length) :
    MonoidAlgebra.lift k k Γ 1 (u r) = 0 := by
  induction hn : wordHeight D w r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  obtain ⟨t, ht, -, e⟩ := hu r
  rw [e, map_add, map_finsuppSum]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun p hp => ?_)).trans (add_zero 0)
  · simp
  · obtain ⟨hb, hc, hsum⟩ := ht p hp
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hc
    have h0 : MonoidAlgebra.lift k k Γ 1 (u s ^ p.2 s) = 0 := by
      rw [map_pow, ih _ (hn ▸ wordHeight_lt hw hb hsum hs) s rfl, zero_pow hs]
    refine (map_smul (MonoidAlgebra.lift k k Γ 1) _ _).trans (smul_eq_zero_of_right _ ?_)
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ s) h0]

end FurtherTheorems.PointedHopf
