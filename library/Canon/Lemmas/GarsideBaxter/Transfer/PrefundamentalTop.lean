import Canon.Lemmas.GarsideBaxter.Baxter.SlTwoRelation
import Canon.Lemmas.GarsideBaxter.Borel.PolynomialHighest
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystem

/-!
# The top of the positive prefundamental modules

The weights of `L^+_{i,a}` are the `ᾱ^{-n}`, its top weight space is a line, `x^-_{j,r}` kills a top
vector `v` unless `j = i` and `r = 1`, and the weight space of `ᾱ_j^{-1}` is the line of
`x^-_{i,1} v` for `j = i` and zero for the other nodes. On a one-dimensional module every monomial
of nonzero degree in the `e_o` acts as zero.

## Main statements

* `GarsideBaxter.Transfer.weightSpace_one_eq_span`, `exists_eq_rootWeight_of_ne_bot`.
* `GarsideBaxter.Transfer.xMinus_top_eq_zero`, `xMinus_one_top_ne_zero`.
* `GarsideBaxter.Transfer.lowerSpace_single_self`, `lowerSpace_single_of_ne`.
* `GarsideBaxter.Transfer.raisingSpan_smul_eq_zero_of_finrank_eq_one`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsSimpleOfLWeight prefundamentalLWeight weightSpace)
open GarsideBaxter.Borel (xPlus xMinus phiPlus act lowerSpace lowerWord rootWeight loweringPart
  loopK)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

include hC hind hq

section top

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [Module (borel C q) L]
  [IsScalarTower ℂ (borel C q) L]
variable {i : I} {a : ℂˣ} (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1))

include hL

/-- A highest vector of `L^+_{i,a}` has the trivial weight. -/
theorem exists_top : ∃ v : L, v ≠ 0 ∧ Submodule.span (borel C q) {v} = ⊤ ∧
    v ∈ weightSpace C q L 1 ∧ (∀ j (r : ℕ), xPlus C q L j r v = 0) ∧
    (∀ j n, phiPlus C q L j n v = PowerSeries.coeff n (prefundamentalLWeight i a 1 j) • v) ∧
    (⊤ : Submodule ℂ L) = ℂ ∙ v ⊔ Borel.strictBelow C q L 1 := by
  have := Borel.nontrivial_of_isSimpleOfLWeight hL
  obtain ⟨ω, v, hv0, hspan, hω, hv, hx, hφ, htop⟩ := Borel.exists_highestVector hC hind hq hL.2
  have hω1 : ω = 1 := funext fun j => Units.ext <| by
    rw [hω j, Baxter.prefundamentalLWeight_apply]
    split_ifs <;> simp
  subst hω1
  exact ⟨v, hv0, hspan, hv, hx, hφ, htop⟩

/-- The top weight space of `L^+_{i,a}` is the line of any of its nonzero vectors. -/
theorem weightSpace_one_eq_span {v : L} (hv0 : v ≠ 0) (hv : v ∈ weightSpace C q L 1) :
    weightSpace C q L 1 = ℂ ∙ v := by
  obtain ⟨w, -, -, hw, -, -, htop⟩ := exists_top hC hind hq hL
  have h := Borel.weightSpace_top_eq_span hC hq hw htop
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ hv)
  rw [h, Submodule.span_singleton_smul_eq (IsUnit.mk0 c fun hc => hv0 (by rw [hc, zero_smul]))]

/-- The top weight space of `L^+_{i,a}` is one-dimensional. -/
theorem finrank_weightSpace_one : finrank ℂ (weightSpace C q L 1) = 1 := by
  obtain ⟨v, hv0, -, hv, -⟩ := exists_top hC hind hq hL
  rw [weightSpace_one_eq_span hC hind hq hL hv0 hv, finrank_span_singleton hv0]

/-- The weights of `L^+_{i,a}` lie in `-Q^+`. -/
theorem exists_eq_rootWeight_of_ne_bot {μ : I → ℂˣ} (hμ : weightSpace C q L μ ≠ ⊥) :
    ∃ n : I → ℕ, μ = rootWeight C q (-fun j => (n j : ℤ)) := by
  obtain ⟨v, -, -, hv, -, -, htop⟩ := exists_top hC hind hq hL
  obtain ⟨n, hn⟩ := Borel.below_of_weightSpace_ne_bot hv htop hμ
  exact ⟨n, by rw [Borel.rootWeight_neg, eq_inv_of_mul_eq_one_left hn.symm]⟩

variable {v : L} (hv : v ∈ weightSpace C q L 1)

include hv

/-- Every top vector of `L^+_{i,a}` is killed by the `x^+` and scaled by the `φ^+`. -/
theorem apply_top (j : I) (n : ℕ) : xPlus C q L j n v = 0 ∧
    phiPlus C q L j n v = PowerSeries.coeff n (prefundamentalLWeight i a 1 j) • v := by
  obtain ⟨w, hw0, -, hw, hx, hφ, -⟩ := exists_top hC hind hq hL
  rw [weightSpace_one_eq_span hC hind hq hL hw0 hw] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul, map_smul, hx, hφ, smul_zero, smul_comm]
  exact ⟨rfl, rfl⟩

/-- **The currents `x^-_{j,r}` kill the top of `L^+_{i,a}`** for `r ≥ 1 + δ_{ij}`. -/
theorem xMinus_top_eq_zero {j : I} {r : ℤ} (hr : 1 + (if i = j then 1 else 0) ≤ r) :
    xMinus C q L j r v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [map_zero]
  obtain ⟨w, hw0, -, hw, hx, hφ, htop⟩ := exists_top hC hind hq hL
  rw [weightSpace_one_eq_span hC hind hq hL hw0 hw] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have := hL.1
  rw [map_smul, Borel.xMinus_apply_eq_zero_of_coeff hC hind hq hw0 hw htop hx hφ
    (if i = j then 1 else 0) j (fun n hn => ?_) r (by split_ifs at hr ⊢ <;> omega), smul_zero]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl] at hn
    simp [prefundamentalLWeight, PowerSeries.coeff_one, PowerSeries.coeff_X,
      show n ≠ 0 by omega, show n ≠ 1 by omega]
  · rw [if_neg h] at hn
    simp [prefundamentalLWeight, Function.update_of_ne h.symm, PowerSeries.coeff_one,
      show n ≠ 0 by omega]

/-- The current `x^-_{i,1}` does not kill the top of `L^+_{i,a}`. -/
theorem xMinus_one_top_ne_zero (hv0 : v ≠ 0) : xMinus C q L i 1 v ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun (Borel.xPlus_mul_xMinus (V := L)
    (fun j k => Borel.xPlus_mem_borel hC hind hq j (Int.natCast_nonneg k))
    (fun j k => Borel.xMinus_mem_borel hC hind hq j (by omega))
    (fun j k => Borel.phi_mem_borel hC hind hq j k) i i 0 0) v
  rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, if_pos rfl,
    LinearMap.smul_apply, (apply_top hC hind hq hL hv i 0).1,
    (apply_top hC hind hq hL hv i _).2, zero_add, Nat.cast_one, h0, map_zero, map_zero,
    zero_add] at h
  have hδ : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
      (Borel.not_isOfFinOrder_qPow hq i)
  simp [hv0, prefundamentalLWeight, PowerSeries.coeff_one, a.ne_zero] at h
  exact hδ (by rwa [Units.val_inv_eq_inv_val])

omit hv in
/-- A weight space just below the top is spanned by one current at a top vector. -/
theorem lowerSpace_single_le {w : L} (hw : w ∈ weightSpace C q L 1) (hw0 : w ≠ 0) (j : I) :
    lowerSpace C q L 1 (Pi.single j 1) ≤ ℂ ∙ xMinus C q L j 1 w := by
  obtain ⟨u, hu0, hspan, hu, hx, hφ, -⟩ := exists_top hC hind hq hL
  have hgen : ∀ z : L, ∃ g ∈ loweringPart C q, act C q L g u = z := fun z => by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : z ∈ Submodule.span (borel C q) {u})
    obtain ⟨g, hg, he⟩ := Borel.exists_act_eq_act_loweringPart hC hind hq (fun i => hx i 0)
      (fun i n => ⟨_, hφ i n⟩) b.2
    exact ⟨g, hg, by rw [← he, Borel.act_coe]; rfl⟩
  refine (Borel.lowerSpace_le_image hC hind hq hu hgen _).trans (sup_le ?_ (sup_le
    (iSup₂_le fun k hk => iSup_le fun r => ?_) (iSup_le fun p => ?_)))
  · rw [if_neg (fun h => by simpa using congrFun h j)]
    exact bot_le
  · obtain rfl : k = j := by
      by_contra h
      simpa [h] using hk k
    rintro _ ⟨z, hz, rfl⟩
    rw [tsub_self, lowerSpace, Borel.lowerWeight_zero,
      weightSpace_one_eq_span hC hind hq hL hw0 hw] at hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    rcases r with _ | r
    · exact Submodule.mem_span_singleton_self _
    · rw [xMinus_top_eq_zero hC hind hq hL hw (j := k) (r := ((r + 1 + 1 : ℕ) : ℤ))
        (by split_ifs <;> omega)]
      exact zero_mem _
  · obtain ⟨⟨l, k⟩, hp⟩ := p
    obtain rfl : l = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
      have h1 := List.count_pos_iff.2 hb
      have h2 := hp b
      have h3 := hp k
      simp only [Borel.wordHeight, Pi.single_apply, if_true] at h2 h3
      by_cases hbk : b = k <;> by_cases hbj : b = j <;> by_cases hkj : k = j <;>
        simp only [hbk, hbj, hkj, if_true, if_false] at h1 h2 h3 <;> subst_vars <;> omega
    obtain rfl : k = j := by
      by_contra h
      simpa [Borel.wordHeight, h] using hp k
    rintro _ ⟨z, hz, rfl⟩
    rw [show (Pi.single k 1 : I → ℕ) - Borel.wordHeight [] k = 0 by
      funext b; simp [Borel.wordHeight, Pi.single_apply], lowerSpace, Borel.lowerWeight_zero,
      weightSpace_one_eq_span hC hind hq hL hw0 hw] at hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, Borel.lowerWord_nil]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- **The weight space of `ᾱ_i^{-1}` of `L^+_{i,a}` is the line of `x^-_{i,1} v`.** -/
theorem lowerSpace_single_self (hv0 : v ≠ 0) :
    lowerSpace C q L 1 (Pi.single i 1) = ℂ ∙ xMinus C q L i 1 v := by
  refine le_antisymm (lowerSpace_single_le hC hind hq hL hv hv0 i) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  simpa using Borel.xMinus_apply_mem_lowerSpace
    (Borel.xMinus_mem_borel hC hind hq i (r := 1) le_rfl) (β := 0)
    (by rwa [lowerSpace, Borel.lowerWeight_zero])

omit hv in
/-- **The weight spaces of `ᾱ_j^{-1}`, `j ≠ i`, of `L^+_{i,a}` vanish.** -/
theorem lowerSpace_single_of_ne {j : I} (hj : j ≠ i) :
    lowerSpace C q L 1 (Pi.single j 1) = ⊥ := by
  obtain ⟨w, hw0, -, hw, -⟩ := exists_top hC hind hq hL
  refine eq_bot_iff.2 ((lowerSpace_single_le hC hind hq hL hw hw0 j).trans ?_)
  rw [xMinus_top_eq_zero hC hind hq hL hw (by rw [if_neg hj.symm]; norm_num),
    Submodule.span_zero_singleton]

end top

section oneDimensional

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (h : finrank ℂ V = 1) {ω : I → ℂˣ} (hω : weightSpace C q V ω ≠ ⊥)

include h hω

omit hind in
/-- An element of nonzero weight acts as zero on a one-dimensional weight module. -/
theorem smul_eq_zero_of_finrank_eq_one {b : borel C q} {γ : I → ℤ} (hγ : γ ≠ 0)
    (hb : (b : QuantumLoop C q) ∈ adWeight C (qPow C q) (loopK C q) γ) (u : V) : b • u = 0 := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hω
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' w hw0).1 h u
  rw [smul_comm]
  have hm := Borel.act_mem_weightSpace_of_mem_adWeight b.2 hb hw
  rw [Borel.act_apply b.2] at hm
  obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' w hw0).1 h (b • w)
  change b • w ∈ _ at hm
  rw [Submodule.disjoint_def.1 ((Borel.iSupIndep_weightSpace C q V).pairwiseDisjoint
    (fun he : ω = ω * rootWeight C q γ => hγ ?_)) (b • w)
    (hd ▸ Submodule.smul_mem _ d hw) hm, smul_zero]
  rw [eq_comm, mul_eq_left, ← Borel.rootWeight_zero (C := C) (q := q)] at he
  exact Borel.rootWeight_injective hC hq he

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} (hp : IsNodeZeroPair C q e₀ f₀)

include hp

/-- The `e_o` act as zero on a one-dimensional weight module. -/
theorem nodeE_smul_eq_zero_of_finrank_eq_one (o : Option I) (u : V) : nodeE C q e₀ o • u = 0 :=
  smul_eq_zero_of_finrank_eq_one hC hq h hω (affineRoot_ne_zero hC hind o)
    (nodeE_mem_adWeight hp o) u

/-- **The monomials of nonzero degree in the `e_o` act as zero on a one-dimensional weight
module**, those of imaginary degree included. -/
theorem raisingSpan_smul_eq_zero_of_finrank_eq_one {β : Option I → ℕ} (hβ : β ≠ 0)
    {b : borel C q} (hb : b ∈ raisingSpan C q e₀ β) (u : V) : b • u = 0 := by
  induction hb using Submodule.span_induction generalizing u with
  | mem b hb =>
    obtain ⟨l, hl, rfl⟩ := hb
    rcases l.eq_nil_or_concat with rfl | ⟨l, o, rfl⟩
    · exact absurd (funext fun o => (hl o).symm.trans List.count_nil) hβ
    · rw [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_smul, nodeE_smul_eq_zero_of_finrank_eq_one hC hind hq h hω hp,
        smul_zero]
  | zero => exact zero_smul _ u
  | add b b' _ _ hb hb' => rw [add_smul, hb, hb', add_zero]
  | smul c b _ hb => rw [smul_assoc, hb, smul_zero]

end oneDimensional

end GarsideBaxter.Transfer
