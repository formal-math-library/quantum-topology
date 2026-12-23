import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.Crystal.Global.IntegralKernel

/-!
# A positive canonical basis up to signs is the canonical basis

Let `S` be a basis of `A_f` fixed by the bar involution and almost orthonormal, and let `M` be
the sums of the elements `q^n z` with `z` in `S`.  If `1` and all products `θ_i^(c) z`, `z` in
`S`, lie in `M`, then `S` is Lusztig's canonical basis: the signs are right.

## Main results

* `QuantumGroup.LusztigAlgebraB.notMem_lowerForm_succ_of_sub_mem`: the member of the global basis
  in the class of `f̃_i^c g`, with `ẽ_i g ∈ q L`, is not in `lowerForm C i (c + 1)`.
* `QuantumGroup.LusztigAlgebraB.IsCanonicalBasisUpToSign.canonicalBasis_eq_of_positive`: a
  positive canonical basis up to signs is the canonical basis.
-/

open scoped Pointwise RatFunc

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- If `g` is killed by `ẽ_i` modulo `q` and `G` is a member of the global basis congruent to
`f̃_i^c g` modulo `q`, then `G` is not a combination of products `θ_i^(s) y` with `s > c`. -/
theorem notMem_lowerForm_succ_of_sub_mem (h : IntegrableModule.RootForm.LoopOutput C) (i : I)
    (c : ℕ) {g G : LusztigAlgebraB C} (hG : G ∈ globalBasis C)
    (he : kashiwaraE C i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C)
    (hGg : G - (kashiwaraF C i ^ c) g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    G ∉ lowerForm C i (c + 1) := by
  intro hc
  obtain ⟨z, hz⟩ := exists_eq_theta_pow_mul_of_mem_lowerForm C i (c + 1) hc
  have h0 : (kashiwaraE C i ^ (c + 1)) ((kashiwaraF C i ^ c) g) = kashiwaraE C i g := by
    rw [pow_succ', Module.End.mul_apply, kashiwaraE_pow_kashiwaraF_pow_apply]
  have h1 := kashiwaraE_pow_mem_X_smul h i (c + 1) hGg
  rw [map_sub, h0] at h1
  have h2 := add_mem h1 he
  rw [sub_add_cancel] at h2
  have h3 := kashiwaraF_pow_mem_X_smul C i (c + 1) h2
  rw [hz, kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul, ← hz] at h3
  exact notMem_X_smul_of_mem_globalBasis hG h3

/-- The coordinate at a member of the global basis. -/
theorem exists_linearMap_globalBasis {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    ∃ φ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ,
      φ G = 1 ∧ ∀ G' ∈ globalBasis C, G' ≠ G → φ G' = 0 := by
  classical
  have hli := (isCanonicalBasisUpToSign_globalBasis C).2.2.2.linearIndependent
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    ((Finsupp.lapply (⟨G, hG⟩ : globalBasis C)).comp hli.repr)
  have key : ∀ G' : globalBasis C,
      φ (G' : LusztigAlgebraB C) = Finsupp.single G' (1 : RatFunc ℚ) ⟨G, hG⟩ := by
    intro G'
    have h1 := LinearMap.congr_fun hφ
      ⟨(G' : LusztigAlgebraB C), Submodule.subset_span (Set.mem_range_self G')⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.comp_apply,
      hli.repr_eq_single G' _ rfl] at h1
    exact h1
  refine ⟨φ, ?_, fun G' hG' hne => ?_⟩
  · rw [key ⟨G, hG⟩, Finsupp.single_eq_same]
  · rw [key ⟨G', hG'⟩, Finsupp.single_apply, if_neg fun e => hne (congrArg Subtype.val e)]

/-- The elements that are sums of products `q^n z` with `z` in `S`. -/
noncomputable def positiveSpan (S : Set (LusztigAlgebraB C)) : AddSubmonoid (LusztigAlgebraB C) :=
  AddSubmonoid.closure {v | ∃ n : ℤ, ∃ z ∈ S, v = ((RatFunc.X : RatFunc ℚ) ^ n) • z}

/-- If a linear form takes only the values `0` and `-1` on `S`, then on the sums of products
`q^n z`, `z` in `S`, its values have nonpositive coefficients at `q⁰`. -/
theorem coeff_zero_le_zero_of_mem_positiveSpan {S : Set (LusztigAlgebraB C)}
    (φ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ) (hφ : ∀ z ∈ S, φ z = 0 ∨ φ z = -1)
    {x : LusztigAlgebraB C} (hx : x ∈ positiveSpan S) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (φ x)).coeff 0 ≤ 0 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨n, z, hz, rfl⟩ := hv
    rw [map_smul, smul_eq_mul]
    rcases hφ z hz with h | h
    · rw [h, mul_zero, map_zero, HahnSeries.coeff_zero]
    · rw [h, mul_neg, mul_one, map_neg, HahnSeries.coeff_neg, neg_nonpos, map_zpow₀,
        show algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 from
          RatFunc.coe_X, ← RatFunc.single_zpow, HahnSeries.coeff_single]
      split_ifs <;> norm_num
  | zero => rw [map_zero, map_zero, HahnSeries.coeff_zero]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, HahnSeries.coeff_add]
    linarith

/-- **A positive canonical basis up to signs is the canonical basis.** -/
theorem IsCanonicalBasisUpToSign.canonicalBasis_eq_of_positive {S : Set (LusztigAlgebraB C)}
    (hS : IsCanonicalBasisUpToSign C S) (h1 : (1 : LusztigAlgebraB C) ∈ positiveSpan S)
    (hmul : ∀ (i : I) (c : ℕ), ∀ z ∈ S,
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * z ∈ positiveSpan S) :
    canonicalBasis C = S := by
  classical
  have h := IntegrableModule.RootForm.loopOutput C
  have hf := globalInv C
  rw [canonicalBasis_eq_globalBasis h hf]
  obtain ⟨e, he⟩ := (isCanonicalBasisUpToSign_globalBasis C).exists_equiv_eq_or_eq_neg hS
  -- a member of `S` other than `e G` has coordinate `0` at `G`
  have hsign : ∀ G : globalBasis C, (∀ φ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ,
      φ G = 1 → (∀ G' ∈ globalBasis C, G' ≠ (G : LusztigAlgebraB C) → φ G' = 0) →
      ∃ y ∈ positiveSpan S, φ y = 1) → (G : LusztigAlgebraB C) ∈ S := by
    intro G hy
    rcases he G with hG | hG
    · exact hG ▸ (e G).2
    · exfalso
      obtain ⟨φ, hφ1, hφ0⟩ := exists_linearMap_globalBasis G.2
      obtain ⟨y, hyS, hy1⟩ := hy φ hφ1 hφ0
      have hval : ∀ z ∈ S, φ z = 0 ∨ φ z = -1 := by
        intro z hz
        obtain ⟨G', hG'⟩ : ∃ G', e G' = ⟨z, hz⟩ := ⟨_, e.apply_symm_apply _⟩
        have hz' : (e G' : LusztigAlgebraB C) = z := congrArg Subtype.val hG'
        by_cases hGG : G' = G
        · right
          rw [← hz', hGG, hG, map_neg, hφ1]
        · left
          have h0 : φ (G' : LusztigAlgebraB C) = 0 :=
            hφ0 _ G'.2 fun e' => hGG (Subtype.ext e')
          rcases he G' with h' | h' <;> rw [← hz', h']
          · exact h0
          · rw [map_neg, h0, neg_zero]
      have h2 := coeff_zero_le_zero_of_mem_positiveSpan φ hval hyS
      rw [hy1, map_one, HahnSeries.coeff_one, if_pos rfl] at h2
      norm_num at h2
  have hsub : globalBasis C ⊆ S := by
    intro G hG
    obtain ⟨ξ, hGξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hG
    induction hd : ξ.degree using Nat.strong_induction_on generalizing ξ G with
    | _ d ih =>
      by_cases h0 : ξ = 0
      · subst h0
        refine hsign ⟨G, hG⟩ fun φ hφ _ => ⟨1, h1, ?_⟩
        rw [← eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hGξ]
        exact hφ
      · obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, hge, hGg, hL⟩ :=
          exists_sub_mem_lowerForm h hf h0 hG hGξ
        have hlt : η.degree < d := by
          rw [← hd, ← hηξ, map_add, Finsupp.degree_single]
          omega
        have hnot := notMem_lowerForm_succ_of_sub_mem h i c hG hge hGg
        refine hsign ⟨G, hG⟩ fun φ hφ1 hφ0 => ⟨_, hmul i c g (ih η.degree hlt hg η hgη rfl), ?_⟩
        have hvanish : ∀ x ∈ lowerForm C i (c + 1), φ x = 0 := by
          intro x hx
          have hxs := lowerForm_le_span_globalBasis_inter C i (Nat.le_add_left 1 c) hx
          clear hx
          induction hxs using Submodule.span_induction with
          | mem v hv =>
            refine hφ0 v hv.1 fun e' => hnot ?_
            subst e'
            exact hv.2
          | zero => exact map_zero φ
          | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
          | smul a v _ hv =>
            change φ ((a : RatFunc ℚ) • v) = 0
            rw [map_smul, hv, smul_zero]
        have h2 := hvanish _ hL
        rw [map_sub, sub_eq_zero] at h2
        exact h2.symm.trans hφ1
  refine Set.Subset.antisymm hsub fun z hz => ?_
  obtain ⟨G, hG⟩ : ∃ G, e G = ⟨z, hz⟩ := ⟨_, e.apply_symm_apply _⟩
  have hz' : (e G : LusztigAlgebraB C) = z := congrArg Subtype.val hG
  rcases he G with h' | h'
  · rw [← hz', h']
    exact G.2
  · exact absurd (hsub G.2) fun hc => by
      rw [← hz', h'] at hz
      exact hS.2.2.2.neg_notMem hc hz

end LusztigAlgebraB

end QuantumGroup
