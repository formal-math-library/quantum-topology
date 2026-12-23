import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Lemmas.FurtherTheorems.ExchangePattern.Ratio
import Canon.FurtherTheorems.ExchangePatterns

/-!
# The Laurent phenomenon for exchange patterns

Let `M` be an exchange pattern with coefficients in an abelian group, which need not be normalised,
and whose exchange matrices need not be skew-symmetrizable. Every cluster variable is a Laurent
polynomial in every cluster.

The pattern is compared with a pattern in which the coefficients are normalised by a choice between
`p` and `1` for every `p` of the group. The cluster variables of the two differ by factors in the
group.

* `FurtherTheorems.ExchangePatterns.choiceRule`: the normalisation.
* `FurtherTheorems.ExchangePatterns.isLaurentPolynomial_cluster_foldl`: the Laurent phenomenon along a
  path.
* `FurtherTheorems.ExchangePatterns.exists_foldl_step`: every two vertices are joined by a path.
-/

open MvPolynomial ClusterAlgebra Cluster Cluster.LaurentPhenomenon FurtherTheorems.LaurentPhenomenon

namespace FurtherTheorems.ExchangePatterns

open ExchangePatternsModel

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

variable (P) in
/-- An element of `P` that is its own inverse is `1`. -/
theorem eq_one_of_eq_inv {p : P} (h : p = p⁻¹) : p = 1 := by
  have h1 : (MonoidAlgebra.of ℤ P p - 1) * (MonoidAlgebra.of ℤ P p + 1) = 0 := by
    have h2 : MonoidAlgebra.of ℤ P p * MonoidAlgebra.of ℤ P p = 1 := by
      rw [← map_mul]
      nth_rw 1 [h]
      rw [inv_mul_cancel, map_one]
    linear_combination h2
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact MonoidAlgebra.of_injective ((sub_eq_zero.1 h2).trans (map_one _).symm)
  · have h3 := congrArg (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)) h2
    simp at h3

open Classical in
variable (P) in
/-- A coefficient rule that takes one of `p` and `1` for every `p`. -/
noncomputable def choiceRule : CoeffRule P (MonoidAlgebra ℤ P) where
  h p := if WellOrderingRel p⁻¹ p then p else 1
  h_inv p := by
    rw [inv_inv]
    rcases trichotomous_of WellOrderingRel p p⁻¹ with h | h | h
    · rw [if_pos h, if_neg (asymm h), one_mul]
    · rw [eq_one_of_eq_inv P h]
      simp
    · rw [if_neg (asymm h), if_pos h, mul_inv_cancel]
  ψ := (Units.map (MonoidAlgebra.of ℤ P)).comp toUnits.toMonoidHom
  add_ne_zero p q h := by
    have h1 := congrArg (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)) h
    simp at h1

variable [Fintype I] [DecidableEq I] (M : ExchangePattern P I)

/-- The data of a vertex of the pattern, with one frozen label for every label. -/
noncomputable def patternData (t : RegularTree I) : Data I I P where
  y := coeffRatio M t
  col j := Sum.elim (fun l => M.exchangeMatrix t l j) (Pi.single j 1)

omit [Fintype I] in
/-- The exchange matrices of a pattern obey the sign rule after all mutations. -/
theorem valid_patternData (t : RegularTree I) : (patternData M t).Valid := by
  intro w
  have h0 : ∀ j l, (patternData M t).col j (Sum.inl l) = M.exchangeMatrix t l j := fun _ _ => rfl
  generalize (patternData M t).col = col at h0
  induction w generalizing t col with
  | nil =>
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · rw [List.foldl_nil, h0, exchangeMatrix_self]
    · rw [List.foldl_nil, h0, h0]
      exact exchangeMatrix_neg_iff M t i j
  | cons k w ih =>
    refine ih (t.step k) _ fun j l => ?_
    by_cases hj : j = k
    · subst hj
      rw [exchangeMatrix_step_self, mutCol, if_pos rfl, h0]
    · rw [exchangeMatrix_step M t hj, mutCol, if_neg hj]
      simp only [Sum.inl.injEq, h0]
      by_cases hl : l = k
      · rw [if_pos hl, if_pos hl, hl]
      · rw [if_neg hl, if_neg hl]

/-- The columns of the data of a vertex are independent. -/
theorem indep_patternData (t : RegularTree I) :
    (patternData M t).Indep := fun c hc => by
  funext j
  simpa [patternData, Pi.single_apply] using hc (Sum.inr j)

omit [IsDomain (MonoidAlgebra ℤ P)] in
/-- A product of powers after one of the bases has been changed. -/
theorem prod_update_zpow (c : I → P) (k : I) (q : P) (e : I → ℤ) :
    ∏ l, Function.update c k q l ^ e l = (∏ l, c l ^ e l) * (q * (c k)⁻¹) ^ e k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun l => c l ^ e l) (Finset.mem_univ k), Function.update_self,
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)],
    mul_zpow, inv_zpow, mul_right_comm, mul_comm (c k ^ e k), mul_assoc (q ^ e k),
    inv_mul_cancel, mul_one]

/-- The products of powers that belong to the columns of the exchange matrix at the two ends of an
edge. -/
theorem prod_zpow_exchangeMatrix_step (t : RegularTree I) {j k : I} (hj : j ≠ k) (c : I → P) :
    ∏ l, c l ^ (-M.exchangeMatrix (t.step k) l j) =
      (∏ l, c l ^ (-M.exchangeMatrix t l j)) *
        (∏ l, c l ^ max (M.exchangeMatrix t l k) 0) ^ (-max (M.exchangeMatrix t k j) 0) *
        (∏ l, c l ^ max (-M.exchangeMatrix t l k) 0) ^ max (-M.exchangeMatrix t k j) 0 *
        c k ^ (2 * M.exchangeMatrix t k j) := by
  have h : ∀ l, c l ^ (-M.exchangeMatrix (t.step k) l j) = c l ^ (-M.exchangeMatrix t l j) *
      (c l ^ max (M.exchangeMatrix t l k) 0) ^ (-max (M.exchangeMatrix t k j) 0) *
      (c l ^ max (-M.exchangeMatrix t l k) 0) ^ max (-M.exchangeMatrix t k j) 0 *
      if l = k then c k ^ (2 * M.exchangeMatrix t k j) else 1 := fun l => by
    rw [exchangeMatrix_step M t hj]
    by_cases hl : l = k
    · subst hl
      rw [if_pos rfl, if_pos rfl, exchangeMatrix_self, ← zpow_mul, ← zpow_mul, ← zpow_add,
        ← zpow_add, ← zpow_add]
      congr 1
      simp
      ring
    · rw [if_neg hl, if_neg hl, mul_one, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      ring
  rw [Finset.prod_congr rfl fun l _ => h l, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_zpow, Finset.prod_zpow, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ k)]

omit [DecidableEq I] [IsDomain (MonoidAlgebra ℤ P)] in
/-- A product of powers with the opposite exponents, through their positive and negative parts. -/
theorem prod_zpow_neg (c : I → P) (b : I → ℤ) :
    ∏ l, c l ^ (-b l) = (∏ l, c l ^ max (b l) 0)⁻¹ * ∏ l, c l ^ max (-b l) 0 := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← zpow_neg, ← zpow_add]
  congr 1
  omega

/-- **The Laurent phenomenon.** The cluster variables of the vertex at the end of a path are Laurent
polynomials in the cluster of the first vertex of the path. -/
theorem isLaurentPolynomial_cluster_foldl (t₀ : RegularTree I) (w : List I) (i : I) :
    IsLaurentPolynomial M t₀ (M.cluster (w.foldl (fun t k => t.step k) t₀) i) := by
  let A := MonoidAlgebra ℤ P
  let F := AmbientField P I
  let L := AddMonoidAlgebra A (I ⊕ I → ℤ)
  let K := FractionRing L
  let f : A →+* K := scalars I I A
  let R := choiceRule P
  let S' : Seed I I P K := genericSeed A (patternData M t₀)
  have hev : S'.ev f = algebraMap L K := genericSeed_ev _
  have hgood : S'.IsGood f :=
    isGood_genericSeed (valid_patternData M t₀) (indep_patternData M t₀)
  -- setting the frozen variables to `1`
  let SF : Seed I I P F :=
    { D := S'.D
      X := Sum.elim (fun l => Units.mk0 (M.cluster t₀ l) (cluster_ne_zero M t₀ l)) 1 }
  let π : L →+* F := SF.ev (algebraMap A F)
  have hπ : ∀ r : L, IsLaurentPolynomial M t₀ (π r) := ev_mem SF fun l => by
    rcases l with l | l
    · exact ⟨Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
    · simp [SF, one_mem]
  let χ : P →* F := (algebraMap A F).toMonoidHom.comp (MonoidAlgebra.of ℤ P)
  have key : ∃ (T' : Seed I I P K) (c : I → P), Path R f w S' T' ∧
      (∀ j l, T'.D.col j (Sum.inl l) =
        M.exchangeMatrix (w.foldl (fun t k => t.step k) t₀) l j) ∧
      (∀ j, T'.D.y j = coeffRatio M (w.foldl (fun t k => t.step k) t₀) j *
        ∏ l, c l ^ (-M.exchangeMatrix (w.foldl (fun t k => t.step k) t₀) l j)) ∧
      (∀ l, T'.X (Sum.inr l) = S'.X (Sum.inr l)) ∧
      ∀ l r, algebraMap L K r = T'.X (Sum.inl l) →
        π r = χ (c l) * M.cluster (w.foldl (fun t k => t.step k) t₀) l := by
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨S', 1, rfl, fun _ _ => rfl, fun j => ?_, fun _ => rfl, fun l r hr => ?_⟩
      · simp only [Pi.one_apply, one_zpow, Finset.prod_const_one, mul_one]
        rfl
      · have : r = .single (Pi.single (Sum.inl l) 1) 1 := IsFractionRing.injective L K hr
        rw [this, show π _ = _ from SF.ev_single_single _ _, Pi.one_apply, map_one, one_mul]
        rfl
    | append_singleton w k ih =>
      obtain ⟨U₁, c, hw, hB, hy, hfr, hx⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize w.foldl (fun t k => t.step k) t₀ = t at hB hy hx
      obtain ⟨U₂, hU₂⟩ := U₁.exists_isStep R (hw.isGood hgood).injective k
      set c' := (R.h (U₁.D.y k))⁻¹ * (∏ l, c l ^ max (-M.exchangeMatrix t l k) 0) *
        (M.mono (t.step k) k).coeff⁻¹ * (c k)⁻¹ with hc'
      refine ⟨U₂, Function.update c k c', hw.concat hU₂, fun j l => ?_, fun j => ?_, fun l => ?_,
        fun l r hr => ?_⟩
      · simp only [hU₂.data, Data.mut]
        by_cases hj : j = k
        · subst hj
          rw [exchangeMatrix_step_self, mutCol, if_pos rfl, hB]
        · rw [exchangeMatrix_step M t hj, mutCol, if_neg hj]
          simp only [Sum.inl.injEq, hB]
          by_cases hl : l = k
          · rw [if_pos hl, if_pos hl, hl]
          · rw [if_neg hl, if_neg hl]
      · rw [prod_update_zpow]
        simp only [hU₂.data, Data.mut]
        by_cases hj : j = k
        · subst hj
          rw [if_pos rfl, exchangeMatrix_self, neg_zero, zpow_zero, mul_one, coeffRatio_step_self,
            hy, mul_inv, ← Finset.prod_inv_distrib]
          congr 1
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [exchangeMatrix_step_self, zpow_neg, inv_inv, neg_neg]
        · have hβ : M.exchangeMatrix t k j = max (M.exchangeMatrix t k j) 0 -
            max (-M.exchangeMatrix t k j) 0 := by omega
          rw [if_neg hj, prod_zpow_exchangeMatrix_step M t hj, coeffRatio_step M t hj,
            exchangeMatrix_step M t hj, if_pos rfl, hB, hc']
          generalize R.h (U₁.D.y k) = η
          rw [hy, hy, prod_zpow_neg c fun l => M.exchangeMatrix t l k, show coeffRatio M t k =
            (M.mono t k).coeff / (M.mono (t.step k) k).coeff from rfl]
          generalize max (M.exchangeMatrix t k j) 0 = β₁ at hβ ⊢
          generalize max (-M.exchangeMatrix t k j) 0 = β₂ at hβ ⊢
          rw [hβ]
          refine Additive.ofMul.injective ?_
          simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_zpow]
          module
      · rw [hU₂.others _ (by simp), hfr]
      · by_cases hl : l = k
        · subst hl
          -- Laurent polynomials for the old variables
          have hold : ∀ a, ∃ r : L, algebraMap L K r = U₁.X a ∧
              π r = Sum.elim (fun l => χ (c l) * M.cluster t l) (fun _ => 1) a := by
            intro a
            obtain ⟨r, hr⟩ := hw.mem_range hgood a
            rw [hev] at hr
            rcases a with a | a
            · exact ⟨r, hr, hx a r hr⟩
            · refine ⟨.single (Pi.single (Sum.inr a) 1) 1, ?_, ?_⟩
              · rw [hfr]
                rfl
              · rw [show π _ = _ from SF.ev_single_single _ _]
                simp [SF]
          choose q hq hq' using hold
          have h0 : ∀ a : A, π (.single 0 a) = algebraMap A F a := fun a => by
            rw [show π _ = _ from SF.ev_single _ _ _]
            simp
          have h2 := map_mul_map hU₂ π hq hr
          simp only [h0, hq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_pow,
            Finset.prod_const_one, mul_one, hB, mul_pow, Finset.prod_mul_distrib] at h2
          have hmono : ∀ (m : ExchangeMonomial P I) (b : I → ℤ),
              (∀ l, (m.exp l : ℤ) = max (b l) 0) → aeval (M.cluster t) m.toMvPolynomial =
                χ m.coeff * ∏ l, M.cluster t l ^ (b l).toNat := by
            intro m b hb
            rw [ExchangeMonomial.toMvPolynomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
            congr 1
            refine Finset.prod_congr rfl fun l _ => ?_
            congr 1
            have := hb l
            omega
          have h3 := (cluster_step M t l).2
          rw [aeval_exchangePolynomial, hmono _ _ fun a => exp_eq_max M t a l,
            hmono _ _ fun a => exp_step_eq_max M t a l] at h3
          have hψ : ∀ p : P, algebraMap A F ((R.ψ p : Aˣ) : A) = χ p := fun p => rfl
          have hprod : ∀ b : I → ℤ, ∏ a, χ (c a) ^ (b a).toNat = χ (∏ a, c a ^ max (b a) 0) := by
            intro b
            rw [map_prod]
            refine Finset.prod_congr rfl fun a _ => ?_
            rw [← Int.toNat_eq_max, zpow_natCast, map_pow]
          rw [hψ, hψ, hprod, hprod, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul] at h2
          have e1 : U₁.D.y l * (R.h (U₁.D.y l))⁻¹ * ∏ a, c a ^ max (M.exchangeMatrix t a l) 0 =
              c l * c' * (M.mono t l).coeff := by
            rw [hc']
            generalize R.h (U₁.D.y l) = η
            rw [hy, prod_zpow_neg c fun a => M.exchangeMatrix t a l, coeffRatio]
            refine Additive.ofMul.injective ?_
            simp only [ofMul_mul, ofMul_inv, ofMul_div]
            module
          have e2 : (R.h (U₁.D.y l))⁻¹ * ∏ a, c a ^ max (-M.exchangeMatrix t a l) 0 =
              c l * c' * (M.mono (t.step l) l).coeff := by
            rw [hc']
            refine Additive.ofMul.injective ?_
            simp only [ofMul_mul, ofMul_inv]
            module
          rw [e1, e2] at h2
          rw [Function.update_self]
          refine mul_left_cancel₀ (mul_ne_zero ((Group.isUnit (c l)).map χ).ne_zero
            (cluster_ne_zero M t l)) (h2.trans ?_)
          simp only [map_mul]
          linear_combination -(χ (c l) * χ c') * h3
        · rw [Function.update_of_ne hl, (cluster_step M t k).1 l hl]
          exact hx l r (by rw [hr, hU₂.others _ (by simpa using hl)])
  obtain ⟨T', c, hw, -, -, -, hx⟩ := key
  obtain ⟨r, hr⟩ := hw.mem_range hgood (Sum.inl i)
  rw [hev] at hr
  have h1 := hx i r hr
  have h2 : M.cluster (w.foldl (fun t k => t.step k) t₀) i = χ (c i)⁻¹ * π r := by
    rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [h2]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (hπ r)

omit [IsDomain (MonoidAlgebra ℤ P)] [CommGroup P] [Fintype I] in
/-- Every two vertices of the regular tree are joined by a path. -/
theorem exists_foldl_step (t t' : RegularTree I) :
    ∃ w : List I, w.foldl (fun t k => t.step k) t = t' := by
  have h0 : ∀ t : RegularTree I, ∃ w : List I, w.foldl (fun t k => t.step k) .root = t ∧
      ∃ w : List I, w.foldl (fun t k => t.step k) t = .root := by
    rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨[], rfl, [], rfl⟩
    | cons k w ih =>
      obtain ⟨u, hu, v, hv⟩ := ih hw.tail
      have hs : RegularTree.step k ⟨k :: w, hw⟩ = ⟨w, hw.tail⟩ := dif_pos rfl
      have hs' : RegularTree.step k ⟨w, hw.tail⟩ = ⟨k :: w, hw⟩ :=
        (congrArg (RegularTree.step k) hs.symm).trans (step_step _ _)
      exact ⟨u ++ [k], List.foldl_append.trans ((congrArg (RegularTree.step k) hu).trans hs'),
        k :: v, (congrArg (fun s => v.foldl (fun t k => RegularTree.step k t) s) hs).trans hv⟩
  obtain ⟨-, -, u, hu⟩ := h0 t
  obtain ⟨v, hv, -⟩ := h0 t'
  exact ⟨u ++ v, by rw [List.foldl_append, hu, hv]⟩

end FurtherTheorems.ExchangePatterns
