/-
The highest monomial of a tensor product of simple modules.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.DefiningClauses
import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The highest monomial of a tensor product of simple modules

Top monomials multiply, so a tensor product of simple type 1 modules has a q-character with a top
monomial.  Reading weights off the q-character, this is the unique highest monomial of the module,
and its weight space is a line.

## Main statements

* `GarsideBaxter.Transfer.finrank_weightSpace_eq_sum`: weight multiplicities from the
  q-character.
* `GarsideBaxter.Transfer.exists_hasTopMonomial`: top monomials of tensor products of simples.
* `GarsideBaxter.Transfer.existsUnique_isHighestMonomial`: the unique highest monomial.
* `GarsideBaxter.Transfer.hasTopMonomial_of_isHighestMonomial`,
  `GarsideBaxter.Transfer.finrank_weightSpace_highest`: what a highest monomial gives.
* `GarsideBaxter.Transfer.exists_eq_neg_of_weightSpace_ne_bot`,
  `GarsideBaxter.Transfer.weightSpace_add_eq_bot_of_pos`: the weights near the highest one.
-/

open Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] in
/-- The weight of a monomial, written as in `IsHighestMonomial`. -/
theorem monomialWeight_apply (m : I × ℂˣ →₀ ℤ) (i : I) :
    monomialWeight m i = m.sum fun x e => if x.1 = i then e else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Pi.add_apply, hf, hg,
      Finsupp.sum_add_index' (fun x => by simp) fun x a b => by split_ifs <;> simp]
  | single x n =>
    rw [monomialWeight_single, Finsupp.sum_single_index (by simp)]
    simp [Pi.single_apply, eq_comm]

omit [DecidableEq I] in
/-- A character counts the dimensions of the weight spaces. -/
theorem coeff_character (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q) (y : I → ℤ) :
    (QuantumAffine.character C q W).coeff y = finrank ℂ (weightSpace C q W y) := by
  classical
  have hfin : {z : I → ℤ | weightSpace C q W z ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep
      (QuantumGroup.QuantumAffine.iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne'))
  have hsupp : (Function.support fun z : I → ℤ =>
      AddMonoidAlgebra.single z (finrank ℂ (weightSpace C q W z) : ℤ)) ⊆ ↑hfin.toFinset :=
    fun z hz => hfin.mem_toFinset.2 fun h => hz (by
      dsimp only
      rw [h, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero])
  rw [QuantumAffine.character, finsum_eq_sum_of_support_subset _ hsupp,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hfin.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [h, finrank_bot, Nat.cast_zero]

/-- The multiplicity of a weight is the sum of the coefficients of the monomials of that weight. -/
theorem finrank_weightSpace_eq_sum (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (W : TypeOneModule C q) (y : I → ℤ) :
    (finrank ℂ (weightSpace C q W y) : ℤ) =
      ∑ m ∈ (qCharacter C q W).coeff.support with monomialWeight m = y,
        (qCharacter C q W).coeff m := by
  rw [← coeff_character hq, character_eq_mapDomain_qCharacter hC hq W.typeOne,
    Finset.sum_filter]
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, Finsupp.mapDomain, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The weight of a monomial of the q-character is a weight. -/
theorem weightSpace_ne_bot_of_coeff_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (W : TypeOneModule C q) {m : I × ℂˣ →₀ ℤ} (hm : (qCharacter C q W).coeff m ≠ 0) :
    weightSpace C q W (monomialWeight m) ≠ ⊥ := fun h => by
  have h1 := finrank_weightSpace_eq_sum hC hq W (monomialWeight m)
  rw [h, finrank_bot, Nat.cast_zero] at h1
  exact hm ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => coeff_qCharacter_nonneg hq W r).1 h1.symm
    m (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hm, rfl⟩))

/-- Every weight is the weight of a monomial of the q-character. -/
theorem exists_coeff_ne_zero_of_weightSpace_ne_bot (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (W : TypeOneModule C q) {y : I → ℤ} (hy : weightSpace C q W y ≠ ⊥) :
    ∃ m, (qCharacter C q W).coeff m ≠ 0 ∧ monomialWeight m = y := by
  have h1 := finrank_weightSpace_eq_sum hC hq W y
  have hne : (finrank ℂ (weightSpace C q W y) : ℤ) ≠ 0 := by
    simpa [Submodule.finrank_eq_zero] using hy
  rw [h1] at hne
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨m, hm0, (Finset.mem_filter.1 hm).2⟩

omit [Fintype I] [DecidableEq I] in
/-- An ℓ-weight space is nonzero exactly when its monomial occurs in the q-character. -/
theorem lWeightSpace_ne_bot_iff (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q)
    (m : I × ℂˣ →₀ ℤ) : lWeightSpace C q W m ≠ ⊥ ↔ (qCharacter C q W).coeff m ≠ 0 := by
  rw [coeff_qCharacter_ne_zero_iff W.typeOne hq,
    lWeightSpace_eq_lSpace W.typeOne.1 (qPow_sub_inv_ne_zero hq)]

/-- The q-character of a tensor product of simple modules has a top monomial. -/
theorem exists_hasTopMonomial (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) :
    ∃ m, HasTopMonomial C q (qCharacter C q W) m := by
  refine isTensorOfSimples_induction
    (motive := fun W => ∃ m, HasTopMonomial C q (qCharacter C q W) m)
    (fun S hS => ?_) (fun W S T ih hS hT => ?_) hW
  · obtain ⟨m, -, -, -, -, -, hm⟩ := exists_highest_hasTopMonomial hC hq S
    exact ⟨m, hm⟩
  · obtain ⟨m, hm⟩ := ih
    obtain ⟨m', -, -, -, -, -, hm'⟩ := exists_highest_hasTopMonomial hC hq S
    exact ⟨m + m', qCharacter_of_isTensorProduct hC hind hq W S T hT ▸ hm.mul hC hq hm'⟩

/-- Below a top monomial every weight differs from the top one by positive combinations of simple
roots, and only the top monomial has the top weight. -/
theorem exists_height_of_hasTopMonomial {W : TypeOneModule C q} {top m : I × ℂˣ →₀ ℤ}
    (htop : HasTopMonomial C q (qCharacter C q W) top)
    (hm : (qCharacter C q W).coeff m ≠ 0) :
    ∃ ht : I → ℕ, (∀ j, monomialWeight top j - monomialWeight m j =
      ∑ i, C.cartan j i * (ht i : ℤ)) ∧ (ht = 0 → m = top) := by
  by_cases h : m = top
  · exact ⟨0, fun j => by simp [h], fun _ => h⟩
  obtain ⟨β, hβ, hβ0, hw⟩ := htop.exists_lower_weight h hm
  refine ⟨fun i => (β i).toNat, fun j => ?_, fun h0 => absurd (funext fun i => ?_) hβ0⟩
  · rw [← hw, Pi.add_apply, C.toWeight_apply, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.toNat_of_nonneg (hβ i), mul_comm]
  · have := congrFun h0 i
    have := hβ i
    simp only [Pi.zero_apply] at *
    omega

omit [DecidableEq I] in
/-- Two weights each below the other differ by nothing. -/
theorem height_eq_zero (hC : C.IsFiniteType) {ω ω' : I → ℤ} {ht ht' : I → ℕ}
    (h : ∀ j, ω j - ω' j = ∑ i, C.cartan j i * (ht i : ℤ))
    (h' : ∀ j, ω' j - ω j = ∑ i, C.cartan j i * (ht' i : ℤ)) : ht = 0 ∧ ω = ω' := by
  have h0 : (fun i => (ht i : ℤ) + ht' i) = 0 := hC.toWeight_injective (funext fun j => by
    simp only [C.toWeight_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_mul,
      Finset.sum_add_distrib]
    have := h j; have := h' j
    simp only [mul_comm (C.cartan j _)] at *
    omega)
  have hz : ht = 0 := funext fun i => by
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this ⊢
    omega
  exact ⟨hz, funext fun j => by simpa [hz, sub_eq_zero] using h j⟩

/-- A weight `ω + ∑ γ_i α_i`, `ω` highest, has every `γ_i ≤ 0`. -/
theorem exists_eq_neg_of_weightSpace_ne_bot (hC : C.IsFiniteType) {W : TypeOneModule C q}
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) {γ : I → ℤ}
    (hγ : weightSpace C q W (ω + C.toWeight γ) ≠ ⊥) : ∃ n : I → ℕ, γ = -fun i => (n i : ℤ) := by
  obtain ⟨n, hn⟩ := h.2.1 _ hγ
  refine ⟨n, hC.toWeight_injective (funext fun j => ?_)⟩
  have := hn j
  simp only [Pi.neg_apply, Pi.add_apply, C.toWeight_apply, neg_mul,
    Finset.sum_neg_distrib] at this ⊢
  simp only [mul_comm (C.cartan j _)] at this
  omega

/-- No weight lies above the highest one. -/
theorem weightSpace_add_eq_bot_of_pos (hC : C.IsFiniteType) {W : TypeOneModule C q}
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) {γ : I → ℤ}
    (hγ : 0 < ∑ i, γ i) : weightSpace C q W (ω + C.toWeight γ) = ⊥ := by
  by_contra hne
  obtain ⟨n, rfl⟩ := exists_eq_neg_of_weightSpace_ne_bot hC h hne
  exact absurd hγ (by simp [Finset.sum_nonneg])

/-- A top monomial is a highest monomial. -/
theorem isHighestMonomial_of_hasTopMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {W : TypeOneModule C q} {top : I × ℂˣ →₀ ℤ}
    (htop : HasTopMonomial C q (qCharacter C q W) top) :
    IsHighestMonomial C q W (monomialWeight top) top := by
  have h1 : (qCharacter C q W).coeff top ≠ 0 := by rw [htop.1]; exact one_ne_zero
  refine ⟨weightSpace_ne_bot_of_coeff_ne_zero hC hq W h1, fun y hy => ?_,
    (lWeightSpace_ne_bot_iff hq W top).2 h1, fun i => (monomialWeight_apply top i).symm⟩
  obtain ⟨m, hm, rfl⟩ := exists_coeff_ne_zero_of_weightSpace_ne_bot hC hq W hy
  obtain ⟨ht, hht, -⟩ := exists_height_of_hasTopMonomial htop hm
  exact ⟨ht, hht⟩

/-- A monomial of the q-character with the weight of the top monomial is the top monomial. -/
theorem eq_top_of_monomialWeight_eq (hC : C.IsFiniteType)
    {W : TypeOneModule C q} {top m : I × ℂˣ →₀ ℤ} (htop : HasTopMonomial C q (qCharacter C q W) top)
    (hm : (qCharacter C q W).coeff m ≠ 0) (hw : monomialWeight m = monomialWeight top) :
    m = top := by
  obtain ⟨ht, hht, h0⟩ := exists_height_of_hasTopMonomial htop hm
  exact h0 (height_eq_zero hC hht (ht' := 0) fun j => by simp [hw]).1

/-- A highest monomial is the top monomial, and its weight the highest weight. -/
theorem eq_of_isHighestMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {W : TypeOneModule C q} {ω : I → ℤ} {m top : I × ℂˣ →₀ ℤ}
    (htop : HasTopMonomial C q (qCharacter C q W) top) (h : IsHighestMonomial C q W ω m) :
    ω = monomialWeight top ∧ m = top := by
  obtain ⟨hω, hmax, hm, hwt⟩ := h
  obtain ⟨htop1, htopmax, -, -⟩ := isHighestMonomial_of_hasTopMonomial hC hq htop
  obtain ⟨ht, hht⟩ := hmax _ htop1
  obtain ⟨ht', hht'⟩ := htopmax _ hω
  obtain rfl := (height_eq_zero hC hht hht').2
  exact ⟨rfl, eq_top_of_monomialWeight_eq hC htop ((lWeightSpace_ne_bot_iff hq W m).1 hm)
    (funext fun i => (monomialWeight_apply m i).trans (hwt i))⟩

/-- A tensor product of simple modules has exactly one highest weight and highest monomial. -/
theorem existsUnique_isHighestMonomial (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) :
    ∃! top : (I → ℤ) × (I × ℂˣ →₀ ℤ), IsHighestMonomial C q W top.1 top.2 := by
  obtain ⟨m, hm⟩ := exists_hasTopMonomial hC hind hq hW
  refine ⟨(monomialWeight m, m), isHighestMonomial_of_hasTopMonomial hC hq hm, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := eq_of_isHighestMonomial hC hq hm hp
  exact Prod.ext h1 h2

/-- The highest monomial of a tensor product of simples is on top of its q-character, and has the
highest weight. -/
theorem hasTopMonomial_of_isHighestMonomial (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) :
    HasTopMonomial C q (qCharacter C q W) top ∧ monomialWeight top = ω := by
  obtain ⟨m, hm⟩ := exists_hasTopMonomial hC hind hq hW
  obtain ⟨rfl, rfl⟩ := eq_of_isHighestMonomial hC hq hm h
  exact ⟨hm, rfl⟩

/-- The highest weight space of a tensor product of simples is a line. -/
theorem finrank_weightSpace_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) :
    finrank ℂ (weightSpace C q W ω) = 1 := by
  obtain ⟨htop, rfl⟩ := hasTopMonomial_of_isHighestMonomial hC hind hq hW h
  have h1 := finrank_weightSpace_eq_sum hC hq W (monomialWeight top)
  rw [Finset.sum_eq_single top, htop.1] at h1
  · exact_mod_cast h1
  · intro m hm hne
    obtain ⟨hm, hw⟩ := Finset.mem_filter.1 hm
    exact absurd (eq_top_of_monomialWeight_eq hC htop (Finsupp.mem_support_iff.1 hm) hw) hne
  · intro hn
    refine absurd ?_ hn
    rw [Finset.mem_filter, Finsupp.mem_support_iff, htop.1]
    exact ⟨one_ne_zero, rfl⟩

/-- The highest weight space of a simple module is the line of any of its nonzero vectors. -/
theorem weightSpace_highest_eq_span (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) W]
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (hW : IsHighestMonomial C q W ω top) {w : W} (hw0 : w ≠ 0)
    (hw : w ∈ weightSpace C q W ω) : weightSpace C q W ω = ℂ ∙ w := by
  have h1 := finrank_weightSpace_highest hC hind hq
    (isTensorOfSimples_of_isSimpleModule W inferInstance) hW
  have := Module.finite_of_finrank_eq_succ h1
  exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
    (by rw [finrank_span_singleton hw0, h1])).symm

end GarsideBaxter.Transfer
