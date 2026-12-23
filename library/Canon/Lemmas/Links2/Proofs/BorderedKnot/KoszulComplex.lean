import Canon.Lemmas.BorderedKnot.Duality.KoszulComplex
import Canon.Lemmas.Links2.BorderedKnot.InverseModule

/-!
# The Koszul complex of a slice algebra

The proofs show that the algebra of a slice is Koszul dual to the algebra of the complementary
states with the complex of all linear maps from the second algebra to the first. The official
version is the candidate for the inverse of the canonical type `DD` bimodule,
`Published2.BorderedKnot.inverseModule`: the linear maps of finite rank that exchange complementary
idempotents. On these maps the two differentials agree. On all linear maps the differential of the
proofs is the official one on the part that exchanges complementary idempotents, and only the sum of
the differentials of the two algebras on the rest.

## Main statements

* `Published2.Links.BorderedKnot.dualAlgebra_eq`: the algebra of the complementary states.
* `Published2.Links.BorderedKnot.dKoszul_eq_inverseDifferential`: the differentials.
* `Published2.Links.BorderedKnot.dKoszul_eq`: the differential of the proofs on every linear map.
* `Published2.Links.BorderedKnot.mem_inverseModule_of_inBlock`: the blocks on which the proofs
  compute the homology lie in the official module.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot Published2.BorderedKnot SliceAlgebra SliceState PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- **The algebra of the complementary states is an official slice algebra**, for the complementary
number of intervals and the complementary set of upward points. -/
theorem dualAlgebra_eq (m k : ℕ) (S : Finset ℕ) :
    Duality.DualAlgebra m k S = SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  rfl

/-! ### The states of a letter -/

/-- The states of a pure element of weight a half at one point differ by a step there. -/
theorem isStep_of_weight {p : PureElement m k S} {i : ℕ} (hi : 1 ≤ i)
    (hw : p.weight = Pi.single i 1) : IsStep i p.right p.left := by
  have h0 : ∀ t, t ≠ i → countFrom p.left.1 t = countFrom p.right.1 t := fun t ht => by
    have := p.min_le t
    rw [hw, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  have h1 := p.min_le i
  have h2 := p.parity i
  rw [hw, Pi.single_eq_same, Nat.cast_one] at h1 h2
  have h1' := abs_le.1 h1
  have hmem : ∀ (x : IdemState m k) t, t ∈ x.1 ↔ countFrom x.1 t = countFrom x.1 (t + 1) + 1 :=
    fun x t => by
      have h := countFrom_eq_succ_add_ind x.1 t
      unfold ind at h
      split_ifs at h with ht
      · exact iff_of_true ht h
      · exact iff_of_false ht (by omega)
  have hb : ∀ (x : IdemState m k) t, countFrom x.1 t = countFrom x.1 (t + 1) ∨
      countFrom x.1 t = countFrom x.1 (t + 1) + 1 := fun x t => by
    have h := countFrom_eq_succ_add_ind x.1 t
    unfold ind at h
    split_ifs at h <;> omega
  have e : i - 1 + 1 = i := by omega
  have a1 := hb p.left i
  have a2 := hb p.right i
  have a3 := hb p.left (i - 1)
  have a4 := hb p.right (i - 1)
  have a5 := h0 (i + 1) (by omega)
  have a6 := h0 (i - 1) (by omega)
  rw [e] at a3 a4
  have hodd : countFrom p.left.1 i - countFrom p.right.1 i = 1 ∨
      countFrom p.left.1 i - countFrom p.right.1 i = -1 := by
    rcases h2 with ⟨c, hc⟩
    omega
  rw [isStep_iff]
  simp only [hmem, e]
  refine ⟨hi, by omega, by omega, by omega, fun t ht ht' => ?_⟩
  rw [h0 t ht', h0 (t + 1) (by omega)]

/-- The states of a pure element of weight one at one point agree. -/
theorem left_eq_right_of_weight {p : PureElement m k S} {i c : ℕ} (hc : c = 0 ∨ c = 2)
    (hw : p.weight = Pi.single i c) : p.left = p.right := by
  have h0 : ∀ t, t ≠ i → countFrom p.left.1 t = countFrom p.right.1 t := fun t ht => by
    have := p.min_le t
    rw [hw, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  refine IdemState.ext_countFrom fun t => ?_
  rcases eq_or_ne t i with rfl | ht
  · have h1 := abs_le.1 (p.min_le t)
    obtain ⟨r, hr⟩ := p.parity t
    rw [hw, Pi.single_eq_same] at h1 hr
    have h3 := countFrom_eq_succ_add_ind p.left.1 t
    have h4 := countFrom_eq_succ_add_ind p.right.1 t
    have h5 := h0 (t + 1) (by omega)
    unfold ind at h3 h4
    rcases hc with rfl | rfl <;> split_ifs at h3 h4 <;> push_cast at h1 hr <;> omega
  · exact h0 t ht

/-! ### The terms at one point -/

/-- The exterior generator at a state. -/
theorem genC_mul_idempotent {i : ℕ} (hi : i ∈ S ∩ Finset.Icc 1 m) (x : IdemState m k) :
    (genC i : SliceAlgebra m k S) * idempotent x = ofOption (ofData x x (fun _ => 0) {i}) := by
  have h := sum_ofData_mul (S := S) (PureElement.idem x) (fun _ => 0) {i} (fun t => by simp)
    (fun _ _ => rfl) (Finset.singleton_subset_iff.2 hi) (Finset.disjoint_empty_right _)
  rw [genC_eq_sum]
  exact h.trans (congrArg ofOption (by simp [PureElement.idem]))

/-- The total weight of a letter. -/
theorem totalWeight_eq_one_or_two {p : PureElement m k S} (hp : p.IsLetter) {i : ℕ}
    (hi : p.totalWeight i ≠ 0) : p.totalWeight i = 1 ∨ p.totalWeight i = 2 := by
  obtain ⟨j, hj, h0⟩ := hp
  rcases eq_or_ne i j with rfl | h
  exacts [hj, absurd (h0 i h) hi]

section Pair

variable {x : IdemState m k}
  {a : Module.Dual SliceField (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S))}
  {b : SliceAlgebra m k S}

/-- The term of a letter vanishes when it does not end at the idempotent of the pair. -/
theorem letter_term_eq_zero (h : IsPair x a b) {p : PureElement m k S} (hp : p.right ≠ x) (ξ) :
    basisElem p * a.smulRight b (ξ * letterMap p) = 0 := by
  have h0 : (basisElem p * idempotent x : SliceAlgebra m k S) = 0 := by
    refine (ofOption_mul_ofOption (some p) (some (PureElement.idem x))).trans ?_
    exact congrArg ofOption (if_neg fun h' => hp h'.1)
  rw [LinearMap.smulRight_apply, mul_smul_slice, ← h.right, ← mul_assoc, h0, zero_mul, smul_zero]

/-- The letters of weight a half at a point give the terms of the shifts. -/
theorem sum_half_letters (h : IsPair x a b) {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (ξ) :
    ∑ p ∈ letters, (if p.totalWeight i = 1 then
      basisElem p * a.smulRight b (ξ * letterMap p) else 0) =
      shiftTwist m k S i (a.smulRight b) ξ := by
  classical
  have hi1 := (Finset.mem_Icc.1 hi).1
  have hshape : ∀ p ∈ (letters : Finset (PureElement m k S)), p.totalWeight i = 1 →
      p.weight = Pi.single i 1 ∧ p.gens = ∅ := fun p hp h1 => by
    obtain ⟨j, -, -, ⟨hw, hg⟩ | ⟨hw, hg⟩ | ⟨hw, hg⟩⟩ := (mem_letters.1 hp).shape
    · have : i = j := by
        by_contra hne
        simp [totalWeight, hw, hg, hne] at h1
      exact ⟨this ▸ hw, hg⟩
    all_goals
      rcases eq_or_ne i j with rfl | hne
      · simp [totalWeight, hw, hg] at h1
      · simp [totalWeight, hw, hg, hne] at h1
  by_cases hy : ∃ y, IsStep i x y
  · obtain ⟨y, hy⟩ := hy
    rw [h.shiftTwist_apply hy]
    cases ho : ofData (S := S) y x (Pi.single i 1) ∅ with
    | none => exact absurd (congrArg ofOption ho) hy.symm.monomial_ne_zero
    | some q =>
      obtain ⟨hl, hr, hw, hg⟩ := data_of_ofData ho
      have hq1 : q.totalWeight = Pi.single i 1 := by
        funext t
        simp [totalWeight, hw, hg]
      have hq : q.IsLetter := ⟨i, .inl (by rw [hq1, Pi.single_eq_same]), fun t ht => by
        rw [hq1, Pi.single_eq_of_ne ht]⟩
      have hpar : letterMap q = monomial _ (complement y) (complement x) (Pi.single i 1) := by
        refine congrArg ofOption ?_
        rw [partner, if_pos hq, hl, hr, hq1]
        have h2 : ∀ t, q.weight t ≠ 2 := fun t => by
          rw [hw, Pi.single_apply]
          split_ifs <;> simp
        simp only [h2, if_false, Finset.filter_false]
        rfl
      rw [Finset.sum_eq_single q]
      · have hm : monomial S y x (Pi.single i 1) = basisElem q := congrArg ofOption ho
        rw [if_pos (by rw [hq1, Pi.single_eq_same]), LinearMap.smulRight_apply, mul_smul_slice,
          hpar, hm]
      · intro p hp hpq
        split_ifs with h1
        · obtain ⟨hpw, hpg⟩ := hshape p hp h1
          refine letter_term_eq_zero h (fun hpr => hpq ?_) ξ
          have hs := hpr ▸ isStep_of_weight hi1 hpw
          exact PureElement.ext ((hs.unique hy).trans hl.symm) (hpr.trans hr.symm)
            (hpw.trans hw.symm) (hpg.trans hg.symm)
        · rfl
      · exact fun h' => absurd (mem_letters.2 hq) h'
  · rw [h.shiftTwist_eq_zero (not_exists.1 hy), LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    split_ifs with h1
    · exact letter_term_eq_zero h
        (fun hpr => hy ⟨_, hpr ▸ isStep_of_weight hi1 (hshape p hp h1).1⟩) ξ
    · rfl

/-- The letters of weight one at a point give the terms of the variable and of the exterior
generator. -/
theorem sum_full_letters (h : IsPair x a b) {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (ξ) :
    ∑ p ∈ letters, (if p.totalWeight i = 2 then
      basisElem p * a.smulRight b (ξ * letterMap p) else 0) =
      pointTwist m k S i (a.smulRight b) ξ := by
  classical
  have hshape : ∀ p ∈ (letters : Finset (PureElement m k S)), p.totalWeight i = 2 →
      p.weight = Pi.single i 2 ∧ p.gens = ∅ ∨ p.weight = Pi.single i 0 ∧ p.gens = {i} :=
    fun p hp h1 => by
      obtain ⟨j, -, -, ⟨hw, hg⟩ | ⟨hw, hg⟩ | ⟨hw, hg⟩⟩ := (mem_letters.1 hp).shape
      · rcases eq_or_ne i j with rfl | hne
        · simp [totalWeight, hw, hg] at h1
        · simp [totalWeight, hw, hg, hne] at h1
      all_goals
        have : i = j := by
          by_contra hne
          simp [totalWeight, hw, hg, hne] at h1
        subst this
      exacts [.inl ⟨hw, hg⟩, .inr ⟨hw, hg⟩]
  by_cases hS : i ∈ S
  · have hiS : i ∈ S ∩ Finset.Icc 1 m := Finset.mem_inter.2 ⟨hS, hi⟩
    rw [pointTwist, if_pos hS, h.twist_apply, varU_mul_idempotent hi, genC_mul_idempotent hiS]
    obtain ⟨q, ho⟩ : ∃ q, ofData (S := S) x x (fun _ => 0) {i} = some q :=
      ⟨_, dif_pos ⟨fun t => by simp, fun t => by simp, fun _ _ => rfl,
        Finset.singleton_subset_iff.2 hiS, not_vanishes_zero m x.1⟩⟩
    obtain ⟨hl, hr, hw, hg⟩ := data_of_ofData ho
    have hq1 : q.totalWeight = Pi.single i 2 := by
      funext t
      simp [totalWeight, hw, hg, Pi.single_apply]
    have hq : q.IsLetter := ⟨i, .inr (by rw [hq1, Pi.single_eq_same]), fun t ht => by
      rw [hq1, Pi.single_eq_of_ne ht]⟩
    have hpar : letterMap q = monomial _ (complement x) (complement x) (Pi.single i 2) := by
      refine congrArg ofOption ?_
      rw [partner, if_pos hq, hl, hr, hq1]
      simp only [hw, OfNat.zero_ne_ofNat, if_false, Finset.filter_false]
      rfl
    rw [Finset.sum_eq_single q]
    · rw [if_pos (by rw [hq1, Pi.single_eq_same]), LinearMap.smulRight_apply, mul_smul_slice,
        hpar, ho]
      rfl
    · intro p hp hpq
      split_ifs with h1
      · rcases hshape p hp h1 with ⟨hpw, hpg⟩ | ⟨hpw, hpg⟩
        · have h0 : letterMap p = 0 := by
            refine congrArg ofOption (a₂ := none) ?_
            rw [partner, if_pos (mem_letters.1 hp)]
            refine dif_neg fun h' => ?_
            have := h'.2.2.2.1 (Finset.mem_filter.2 ⟨hi, by rw [hpw, Pi.single_eq_same]⟩)
            exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 this).1).2 hS
          rw [h0, mul_zero, map_zero, mul_zero]
        · refine letter_term_eq_zero h (fun hpr => hpq ?_) ξ
          have hlr := left_eq_right_of_weight (.inl rfl) hpw
          refine PureElement.ext (hlr.trans (hpr.trans hl.symm)) (hpr.trans hr.symm)
            (hpw.trans ?_) (hpg.trans hg.symm)
          rw [hw, Pi.single_zero]
          rfl
      · rfl
    · exact fun h' => absurd (mem_letters.2 hq) h'
  · rw [pointTwist, if_neg hS, h.twist_apply, varU_mul_idempotent hi]
    have hfull : ∀ p ∈ (letters : Finset (PureElement m k S)), p.totalWeight i = 2 →
        p.weight = Pi.single i 2 ∧ p.gens = ∅ ∧ p.left = p.right := fun p hp h1 => by
      rcases hshape p hp h1 with ⟨hpw, hpg⟩ | ⟨-, hpg⟩
      · exact ⟨hpw, hpg, left_eq_right_of_weight (.inr rfl) hpw⟩
      · have := p.gens_subset (hpg ▸ Finset.mem_singleton_self i)
        exact absurd (Finset.mem_inter.1 this).1 hS
    cases ho : ofData (S := S) x x (Pi.single i 2) ∅ with
    | none =>
      have hm : monomial S x x (Pi.single i 2) = 0 := congrArg ofOption ho
      rw [hm, zero_mul, smul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with h1
      · refine letter_term_eq_zero h (fun hpr => ?_) ξ
        obtain ⟨hpw, hpg, hlr⟩ := hfull p hp h1
        exact absurd (ho.symm.trans (ofData_eq (hlr.trans hpr) hpr hpw hpg)) (by simp)
      · rfl
    | some q =>
      have hm : monomial S x x (Pi.single i 2) = basisElem q := congrArg ofOption ho
      obtain ⟨hl, hr, hw, hg⟩ := data_of_ofData ho
      have hq1 : q.totalWeight = Pi.single i 2 := by
        funext t
        simp [totalWeight, hw, hg]
      have hq : q.IsLetter := ⟨i, .inr (by rw [hq1, Pi.single_eq_same]), fun t ht => by
        rw [hq1, Pi.single_eq_of_ne ht]⟩
      have hpar : letterMap q = genC i * idempotent (complement x) := by
        rw [genC_mul_idempotent
          (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hi, hS⟩, hi⟩)]
        refine congrArg ofOption ?_
        rw [partner, if_pos hq, hl, hr, hq1]
        congr 1
        · funext t
          rw [hw, Pi.single_apply]
          split_ifs <;> simp_all
        · ext t
          rw [hw, Finset.mem_filter, Finset.mem_singleton, Pi.single_apply]
          constructor
          · rintro ⟨-, h2⟩
            by_contra hne
            simp [hne] at h2
          · rintro rfl
            exact ⟨hi, if_pos rfl⟩
      rw [Finset.sum_eq_single q]
      · rw [if_pos (by rw [hq1, Pi.single_eq_same]), LinearMap.smulRight_apply, mul_smul_slice,
          hpar, hm]
      · intro p hp hpq
        split_ifs with h1
        · refine letter_term_eq_zero h (fun hpr => hpq ?_) ξ
          obtain ⟨hpw, hpg, hlr⟩ := hfull p hp h1
          exact PureElement.ext (hlr.trans (hpr.trans hl.symm)) (hpr.trans hr.symm)
            (hpw.trans hw.symm) (hpg.trans hg.symm)
        · rfl
      · exact fun h' => absurd (mem_letters.2 hq) h'

/-- The sum over the letters is the sum of the terms at all points. -/
theorem sum_letters (h : IsPair x a b) (ξ) :
    ∑ p ∈ letters, basisElem p * a.smulRight b (ξ * letterMap p) =
      ∑ i ∈ Finset.Icc 1 m, (shiftTwist m k S i (a.smulRight b) ξ +
        pointTwist m k S i (a.smulRight b) ξ) := by
  classical
  have e : ∀ i ∈ Finset.Icc 1 m, shiftTwist m k S i (a.smulRight b) ξ +
      pointTwist m k S i (a.smulRight b) ξ = ∑ p ∈ letters, (if p.totalWeight i ≠ 0 then
        basisElem p * a.smulRight b (ξ * letterMap p) else 0) := fun i hi => by
    rw [← sum_half_letters h hi, ← sum_full_letters h hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h0 : p.totalWeight i = 0
    · simp [h0]
    · rcases totalWeight_eq_one_or_two (mem_letters.1 hp) h0 with h1 | h1 <;> simp [h1]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, hi, h0⟩ := mem_letters.1 hp
  have him : i ∈ Finset.Icc 1 m := by
    by_contra hn
    have hw := p.support i (by simp only [Finset.mem_Icc] at hn; omega)
    have hg : i ∉ p.gens := fun hg => hn (Finset.mem_inter.1 (p.gens_subset hg)).2
    simp [totalWeight, hw, hg] at hi
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg (not_not.2 (h0 j hj)))
    fun h' => absurd him h', if_pos (by omega)]

end Pair

/-- **The differentials agree**: on the inverse module of the canonical type `DD` bimodule the
differential of the Koszul complex of the proofs is the official differential. -/
theorem dKoszul_eq_inverseDifferential {φ : Duality.Koszul m k S} (hφ : φ ∈ inverseModule m k S) :
    Duality.dKoszul φ = inverseDifferential φ := by
  refine inverseModule_induction (p := fun φ => Duality.dKoszul φ = inverseDifferential φ)
    ?_ (fun φ ψ h1 h2 => ?_) (fun x a b h => LinearMap.ext fun ξ => ?_) hφ
  · rw [map_zero, inverseDifferential_zero]
  · rw [map_add, inverseDifferential_add, h1, h2]
  · rw [Duality.dKoszul_apply, sum_letters h, inverseDifferential_eq, Finset.sum_add_distrib]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, bothDifferentials_apply, add_assoc]

/-! ### The spaces -/

/-- The elements of the Koszul complex of the proofs are all linear maps from the algebra of the
complementary states to the algebra. -/
theorem koszul_eq (m k : ℕ) (S : Finset ℕ) : Duality.Koszul m k S =
    (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S) :=
  rfl

/-- **The blocks of the proofs lie in the official module**: a map with entries in one block is an
element of the inverse module of the canonical type `DD` bimodule. -/
theorem mem_inverseModule_of_inBlock {x y : IdemState m k} {Z : ℕ → ℕ} {φ : Duality.Koszul m k S}
    (hφ : Duality.InBlock x y Z φ) : φ ∈ inverseModule m k S := by
  classical
  rw [hφ.eq_sum_unit]
  refine sum_mem fun q hq => Submodule.smul_mem _ _ ?_
  have hmid := (Duality.mem_block.1 hq).middle
  let c : Module.Dual SliceField (Duality.DualAlgebra m k S) :=
    extend fun p => if p = q.1 then 1 else 0
  have hc : ∀ p, c (basisElem p) = if p = q.1 then 1 else 0 := fun p => extend_basisElem _ _
  have e : Duality.unit q = c.smulRight (basisElem q.2) := ext_basisElem fun p => by
    rw [Duality.unit, extend_basisElem, LinearMap.smulRight_apply, hc]
    split_ifs <;> simp
  rw [e]
  refine mem_inverseModule (x := q.2.left) ⟨fun ξ => ?_, ?_⟩
  · suffices h : c ∘ₗ mulHom.flip (idempotent (complement q.2.left)) = c from
      LinearMap.congr_fun h ξ
    refine ext_basisElem fun p => ?_
    show c (mulHom (basisElem p) (basisElem (PureElement.idem (complement q.2.left)))) = _
    rw [mulHom_basisElem, mul_idem]
    split_ifs with h
    · rfl
    · rw [hc, if_neg]
      · exact map_zero _
      · rintro rfl
        exact h hmid
  · show mulHom (basisElem (PureElement.idem q.2.left)) (basisElem q.2) = _
    rw [mulHom_basisElem, idem_mul, if_pos rfl]
    rfl

/-! ### All linear maps -/

/-- The part of a linear map that exchanges complementary idempotents. -/
noncomputable def exchangePart (m k : ℕ) (S : Finset ℕ) : Module.End SliceField (DualMaps m k S) :=
  ∑ x : IdemState m k, twist (idempotent x) (idempotent (complement x))

/-- A letter and its partner end at complementary idempotents. -/
theorem twist_letter_mul_exchangePart (p : PureElement m k S) :
    twist (basisElem p) (letterMap p) * exchangePart m k S = twist (basisElem p) (letterMap p) := by
  classical
  have h1 : ∀ x, (basisElem p * idempotent x : SliceAlgebra m k S) =
      if p.right = x then basisElem p else 0 := fun x => by
    rw [idempotent, mul_def, mulHom_basisElem, mul_idem]
    split_ifs <;> rfl
  have h2 : letterMap p * idempotent (complement p.right) = letterMap p := by
    unfold letterMap
    cases hu : p.partner with
    | none => exact zero_mul _
    | some u =>
      rw [idempotent, ofOption, mul_def, mulHom_basisElem, mul_idem]
      exact congrArg ofOption (if_pos (data_of_partner hu).2.2.1)
  rw [exchangePart, Finset.mul_sum, Finset.sum_eq_single p.right]
  · rw [twist_mul_twist, h1, if_pos rfl, h2]
  · intro x _ hx
    rw [twist_mul_twist, h1, if_neg hx.symm, twist_zero_left]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An operation on linear maps whose value at an argument depends on finitely many values of the
map only. -/
def IsFinitary (A : Module.End SliceField (DualMaps m k S)) : Prop :=
  ∀ ξ, ∃ s : Finset (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)),
    ∀ φ : DualMaps m k S, (∀ η ∈ s, φ η = 0) → A φ ξ = 0

theorem isFinitary_twist (u : SliceAlgebra m k S) (v) : IsFinitary (twist u v) := fun ξ =>
  ⟨{ξ * v}, fun φ h => by rw [twist_apply, h _ (Finset.mem_singleton_self _), mul_zero]⟩

theorem isFinitary_bothDifferentials :
    IsFinitary (bothDifferentials : Module.End SliceField (DualMaps m k S)) := fun ξ => by
  classical
  exact ⟨{ξ, differential ξ}, fun φ h => by
    rw [bothDifferentials_apply, h ξ (by simp), h (differential ξ) (by simp), map_zero, add_zero]⟩

theorem IsFinitary.add {A B : Module.End SliceField (DualMaps m k S)} (hA : IsFinitary A)
    (hB : IsFinitary B) : IsFinitary (A + B) := fun ξ => by
  classical
  obtain ⟨s, hs⟩ := hA ξ
  obtain ⟨t, ht⟩ := hB ξ
  exact ⟨s ∪ t, fun φ h => by
    rw [LinearMap.add_apply, LinearMap.add_apply, hs φ fun η hη => h η (Finset.mem_union_left _ hη),
      ht φ fun η hη => h η (Finset.mem_union_right _ hη), add_zero]⟩

theorem isFinitary_sum {ι : Type*} (s : Finset ι) {A : ι → Module.End SliceField (DualMaps m k S)}
    (hA : ∀ i ∈ s, IsFinitary (A i)) : IsFinitary (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ => IsFinitary.add) (fun _ => ⟨∅, fun _ _ => rfl⟩) hA

theorem IsFinitary.mul {A B : Module.End SliceField (DualMaps m k S)} (hA : IsFinitary A)
    (hB : IsFinitary B) : IsFinitary (A * B) := fun ξ => by
  classical
  obtain ⟨s, hs⟩ := hA ξ
  choose t ht using hB
  exact ⟨s.biUnion t, fun φ h => hs _ fun η hη =>
    ht η φ fun ζ hζ => h ζ (Finset.mem_biUnion.2 ⟨η, hη, hζ⟩)⟩

/-- The part of a map of rank one that exchanges complementary idempotents is in the inverse
module. -/
theorem exchangePart_smulRight_mem
    (a : Module.Dual SliceField (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)))
    (b : SliceAlgebra m k S) : exchangePart m k S (a.smulRight b) ∈ inverseModule m k S := by
  rw [exchangePart, LinearMap.sum_apply]
  refine sum_mem fun x _ => ?_
  have e : twist (idempotent x) (idempotent (complement x)) (a.smulRight b) =
      (a ∘ₗ mulHom.flip (idempotent (complement x))).smulRight (idempotent x * b) :=
    LinearMap.ext fun ξ => mul_smul_slice _ _ _
  have hi : ∀ {l : ℕ} {T : Finset ℕ} (y : IdemState m l),
      (idempotent y * idempotent y : SliceAlgebra m l T) = idempotent y := fun y => by
    rw [idempotent_eq, monomial_mul (isWeight_zero y) (isWeight_zero y)]
  rw [e]
  refine mem_inverseModule (x := x) ⟨fun ξ => ?_, by rw [← mul_assoc, hi]⟩
  show a (ξ * idempotent (complement x) * idempotent (complement x)) = a (ξ * idempotent _)
  rw [mul_assoc, hi]

/-- Operations that depend on finitely many values agree on all maps that exchange complementary
idempotents if they agree on the inverse module. -/
theorem IsFinitary.exchangePart_eq_zero {A : Module.End SliceField (DualMaps m k S)}
    (hA : IsFinitary A) (h : ∀ φ ∈ inverseModule m k S, A φ = 0) (φ : DualMaps m k S) :
    A (exchangePart m k S φ) = 0 := by
  classical
  refine LinearMap.ext fun ξ => ?_
  have hP : IsFinitary (exchangePart m k S) :=
    isFinitary_sum _ fun x _ => isFinitary_twist _ _
  obtain ⟨s, hs⟩ := hA.mul hP ξ
  set T := s.biUnion fun η => (toFinsupp η).support with hT
  let ψ : DualMaps m k S := ∑ p ∈ T,
    (extend fun q => if q = p then (1 : SliceField) else 0).smulRight (φ (basisElem p))
  have hψ : ∀ p ∈ T, ψ (basisElem p) = φ (basisElem p) := fun p hp => by
    simp only [ψ, LinearMap.sum_apply, LinearMap.smulRight_apply, extend_basisElem]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [if_neg hq.symm, zero_smul])
      fun h' => absurd hp h', if_pos rfl, one_smul]
  have h1 : (A * exchangePart m k S) (φ - ψ) ξ = 0 := by
    refine hs _ fun η hη => ?_
    have hη' := Duality.eq_sum_coeff η (T := T) fun p hp => Finset.mem_biUnion.2
      ⟨η, hη, Finsupp.mem_support_iff.2 hp⟩
    rw [hη', map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [map_smul, LinearMap.sub_apply, hψ p hp, sub_self, smul_zero]
  have h2 : (A * exchangePart m k S) ψ = 0 := by
    simp only [ψ, map_sum, Module.End.mul_apply]
    exact Finset.sum_eq_zero fun p _ => h _ (exchangePart_smulRight_mem _ _)
  rw [map_sub, h2, sub_zero] at h1
  exact h1

/-- A map of the inverse module exchanges complementary idempotents. -/
theorem exchangePart_eq_self {φ : DualMaps m k S} (hφ : φ ∈ inverseModule m k S) :
    exchangePart m k S φ = φ := by
  refine inverseModule_induction (p := fun φ => exchangePart m k S φ = φ) (map_zero _)
    (fun φ ψ h1 h2 => by rw [map_add, h1, h2]) (fun x a b h => LinearMap.ext fun ξ => ?_) hφ
  rw [exchangePart, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single x]
  · rw [twist_apply, LinearMap.smulRight_apply, mul_smul_slice, h.right, h.left,
      LinearMap.smulRight_apply]
  · intro y _ hy
    have h0 : idempotent y * b = 0 := by
      rw [← h.right, ← mul_assoc, idempotent_eq, idempotent_eq, monomial_mul_of_ne hy, zero_mul]
    rw [twist_apply, LinearMap.smulRight_apply, mul_smul_slice, h0, smul_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- **The differential of the Koszul complex of the proofs on every linear map**: it is the official
differential on the part that exchanges complementary idempotents, and the sum of the differentials
of the two algebras on the rest. -/
theorem dKoszul_eq (φ : Duality.Koszul m k S) :
    Duality.dKoszul φ = inverseDifferential (exchangePart m k S φ) +
      bothDifferentials (φ - exchangePart m k S φ) := by
  have hd : ∀ ψ : DualMaps m k S, Duality.dKoszul ψ = (bothDifferentials +
      ∑ p ∈ letters, twist (basisElem p) (letterMap p) : Module.End SliceField _) ψ := fun ψ => by
    refine LinearMap.ext fun ξ => ?_
    simp only [Duality.dKoszul_apply, LinearMap.add_apply, LinearMap.sum_apply,
      bothDifferentials_apply, twist_apply]
  have key := IsFinitary.exchangePart_eq_zero (A := (bothDifferentials +
      ∑ p ∈ letters, twist (basisElem p) (letterMap p)) +
      (bothDifferentials + ∑ i ∈ Finset.Icc 1 m, shiftTwist m k S i +
      ∑ i ∈ Finset.Icc 1 m, pointTwist m k S i)) ?_ (fun ψ hψ => ?_) φ
  · rw [LinearMap.add_apply, ← hd, ← inverseDifferential_eq] at key
    have h1 : Duality.dKoszul φ = Duality.dKoszul (exchangePart m k S φ) +
        bothDifferentials (φ - exchangePart m k S φ) := by
      have h2 : (∑ p ∈ letters, twist (basisElem p) (letterMap p) : Module.End SliceField _) *
          exchangePart m k S = ∑ p ∈ letters, twist (basisElem p) (letterMap p) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => twist_letter_mul_exchangePart p
      have h3 := LinearMap.congr_fun h2 φ
      rw [Module.End.mul_apply] at h3
      rw [hd, hd, LinearMap.add_apply, LinearMap.add_apply, h3, map_sub]
      abel
    rw [h1, eq_of_sub_eq_zero ((ZModModule.sub_eq_add _ _).trans key)]
  · refine (isFinitary_bothDifferentials.add (isFinitary_sum _ fun p _ => isFinitary_twist _ _)).add
      ((isFinitary_bothDifferentials.add (isFinitary_sum _ fun i _ => ?_)).add
        (isFinitary_sum _ fun i _ => ?_))
    · exact (isFinitary_twist _ _).add (isFinitary_twist _ _)
    · unfold pointTwist
      split_ifs <;> exact isFinitary_twist _ _
  · rw [LinearMap.add_apply, ← hd, ← inverseDifferential_eq, dKoszul_eq_inverseDifferential hψ]
    exact ZModModule.add_self _

end Published2.Links.BorderedKnot
