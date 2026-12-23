/-
Relators of the free group on two letters with cyclic quotient.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CyclicLength
import Canon.Lemmas.GroupTheory.TreeSpelling.CoprodTree
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A relator with commutative quotient spells coherently

If the free group on two letters modulo one relator is commutative and the exponent sums of the
relator are not both zero, then they are coprime, and the relator is the image of a letter under an
automorphism, by the Freiheitssatz for a free product of two infinite cyclic groups.  So in a
cyclically reduced spelling of it each letter occurs with one sign only.

## Main results

* `FreeGroup.isConj_zpow_of_commutator_mem_normalClosure`: exponent sums `(0, d)` make a power of a
  letter.
* `FreeGroup.exists_isConj_apply_zpow_of_commutator_mem_normalClosure`: the relator is a power of a
  primitive word.
* `FreeGroup.gcd_eq_one_of_commutator_mem_normalClosure`: the exponent sums are coprime.
* `FreeGroup.sign_eq_of_commutator_mem_normalClosure`: a cyclically reduced spelling has one sign
  a letter.
-/

open scoped commutatorElement

namespace FreeGroup

/-- The exponent sum of the second letter. -/
abbrev trueSum : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun i : Bool => Multiplicative.ofAdd (if i then (1 : ℤ) else 0)

/-- The exponent sum of the first letter. -/
abbrev falseSum : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun i : Bool => Multiplicative.ofAdd (if i then (0 : ℤ) else 1)

variable {r : FreeGroup Bool}

/-- Modulo a normal subgroup with the commutator of the letters a word is the product of its
exponent sums. -/
theorem mk'_eq_zpow_mul_zpow {N : Subgroup (FreeGroup Bool)} [N.Normal]
    (hN : ⁅of false, of true⁆ ∈ N) (g : FreeGroup Bool) :
    QuotientGroup.mk' N g = QuotientGroup.mk' N (of false) ^ (falseSum g).toAdd *
      QuotientGroup.mk' N (of true) ^ (trueSum g).toAdd := by
  set x := QuotientGroup.mk' N (of false)
  set y := QuotientGroup.mk' N (of true)
  have hxy : Commute x y := by
    have h : QuotientGroup.mk' N ⁅of false, of true⁆ = 1 := (QuotientGroup.eq_one_iff _).2 hN
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => cases i <;> simp [x, y]
  | inv_of i _ => cases i <;> simp [x, y]
  | mul a b ha hb =>
    simp only [_root_.map_mul, toAdd_mul, zpow_add, ha, hb, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, (hxy.zpow_zpow _ _).eq]

/-- Modulo a normal subgroup with the commutator of the letters all commutators vanish. -/
theorem commutatorElement_mem_of_commutator_mem {N : Subgroup (FreeGroup Bool)} [N.Normal]
    (hN : ⁅of false, of true⁆ ∈ N) (g h : FreeGroup Bool) : ⁅g, h⁆ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, mk'_eq_zpow_mul_zpow hN g, mk'_eq_zpow_mul_zpow hN h]
  have hxy : Commute (QuotientGroup.mk' N (of false)) (QuotientGroup.mk' N (of true)) := by
    have h : QuotientGroup.mk' N ⁅of false, of true⁆ = 1 := (QuotientGroup.eq_one_iff _).2 hN
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  exact (((Commute.refl _).zpow_zpow _ _).mul_right (hxy.zpow_zpow _ _)).mul_left
    ((hxy.symm.zpow_zpow _ _).mul_right ((Commute.refl _).zpow_zpow _ _))

/-- **A relator with exponent sums `(0, d)` and commutative quotient is conjugate to the power of
the letter.** -/
theorem isConj_zpow_of_commutator_mem_normalClosure {d : ℤ} (hd : d ≠ 0)
    (hb : (falseSum r).toAdd = 0) (hc : (trueSum r).toAdd = d)
    (hcomm : ⁅of false, of true⁆ ∈ Subgroup.normalClosure ({r} : Set (FreeGroup Bool))) :
    IsConj (of true ^ d) r := by
  set N := Subgroup.normalClosure ({r} : Set (FreeGroup Bool))
  have htrue : of true ^ d ∈ N := by
    have h : QuotientGroup.mk' N r = 1 :=
      (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure rfl)
    rw [mk'_eq_zpow_mul_zpow hcomm, hb, hc, zpow_zero, one_mul, ← map_zpow] at h
    exact (QuotientGroup.eq_one_iff _).1 h
  let e : FreeGroup Bool →* Monoid.Coprod (FreeGroup Unit) (FreeGroup Unit) :=
    lift fun i => if i then Monoid.Coprod.inr (of ()) else Monoid.Coprod.inl (of ())
  let π : Monoid.Coprod (FreeGroup Unit) (FreeGroup Unit) →* FreeGroup Bool :=
    Monoid.Coprod.lift (lift fun _ => of false) (lift fun _ => of true)
  have hde : ∀ g, π (e g) = g := fun g =>
    DFunLike.congr_fun (FreeGroup.ext_hom (π.comp e) (MonoidHom.id _) fun i => by
      cases i <;> simp [π, e]) g
  have hpow : ∀ u : FreeGroup Unit, ∃ k : ℤ, u = of () ^ k := fun u =>
    ⟨freeGroupUnitEquivInt u, (freeGroupUnitEquivInt.left_inv u).symm⟩
  by_cases hA : ∃ g, g⁻¹ * e r * g ∈
      (Monoid.Coprod.inl : FreeGroup Unit →* Monoid.Coprod (FreeGroup Unit) (FreeGroup Unit)).range
  · obtain ⟨g, u, hu⟩ := hA
    obtain ⟨k, rfl⟩ := hpow u
    have := congrArg (fun z => (trueSum (π z)).toAdd) hu
    simp [π, hde, hc] at this
    exact absurd this.symm (by simpa using hd)
  by_cases hB : ∃ g, g⁻¹ * e r * g ∈
      (Monoid.Coprod.inr : FreeGroup Unit →* Monoid.Coprod (FreeGroup Unit) (FreeGroup Unit)).range
  · obtain ⟨g, u, hu⟩ := hB
    obtain ⟨k, rfl⟩ := hpow u
    have hk := congrArg (fun z => (trueSum (π z)).toAdd) hu
    simp [π, hde, hc] at hk
    subst hk
    refine isConj_iff.2 ⟨π g, ?_⟩
    have := congrArg π hu
    have hk : π (Monoid.Coprod.inr (of () ^ k)) = of true ^ k := by simp [π]
    simp only [_root_.map_mul, _root_.map_inv, hde, hk] at this
    rw [this]
    group
  push Not at hA hB
  have hmem : Monoid.Coprod.inr (of () ^ d) ∈ Subgroup.normalClosure
      ({e r} : Set (Monoid.Coprod (FreeGroup Unit) (FreeGroup Unit))) := by
    have hle : N ≤ (Subgroup.normalClosure ({e r} : Set _)).comap e :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
        (Subgroup.subset_normalClosure rfl))
    simpa [e] using hle htrue
  have h1 := TreeSpelling.CoprodTree.eq_one_of_inr_mem_normalClosure
    (TreeSpelling.isLocallyIndicable_freeGroup Unit)
    (TreeSpelling.isLocallyIndicable_freeGroup Unit) hA hB hmem
  refine absurd ?_ hd
  simpa using congrArg (fun u => (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) u).toAdd) h1

/-- Images of a letter with all coprime pairs of exponent sums, spelt positively. -/
theorem exists_mulAut_positive : ∀ (n p q : ℕ), p + q = n → Nat.Coprime p q →
    ∃ φ : MulAut (FreeGroup Bool), ∃ L : List Bool,
      φ (of true) = (L.map of).prod ∧ (falseSum (φ (of true))).toAdd = p ∧
        (trueSum (φ (of true))).toAdd = q ∧ L.length = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p q hn hpq
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain rfl : q = 1 := by simpa using hpq
      exact ⟨1, [true], by simp, by simp, by simp, by simpa using hn⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · obtain rfl : p = 1 := by simpa using hpq
      refine ⟨freeGroupCongr (Equiv.swap false true), [false], ?_, ?_, ?_, by simpa using hn⟩ <;>
        simp [freeGroupCongr]
    -- the images of the letters of the substitution
    have step : ∀ (σ : MulAut (FreeGroup Bool)) (s : Bool → List Bool),
        (∀ i, σ (of i) = ((s i).map of).prod) → ∀ L : List Bool,
          σ ((L.map of).prod) = ((L.flatMap s).map of).prod := fun σ s hs L => by
      rw [map_list_prod, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
        List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => hs i)
    have hlen : ∀ L : List Bool,
        (falseSum ((L.map of).prod)).toAdd + (trueSum ((L.map of).prod)).toAdd = L.length := fun L => by
      induction L with
      | nil => simp
      | cons i L hL => cases i <;> simp [← hL] <;> ring
    rcases le_total q p with hle | hle
    · obtain ⟨φ, L, hL, hB, hC, -⟩ := ih (p - q + q) (by omega) (p - q) q rfl
        ((Nat.coprime_sub_self_left hle).2 hpq)
      let σ : MulAut (FreeGroup Bool) := MonoidHom.toMulEquiv
        (lift fun i => if i then of true * of false else of false)
        (lift fun i => if i then of true * (of false)⁻¹ else of false)
        (FreeGroup.ext_hom _ _ fun i => by cases i <;> simp)
        (FreeGroup.ext_hom _ _ fun i => by cases i <;> simp)
      have hσ : ∀ i, σ (of i) = (((fun i : Bool => if i then [true, false] else [false]) i).map of).prod :=
        fun i => by cases i <;> simp [σ, MonoidHom.toMulEquiv]
      have hsum : ∀ g, (falseSum (σ g)).toAdd = (falseSum g).toAdd + (trueSum g).toAdd ∧
          (trueSum (σ g)).toAdd = (trueSum g).toAdd := fun g => by
        induction g using FreeGroup.induction_on with
        | C1 => simp
        | of i => cases i <;> simp [hσ]
        | inv_of i _ => cases i <;> simp [hσ]
        | mul a b ha hb => simp [ha, hb]; ring
      have e1 : (σ * φ) (of true) = σ (φ (of true)) := rfl
      refine ⟨σ * φ, _, e1.trans ((congrArg σ hL).trans (step σ _ hσ L)), ?_, ?_, ?_⟩
      · rw [e1, (hsum _).1, hB, hC]; omega
      · rw [e1, (hsum _).2, hC]
      · have := hlen (L.flatMap fun i : Bool => if i then [true, false] else [false])
        rw [← step σ _ hσ L, ← hL, (hsum _).1, (hsum _).2, hB, hC] at this
        omega
    · obtain ⟨φ, L, hL, hB, hC, -⟩ := ih (p + (q - p)) (by omega) p (q - p) rfl
        ((Nat.coprime_sub_self_right hle).2 hpq)
      let σ : MulAut (FreeGroup Bool) := MonoidHom.toMulEquiv
        (lift fun i => if i then of true else of false * of true)
        (lift fun i => if i then of true else of false * (of true)⁻¹)
        (FreeGroup.ext_hom _ _ fun i => by cases i <;> simp)
        (FreeGroup.ext_hom _ _ fun i => by cases i <;> simp)
      have hσ : ∀ i, σ (of i) = (((fun i : Bool => if i then [true] else [false, true]) i).map of).prod :=
        fun i => by cases i <;> simp [σ, MonoidHom.toMulEquiv]
      have hsum : ∀ g, (falseSum (σ g)).toAdd = (falseSum g).toAdd ∧
          (trueSum (σ g)).toAdd = (falseSum g).toAdd + (trueSum g).toAdd := fun g => by
        induction g using FreeGroup.induction_on with
        | C1 => simp
        | of i => cases i <;> simp [hσ]
        | inv_of i _ => cases i <;> simp [hσ]
        | mul a b ha hb => simp [ha, hb]; ring
      have e1 : (σ * φ) (of true) = σ (φ (of true)) := rfl
      refine ⟨σ * φ, _, e1.trans ((congrArg σ hL).trans (step σ _ hσ L)), ?_, ?_, ?_⟩
      · rw [e1, (hsum _).1, hB]
      · rw [e1, (hsum _).2, hB, hC]; omega
      · have := hlen (L.flatMap fun i : Bool => if i then [true] else [false, true])
        rw [← step σ _ hσ L, ← hL, (hsum _).1, (hsum _).2, hB, hC] at this
        omega

/-- **The relator is a power of a primitive word**, and the word can be taken positive up to the
signs of the letters. -/
theorem exists_isConj_apply_zpow_of_commutator_mem_normalClosure {p q d : ℤ} (hd : d ≠ 0)
    (hcop : Int.gcd p q = 1) (hrp : (falseSum r).toAdd = d * p) (hrq : (trueSum r).toAdd = d * q)
    (hcomm : ⁅of false, of true⁆ ∈ Subgroup.normalClosure ({r} : Set (FreeGroup Bool))) :
    ∃ (φ : MulAut (FreeGroup Bool)) (L : List (Bool × Bool)), φ (of true) = mk L ∧
      IsConj (φ (of true) ^ d) r ∧ L.length = p.natAbs + q.natAbs := by
  obtain ⟨ψ, L, hL, hB, hC, hlen⟩ := exists_mulAut_positive _ p.natAbs q.natAbs rfl
    (show Nat.Coprime p.natAbs q.natAbs from hcop)
  -- the signs of the exponent sums
  let ε : Bool → Bool := fun i => if i then decide (0 ≤ q) else decide (0 ≤ p)
  let f : FreeGroup Bool →* FreeGroup Bool := lift fun i => mk [(i, ε i)]
  have hmk : ∀ (i b : Bool), mk [(i, b)] = cond b (of i) (of i)⁻¹ := fun i b => by
    cases b <;> rfl
  have hff : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    cases h : ε i <;> simp [f, hmk, h]
  let S : MulAut (FreeGroup Bool) := MonoidHom.toMulEquiv f f hff hff
  set φ : MulAut (FreeGroup Bool) := S * ψ
  have hφL : φ (of true) = mk (L.map fun i => (i, ε i)) := by
    show f (ψ (of true)) = _
    rw [hL, map_list_prod, List.map_map]
    clear hL hlen
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, ← List.singleton_append, ← mul_mk]
      simp [f]
  have hS : ∀ g, (falseSum (S g)).toAdd = (if 0 ≤ p then 1 else -1) * (falseSum g).toAdd ∧
      (trueSum (S g)).toAdd = (if 0 ≤ q then 1 else -1) * (trueSum g).toAdd := fun g => by
    show (falseSum (f g)).toAdd = _ ∧ (trueSum (f g)).toAdd = _
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      cases i <;> simp only [f, lift_apply_of, ε] <;> by_cases hp' : 0 ≤ p <;>
        by_cases hq' : 0 ≤ q <;> simp [hp', hq', lift_mk]
    | inv_of i ih =>
      simp only [_root_.map_inv, toAdd_inv, ih.1, ih.2, mul_neg, and_self]
    | mul a b ha hb =>
      simp only [_root_.map_mul, toAdd_mul, ha.1, ha.2, hb.1, hb.2, mul_add, and_self]
  have hexp : (falseSum (φ (of true))).toAdd = p ∧ (trueSum (φ (of true))).toAdd = q := by
    obtain ⟨h1, h2⟩ := hS (ψ (of true))
    rw [hB] at h1
    rw [hC] at h2
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> split_ifs <;> omega
  refine ⟨φ, _, hφL, ?_, by rw [List.length_map, hlen]⟩
  -- pulled back, the relator is a letter
  set N := Subgroup.normalClosure ({r} : Set (FreeGroup Bool))
  set N' := Subgroup.normalClosure ({φ.symm r} : Set (FreeGroup Bool))
  have hNN' : N ≤ N'.comap (φ.symm : FreeGroup Bool →* FreeGroup Bool) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
      (Subgroup.subset_normalClosure rfl))
  have hcomm' : ⁅of false, of true⁆ ∈ N' := by
    simpa [map_commutatorElement] using
      hNN' (commutatorElement_mem_of_commutator_mem hcomm (φ (of false)) (φ (of true)))
  -- exponent sums of `φ` on any word
  have hlin : ∀ g, (falseSum (φ g)).toAdd =
      (falseSum g).toAdd * (falseSum (φ (of false))).toAdd + (trueSum g).toAdd * p ∧
      (trueSum (φ g)).toAdd =
      (falseSum g).toAdd * (trueSum (φ (of false))).toAdd + (trueSum g).toAdd * q := fun g => by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i => cases i <;> simp [hexp]
    | inv_of i ih =>
      simp only [_root_.map_inv, toAdd_inv, ih.1, ih.2]
      constructor <;> ring
    | mul a b ha hb =>
      simp only [_root_.map_mul, toAdd_mul, ha.1, ha.2, hb.1, hb.2]
      constructor <;> ring
  have hdet : (falseSum (φ (of false))).toAdd * q - (trueSum (φ (of false))).toAdd * p ≠ 0 := by
    intro h0
    have h1 := hlin (φ.symm (of false))
    have h2 := hlin (φ.symm (of true))
    simp only [MulEquiv.apply_symm_apply, lift_apply_of, toAdd_ofAdd, Bool.false_eq_true,
      if_false, if_true] at h1 h2
    set a := (falseSum (φ (of false))).toAdd
    set c := (trueSum (φ (of false))).toAdd
    have e1 : (0 : ℤ) = q := by linear_combination p * h1.2 - q * h1.1
      - (falseSum (φ.symm (of false))).toAdd * h0
    have e2 : (0 : ℤ) = p := by linear_combination q * h2.1 - p * h2.2
      + (falseSum (φ.symm (of true))).toAdd * h0
    rw [← e1, ← e2] at hcop
    simp at hcop
  obtain ⟨h1, h2⟩ := hlin (φ.symm r)
  rw [MulEquiv.apply_symm_apply, hrp] at h1
  rw [MulEquiv.apply_symm_apply, hrq] at h2
  have hB0 : (falseSum (φ.symm r)).toAdd = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hdet
    linear_combination q * h1.symm - p * h2.symm
  rw [hB0, zero_mul, zero_add] at h1 h2
  have hCd : (trueSum (φ.symm r)).toAdd = d := by
    rcases eq_or_ne p 0 with h0 | h0
    · refine (mul_right_cancel₀ (b := q) ?_ h2).symm
      intro hq0
      rw [h0, hq0] at hcop
      simp at hcop
    · exact (mul_right_cancel₀ h0 h1).symm
  obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_zpow_of_commutator_mem_normalClosure hd hB0 hCd hcomm')
  refine isConj_iff.2 ⟨φ g, ?_⟩
  have := congrArg φ hg
  simpa using this

/-- **Exponent sums that are not both zero are coprime.** -/
theorem gcd_eq_one_of_commutator_mem_normalClosure
    (hne : (falseSum r).toAdd ≠ 0 ∨ (trueSum r).toAdd ≠ 0)
    (hcomm : ⁅of false, of true⁆ ∈ Subgroup.normalClosure ({r} : Set (FreeGroup Bool))) :
    Int.gcd (falseSum r).toAdd (trueSum r).toAdd = 1 := by
  set d : ℕ := Int.gcd (falseSum r).toAdd (trueSum r).toAdd
  have hd : 0 < d := Int.gcd_pos_iff.2 hne
  obtain ⟨p, q, hcop, hp, hq⟩ := Int.exists_gcd_one hd
  obtain ⟨φ, -, -, hconj, -⟩ := exists_isConj_apply_zpow_of_commutator_mem_normalClosure
    (d := (d : ℤ)) (by omega) hcop (hp.trans (mul_comm _ _)) (hq.trans (mul_comm _ _)) hcomm
  by_contra hne1
  have : Fact (1 < d) := ⟨by omega⟩
  -- a permutation of order `d` and a transposition that moves one of its fixed points
  let τ : Equiv.Perm (Option (ZMod d)) := (Equiv.addRight (1 : ZMod d)).optionCongr
  let σ : Equiv.Perm (Option (ZMod d)) := Equiv.swap none (some 0)
  have hτk : ∀ (k : ℕ) (o : Option (ZMod d)), (τ ^ k) o = o.map (· + (k : ZMod d)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro o; cases o <;> simp [pow_succ', ih, τ, add_assoc]
  have hτ : τ ^ d = 1 := Equiv.ext fun o => by cases o <;> simp [hτk]
  let χ : FreeGroup Bool →* Equiv.Perm (Option (ZMod d)) :=
    (lift fun i => if i then τ else σ).comp φ.symm.toMonoidHom
  have hr : χ r = 1 := by
    obtain ⟨g, hg⟩ := isConj_iff.1 hconj
    rw [← hg]
    simp [χ, hτ]
  have hle : Subgroup.normalClosure ({r} : Set (FreeGroup Bool)) ≤ χ.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hr)
  have h := hle (commutatorElement_mem_of_commutator_mem hcomm (φ (of false)) (φ (of true)))
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  have := DFunLike.congr_fun h none
  simp [χ, σ, τ] at this

/-- **One sign a letter.** A cyclically reduced spelling of a relator with commutative quotient and
coprime exponent sums uses each letter with one sign only. -/
theorem sign_eq_of_commutator_mem_normalClosure {xs : List (Bool × Bool)}
    (hred : IsCyclicallyReduced xs)
    (hcop : Int.gcd (falseSum (mk xs)).toAdd (trueSum (mk xs)).toAdd = 1)
    (hcomm : ⁅of false, of true⁆ ∈ Subgroup.normalClosure ({mk xs} : Set (FreeGroup Bool)))
    {x y : Bool × Bool} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨φ, L, hL, hconj, hlen⟩ := exists_isConj_apply_zpow_of_commutator_mem_normalClosure
    one_ne_zero hcop (one_mul _).symm (one_mul _).symm hcomm
  rw [zpow_one] at hconj
  have hle : xs.length ≤ (falseSum (mk xs)).toAdd.natAbs + (trueSum (mk xs)).toAdd.natAbs := by
    rw [← hlen, ← cyclicLength_eq_length hred (IsConj.refl _)]
    exact cyclicLength_le (hL ▸ hconj)
  -- a pair of opposite signs shortens one of the sums
  have key : ∀ zs : List (Bool × Bool),
      (falseSum (mk zs)).toAdd.natAbs + (trueSum (mk zs)).toAdd.natAbs ≤ zs.length ∧
      ((falseSum (mk zs)).toAdd.natAbs + (trueSum (mk zs)).toAdd.natAbs = zs.length →
        ∀ z ∈ zs, (z.2 = true → 0 < (if z.1 then (trueSum (mk zs)).toAdd else (falseSum (mk zs)).toAdd)) ∧
          (z.2 = false → (if z.1 then (trueSum (mk zs)).toAdd else (falseSum (mk zs)).toAdd) < 0)) := by
    intro zs
    induction zs with
    | nil => simp [← one_eq_mk]
    | cons z zs ih =>
      rw [show z :: zs = [z] ++ zs from rfl, ← mul_mk]
      simp only [_root_.map_mul, toAdd_mul, List.singleton_append, List.length_cons,
        List.forall_mem_cons]
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨i, s⟩ := z
      generalize (falseSum (mk zs)).toAdd = P at *
      generalize (trueSum (mk zs)).toAdd = Q at *
      refine ⟨?_, fun he => ⟨?_, fun w hw => ?_⟩⟩
      · cases i <;> cases s <;> simp [lift_mk] <;> omega
      · cases i <;> cases s <;> simp [lift_mk] at he ⊢ <;> omega
      · have he' : P.natAbs + Q.natAbs = zs.length := by
          cases i <;> cases s <;> simp [lift_mk] at he <;> omega
        obtain ⟨j, t⟩ := w
        have hw' := ih2 he' _ hw
        cases i <;> cases s <;> cases j <;> cases t <;> simp [lift_mk] at he hw' ⊢ <;> omega
  obtain ⟨hge, hsign⟩ := key xs
  have hsame := hsign (le_antisymm hge hle)
  have sx := hsame x hx
  have sy := hsame y hy
  rw [hxy] at sx
  cases h1 : x.2 <;> cases h2 : y.2 <;> first | rfl | (exfalso; simp [h1, h2] at sx sy; omega)

end FreeGroup
