/-
Maps from flat unitary bundles to general modifications of induced bundles have full rank.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Sheets
import Mathlib.GroupTheory.OrderOfElement

/-!
# Maps to general modifications of induced bundles

The modification of an induced bundle at one point has only maps of full rank from flat unitary
bundles, if the line bundle on the cyclic covering is general.

## Main results

* `LaszloRigidity.IsHeckeMap.isIndependent_id`: all sheets are independent.
-/

open Complex Set Filter Topology Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {N : ℕ} [NeZero N]

/-- The sheets in `q` consecutive cosets of the multiples of `k`. -/
def cosetSheets (k : ZMod N) (q : ℕ) (x : Fin q × AddSubgroup.zmultiples k) : ZMod N :=
  (x.1 : ℕ) + x.2

/-- The sheets in `q` consecutive cosets, and `a` sheets of the next one. -/
def nextSheets (k : ZMod N) (q a : ℕ) : (Fin q × AddSubgroup.zmultiples k) ⊕ Fin a → ZMod N :=
  Sum.elim (fun x => cosetSheets k q x - q) fun j => (j : ℕ) • -k

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ε : Γ →* Multiplicative (ZMod N)}
  {u : Γ → ZMod N → ℂ} {τ : Γ → Matrix (Fin N) (Fin N) ℂ} {k : ZMod N} {p b z : ℂ}
  {ψ : ℂ → Matrix (ZMod N) (Fin N) ℂ} {q a : ℕ}

namespace IsHeckeMap

/-- The longest independent sequence of cosets. -/
theorem exists_cosets (h : IsHeckeMap ι ε u τ k p b ψ) :
    ∃ q : ℕ, IsIndependent ψ (cosetSheets k q) ∧ ¬IsIndependent ψ (cosetSheets k (q + 1)) := by
  by_contra! h0
  have h1 : ∀ q, IsIndependent ψ (cosetSheets k q) := fun q => by
    induction q with
    | zero => exact h.isIndependent_of_isEmpty _
    | succ q ih => exact h0 q ih
  have h2 := Fintype.card_le_of_injective _ (h.injective_of_isIndependent (h1 (N + 1)))
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h2
  have h3 : 0 < Fintype.card (AddSubgroup.zmultiples k) := Fintype.card_pos
  nlinarith

/-- The longest independent part of the next coset. -/
theorem exists_next (h : IsHeckeMap ι ε u τ k p b ψ) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hε : Function.Surjective ε)
    (hq : IsIndependent ψ (cosetSheets k q)) :
    ∃ a : ℕ, IsIndependent ψ (nextSheets k q a) ∧ ¬IsIndependent ψ (nextSheets k q (a + 1)) := by
  by_contra! h0
  have h1 : ∀ a, IsIndependent ψ (nextSheets k q a) := fun a => by
    induction a with
    | zero =>
      have h1 := h.isIndependent_comp (h.isIndependent_add hu hτ hε hq (-q))
        (Equiv.sumEmpty (Fin q × AddSubgroup.zmultiples k) (Fin 0)).injective
      convert h1 using 1
      funext x
      rcases x with x | x
      · simp [nextSheets, sub_eq_add_neg]
      · exact x.elim0
    | succ a ih => exact h0 a ih
  have h2 := Fintype.card_le_of_injective _ (h.injective_of_isIndependent (h1 (N + 1)))
  rw [Fintype.card_sum, Fintype.card_fin, ZMod.card] at h2
  omega

variable [ε.ker.FiniteIndex] {lam : ZMod N → ε.ker →* Circle} {t : Γ}

/-- **A part of a coset** gives a multiplicative function with at most two poles. -/
theorem exists_hasMultiplier_next (h : IsHeckeMap ι ε u τ k p b ψ) (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hk : k ≠ 0) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hlam : ∀ (γ : ε.ker) j, u γ j = lam j γ)
    (ht : (ε t).toAdd = -k) (ha : IsIndependent ψ (nextSheets k q a))
    (ha' : ¬IsIndependent ψ (nextSheets k q (a + 1))) :
    ∃ E : ℂ → ℤ, (E = 0 ∨ ∃ y ∈ upperHalfPlaneSet, E = orbitDivisor (ι.comp ε.ker.subtype) y) ∧
      HasMultiplier (ι.comp ε.ker.subtype) (fun z =>
        (E - orbitDivisor (ι.comp ε.ker.subtype) p) (moebius (ι t) z) -
          (E - orbitDivisor (ι.comp ε.ker.subtype) p) z) (lam (a • -k) / lam 0) := by
  set s := nextSheets k q a with hs
  have hsl : ∀ c (y : AddSubgroup.zmultiples k), s (.inl (c, y)) = (c : ℕ) + y - q := fun c y => rfl
  have hsr : ∀ j : Fin a, s (.inr j) = (j : ℕ) • -k := fun j => rfl
  have hinj := h.injective_of_isIndependent ha
  have hmem : ∀ x, ¬IsIndependent ψ fun o : Option _ => o.elim (s x) s := fun x h0 =>
    Option.some_ne_none x (h.injective_of_isIndependent h0 rfl)
  have hks : ∀ y : AddSubgroup.zmultiples k, (y : ZMod N) - k ∈ AddSubgroup.zmultiples k :=
    fun y => sub_mem y.2 (AddSubgroup.mem_zmultiples k)
  have hdep : ∀ x, ¬IsIndependent ψ fun o : Option _ => o.elim (s x + (ε t).toAdd) s := fun x => by
    rw [ht]
    rcases x with ⟨c, y⟩ | j
    · convert hmem (.inl (c, ⟨y - k, hks y⟩)) using 5
      simp only [hsl]
      ring
    · rcases eq_or_ne ((j : ℕ) + 1) a with hj | hj
      · refine fun h0 => ha' ?_
        have hf : Function.Injective (Sum.elim (fun x => some (.inl x))
            fun j => (finSuccEquivLast j).map .inr :
              (Fin q × AddSubgroup.zmultiples k) ⊕ Fin (a + 1) →
                Option ((Fin q × AddSubgroup.zmultiples k) ⊕ Fin a)) := by
          refine Function.Injective.sumElim
            (fun x y hxy => Sum.inl_injective (Option.some_injective _ hxy))
            ((Option.map_injective Sum.inr_injective).comp finSuccEquivLast.injective)
            fun x j hxj => ?_
          rcases hj' : finSuccEquivLast j with _ | j' <;> simp [hj'] at hxj
        convert h.isIndependent_comp h0 hf using 1
        funext x
        rcases x with x | i
        · rfl
        · induction i using Fin.lastCases with
          | last =>
            simp only [Function.comp_apply, Sum.elim_inr, finSuccEquivLast_last, Option.map_none,
              Option.elim_none, hsr, ← succ_nsmul, hj]
            simp [nextSheets]
          | cast i =>
            simp only [Function.comp_apply, Sum.elim_inr, finSuccEquivLast_castSucc,
              Option.map_some, Option.elim_some, hsr]
            simp [nextSheets]
      · convert hmem (.inr ⟨j + 1, by omega⟩) using 5
        simp only [hsr]
        rw [succ_nsmul]
  obtain ⟨ν, hν, hF⟩ := h.exists_hasMultiplier (t := t) hu hτ hlam ha hdep
  have hsk : ∀ x, s x ≠ 0 → ∃ x', s x' = s x + k := by
    rintro (⟨c, y⟩ | j) hx
    · exact ⟨.inl (c, ⟨y + k, add_mem y.2 (AddSubgroup.mem_zmultiples k)⟩), by
        simp only [hsl]
        ring⟩
    · have hj : (j : ℕ) ≠ 0 := fun h0 => hx (by rw [hsr, h0, zero_smul])
      refine ⟨.inr ⟨j - 1, by omega⟩, ?_⟩
      rw [hsr, hsr, ← sub_neg_eq_add, eq_sub_iff_add_eq, ← succ_nsmul]
      exact congrArg (· • -k) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj))
  obtain ⟨E, hE, hEν⟩ := h.exists_divisor hι hfree hp hk hu hτ hinj hsk hν
  refine ⟨E, hE, ?_⟩
  have hprod : (∏ x, lam (s x + (ε t).toAdd)) / ∏ x, lam (s x) = lam (a • -k) / lam 0 := by
    have e1 : ∏ x : Fin q × AddSubgroup.zmultiples k, lam (s (.inl x) + -k) =
        ∏ x : Fin q × AddSubgroup.zmultiples k, lam (s (.inl x)) := by
      refine (Finset.prod_congr rfl fun x _ => congrArg lam ?_).trans
        (((Equiv.refl (Fin q)).prodCongr (Equiv.addRight
          (⟨-k, neg_mem (AddSubgroup.mem_zmultiples k)⟩ : AddSubgroup.zmultiples k))).prod_comp
            fun x => lam (s (.inl x)))
      exact (sub_add_eq_add_sub _ _ _).trans (congrArg (· - (q : ZMod N)) (add_assoc _ _ _))
    have e2 := Fin.prod_univ_succ fun j : Fin (a + 1) => lam ((j : ℕ) • -k)
    rw [Fin.prod_univ_castSucc] at e2
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, zero_smul,
      succ_nsmul] at e2
    rw [ht, Fintype.prod_sum_type, Fintype.prod_sum_type, e1]
    simp only [hsr]
    rw [mul_div_mul_left_eq_div, div_eq_div_iff_mul_eq_mul, mul_comm, ← e2, mul_comm]
  rw [← hprod]
  refine hF.congr fun z hz => ?_
  simp only [hEν z hz, hEν _ (moebius_mem (ι t) hz), Pi.sub_apply]

/-- **Full cosets** give a relation between the line bundles on the covering. -/
theorem prod_eq_prod_of_cosets (h : IsHeckeMap ι ε u τ k p b ψ) (hι : IsProperCocompact ι)
    (hp : p ∈ upperHalfPlaneSet) (hk : k ≠ 0) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hε : Function.Surjective ε)
    (hlam : ∀ (γ : ε.ker) j, u γ j = lam j γ) (hq : IsIndependent ψ (cosetSheets k q))
    (hq' : ¬IsIndependent ψ (nextSheets k q 1)) :
    ∏ y : AddSubgroup.zmultiples k, lam (q + y) = ∏ y : AddSubgroup.zmultiples k, lam y := by
  obtain ⟨t, ht⟩ := hε (Multiplicative.ofAdd 1)
  have ht : (ε t).toAdd = 1 := congrArg Multiplicative.toAdd ht
  set s := cosetSheets k q with hs
  have hsl : ∀ c (y : AddSubgroup.zmultiples k), s (c, y) = (c : ℕ) + y := fun c y => rfl
  have hinj := h.injective_of_isIndependent hq
  have hmem : ∀ x, ¬IsIndependent ψ fun o : Option _ => o.elim (s x) s := fun x h0 =>
    Option.some_ne_none x (h.injective_of_isIndependent h0 rfl)
  have hdep : ∀ x, ¬IsIndependent ψ fun o : Option _ => o.elim (s x + (ε t).toAdd) s := by
    rintro ⟨c, y⟩
    rw [ht]
    rcases eq_or_ne ((c : ℕ) + 1) q with hc | hc
    · refine fun h0 => hq' ?_
      have h1 := h.isIndependent_add hu hτ hε h0 (-(q + y))
      have hf : Function.Injective (Sum.elim (fun x => some (x.1, x.2 + y)) fun _ => none :
          (Fin q × AddSubgroup.zmultiples k) ⊕ Fin 1 →
            Option (Fin q × AddSubgroup.zmultiples k)) := by
        refine Function.Injective.sumElim (fun x x' hx => ?_) (Function.injective_of_subsingleton _)
          fun _ _ => Option.some_ne_none _
        simp only [Option.some.injEq, Prod.mk.injEq, add_left_inj] at hx
        exact Prod.ext hx.1 hx.2
      convert h.isIndependent_comp h1 hf using 1
      funext x
      rcases x with x | i
      · simp only [nextSheets, Function.comp_apply, Sum.elim_inl, Option.elim_some, hsl, ← hs]
        push_cast
        ring
      · have hc' : ((c : ℕ) : ZMod N) + 1 = q := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ZMod N) hc
        simp only [nextSheets, Function.comp_apply, Sum.elim_inr, Option.elim_none, hsl,
          Fin.val_eq_zero, zero_smul]
        rw [← hc']
        ring
    · convert hmem (⟨c + 1, by omega⟩, y) using 5
      simp only [hsl]
      push_cast
      ring
  obtain ⟨ν, hν, hF⟩ := h.exists_hasMultiplier (t := t) hu hτ hlam hq hdep
  have hsk : ∀ x, ∃ x', s x' = s x + k := by
    rintro ⟨c, y⟩
    exact ⟨(c, ⟨y + k, add_mem y.2 (AddSubgroup.mem_zmultiples k)⟩), by
      simp only [hsl]
      ring⟩
  have h0 : ∀ z ∈ upperHalfPlaneSet, ν z = 0 := fun z hz =>
    h.order_eq_zero hι hp hk hu hτ hinj hsk hν hz
  obtain ⟨f, hf⟩ := hF
  have h1 := (hf.eq_zero_of_nonneg (isProperCocompact_comp_subtype hι ε.ker) fun z hz => by
    rw [h0 z hz, h0 _ (moebius_mem (ι t) hz), sub_zero]).1
  set χ : ℕ → (ε.ker →* Circle) := fun n => ∏ y : AddSubgroup.zmultiples k, lam (n + y)
  have h2 := Fin.prod_univ_succ fun j : Fin (q + 1) => χ j
  rw [Fin.prod_univ_castSucc] at h2
  have h3 : ∏ x, lam (s x + (ε t).toAdd) = ∏ j : Fin q, χ (j + 1) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun y _ => congrArg lam ?_
    rw [hsl, ht]
    push_cast
    ring
  have h4 : ∏ x, lam (s x) = ∏ j : Fin q, χ j := Fintype.prod_prod_type _
  rw [div_eq_one, h3, h4] at h1
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, h1] at h2
  rw [mul_comm, mul_right_cancel_iff] at h2
  refine h2.trans (Finset.prod_congr rfl fun y _ => ?_)
  rw [Nat.cast_zero, zero_add]

/-- **Maps to general modifications have full rank.** -/
theorem isIndependent_id (h : IsHeckeMap ι ε u τ k p b ψ) (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hk : k ≠ 0) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hε : Function.Surjective ε)
    (hlam : ∀ (γ : ε.ker) j, u γ j = lam j γ)
    (hne : ∃ z ∈ upperHalfPlaneSet, ∃ j l, meromorphicOrderAt (fun w => ψ w j l) z ≠ ⊤)
    (ht : (ε t).toAdd = -k)
    (h1 : ∀ x ∈ AddSubgroup.zmultiples k, x ≠ 0 → ∀ E : ℂ → ℤ,
      (E = 0 ∨ ∃ y ∈ upperHalfPlaneSet, E = orbitDivisor (ι.comp ε.ker.subtype) y) →
        ¬HasMultiplier (ι.comp ε.ker.subtype) (fun z =>
          (E - orbitDivisor (ι.comp ε.ker.subtype) p) (moebius (ι t) z) -
            (E - orbitDivisor (ι.comp ε.ker.subtype) p) z) (lam x / lam 0))
    (h2 : ∀ x ∉ AddSubgroup.zmultiples k, ∏ y : AddSubgroup.zmultiples k, lam (x + y) ≠
      ∏ y : AddSubgroup.zmultiples k, lam y) :
    IsIndependent ψ (id : ZMod N → ZMod N) := by
  obtain ⟨q, hq, hq'⟩ := h.exists_cosets
  obtain ⟨a, ha, ha'⟩ := h.exists_next hu hτ hε hq
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have hq0 : 0 < q := by
      by_contra h0
      obtain rfl : q = 0 := by omega
      obtain ⟨z, hz, j, l, hj⟩ := hne
      have h3 : IsIndependent ψ fun _ : Unit => j := h.isIndependent_of_frequently hz
        (Eventually.frequently (((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
          (h.meromorphicOn j l z hz)).1 hj).mono fun w hw =>
            linearIndependent_unique_iff.2 fun h0 => hw (congrFun h0 l)))
      refine ha' ?_
      convert h.isIndependent_comp (h.isIndependent_add hu hτ hε h3 (-j))
        (f := fun _ : (Fin 0 × AddSubgroup.zmultiples k) ⊕ Fin 1 => ()) ?_ using 1
      · funext x
        rcases x with x | i
        · exact x.1.elim0
        · simp [nextSheets]
      · rintro (x | i) (y | i') -
        · exact x.1.elim0
        · exact x.1.elim0
        · exact y.1.elim0
        · rw [Subsingleton.elim i i']
    by_cases hqk : (q : ZMod N) ∈ AddSubgroup.zmultiples k
    · have h3 : ∀ n : ℕ, ∃ x, cosetSheets k q x = n := fun n => by
        induction n with
        | zero => exact ⟨(⟨0, hq0⟩, 0), by simp [cosetSheets]⟩
        | succ n ih =>
          obtain ⟨⟨c, y⟩, hc⟩ := ih
          rw [cosetSheets] at hc
          rcases eq_or_ne ((c : ℕ) + 1) q with hcq | hcq
          · have hc' : ((c : ℕ) : ZMod N) + 1 = q := by
              exact_mod_cast congrArg (Nat.cast : ℕ → ZMod N) hcq
            refine ⟨(⟨0, hq0⟩, ⟨q + y, add_mem hqk y.2⟩), ?_⟩
            simp only [cosetSheets, Nat.cast_zero, Nat.cast_add, Nat.cast_one, ← hc, ← hc']
            ring
          · refine ⟨(⟨c + 1, by omega⟩, y), ?_⟩
            simp only [cosetSheets, Nat.cast_add, Nat.cast_one, ← hc]
            ring
      have h4 : Function.Surjective (cosetSheets k q) := fun x => by
        obtain ⟨y, hy⟩ := h3 x.val
        exact ⟨y, by rw [hy, ZMod.natCast_zmod_val]⟩
      convert h.isIndependent_comp hq (Function.injective_surjInv h4) using 1
      exact (funext (Function.surjInv_eq h4)).symm
    · exact absurd (h.prod_eq_prod_of_cosets hι hp hk hu hτ hε hlam hq ha') (h2 _ hqk)
  · have ha1 : a • -k ≠ 0 := fun h0 => by
      have h3 : ∀ y : AddSubgroup.zmultiples k, ∃ j : Fin a, (j : ℕ) • -k = y := by
        rintro ⟨_, m, rfl⟩
        have e1 := Int.emod_nonneg (-m) (by omega : (a : ℤ) ≠ 0)
        have e2 := Int.emod_lt_of_pos (-m) (by omega : (0 : ℤ) < a)
        refine ⟨⟨(-m % a).toNat, by omega⟩, ?_⟩
        show (-m % a).toNat • -k = m • k
        rw [← natCast_zsmul, Int.toNat_of_nonneg e1, Int.emod_def, sub_smul, mul_comm, mul_smul,
          natCast_zsmul, h0, smul_zero, sub_zero, neg_smul_neg]
      choose j hj using h3
      refine hq' ?_
      convert h.isIndependent_comp (h.isIndependent_add hu hτ hε ha q)
        (f := fun x : Fin (q + 1) × AddSubgroup.zmultiples k =>
          if hx : (x.1 : ℕ) < q then .inl (⟨x.1, hx⟩, x.2) else .inr (j x.2)) ?_ using 1
      · funext ⟨c, y⟩
        simp only [Function.comp_apply]
        split_ifs with hx
        · simp [nextSheets, cosetSheets]
        · have hc : (c : ℕ) = q := by omega
          simp only [nextSheets, Sum.elim_inr, hj, cosetSheets, hc]
          ring
      · rintro ⟨c, y⟩ ⟨c', y'⟩ hx
        simp only at hx
        split_ifs at hx with h3 h4 h4
        · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hx
          exact Prod.ext (Fin.ext hx.1) hx.2
        · have h5 := congrArg (fun i : Fin a => (i : ℕ) • -k) (Sum.inr_injective hx)
          simp only [hj] at h5
          exact Prod.ext (Fin.ext (by simp only; omega)) (Subtype.ext h5)
    obtain ⟨E, hE, hF⟩ := h.exists_hasMultiplier_next hι hfree hp hk hu hτ hlam ht ha ha'
    exact absurd hF (h1 _ (nsmul_mem (neg_mem (AddSubgroup.mem_zmultiples k)) a) ha1 E hE)

end IsHeckeMap

end LaszloRigidity

end
