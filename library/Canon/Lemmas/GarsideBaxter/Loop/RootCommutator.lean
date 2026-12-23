/-
The commutator of the two root vectors of a positive root in the loop algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Loop.StringCommutator
import Canon.Lemmas.GarsideBaxter.Loop.Swap
import Canon.Lemmas.GarsideBaxter.QChar.LoopWeight

/-!
# The commutator of the two root vectors of a positive root

In the quantum loop algebra itself, every positive root `β` has a path along which the iterated
bracket `a` of the `x⁻` and its exchange `b` satisfy `[a, b] = λ (k_β⁻¹ - k_β)` with `λ ≠ 0`:
along a root string the bottom vector is killed by the raising operators of both adjoint actions,
and the factors of the string are products of `q`-integers that do not vanish.

## Main statements

* `GarsideBaxter.Loop.exists_root_commutator`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Loop

open QChar (loopKMon)

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The exchanged action of the quantum affine algebra on the loop algebra. -/
noncomputable def swapLoop (C : CartanDatum I) (q : ℂˣ) :
    QuantumAffine C q →ₐ[ℂ] QuantumLoop C q :=
  (swap C q).comp (toLoop C q)

/-- The exchanged action has central charge one. -/
theorem swapLoop_cHalf : swapLoop C q (cHalf C q 1) = 1 := by
  rw [swapLoop, AlgHom.comp_apply, Borel.toLoop_cHalf, map_one]

/-- The exchanged action inverts the `k_i`. -/
theorem kImage_swapLoop (i : I) :
    kImage (swapLoop C q) i = (kImage (toLoop C q) i)⁻¹ :=
  Units.ext <| (swap_k 1 i).trans (kImage_inv_val (toLoop C q) i).symm

/-- The exchange carries one lowering operator to the other. -/
theorem swap_adF (i : I) (y : QuantumLoop C q) :
    swap C q (Adjoint.adF (toLoop C q) i y) = Adjoint.adF (swapLoop C q) i (swap C q y) := by
  simp [Adjoint.adF_apply, swapLoop]

/-- The exchange of an iterated bracket is the iterated bracket of the exchanged action. -/
theorem swap_lowerWord (l : List I) (j : I) :
    swap C q (Borel.lowerWord C q l j) =
      l.foldr (fun i => ⇑(Adjoint.adF (swapLoop C q) i)) (swapLoop C q (x C q (-1) j 1)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ← ih]
    exact swap_adF i _

variable [Fintype I] [DecidableEq I]

/-- Raising along a string that starts at a vector killed by the raising operator. -/
theorem adE_pow_adF {A : Type*} [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)
    (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) {μ : I → ℤ} {a : A}
    (ha : a ∈ Adjoint.weight π μ) (h0 : Adjoint.adE π i a = 0) (m : ℕ) :
    Adjoint.adE π i ((Adjoint.adF π i ^ (m + 1)) a) =
      (qInt (qPow C q i) ((m : ℤ) + 1) * qInt (qPow C q i) (C.toWeight μ i - m)) •
        (Adjoint.adF π i ^ m) a := by
  induction m with
  | zero =>
    have h1 := Adjoint.adE_adF_sub hq i ha
    rw [h0, map_zero, sub_zero] at h1
    simpa [qInt_one, sub_inv_ne_zero_of_not_isOfFinOrder (hq i)] using h1
  | succ m ih =>
    have h1 := Adjoint.adE_adF_sub hq i (Adjoint.pow_adF_mem_weight π i ha (m + 1))
    rw [ih, map_smul, ← End.mul_apply (Adjoint.adF π i) (Adjoint.adF π i ^ m), ← pow_succ',
      ChevalleyTriples.toWeight_string, sub_eq_iff_eq_add] at h1
    rw [pow_succ', End.mul_apply, h1, ← add_smul]
    congr 1
    have h2 := qInt_mul_succ_sub (hq i) ((m : ℤ) + 1) (C.toWeight μ i)
    rw [show C.toWeight μ i + 1 - ((m : ℤ) + 1) = C.toWeight μ i - m by ring] at h2
    push_cast
    linear_combination h2

/-- The inverse of `k_i` along a string. -/
theorem kImage_inv_mul_pow_adF {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (i : I) {μ : I → ℤ} {a : A}
    (ha : a ∈ Adjoint.weight π μ) (m : ℕ) :
    ((kImage π i)⁻¹ : Aˣ) * (Adjoint.adF π i ^ m) a =
      ((qPow C q i ^ (2 * (m : ℤ) - C.toWeight μ i) : ℂˣ) : ℂ) •
        ((Adjoint.adF π i ^ m) a * ((kImage π i)⁻¹ : Aˣ)) := by
  rw [inv_mul_smul (mem_adWeight.1 (Adjoint.pow_adF_mem_weight π i ha m) i),
    ChevalleyTriples.toWeight_string, ← zpow_neg, neg_sub]

/-- Inside the strings of positive roots all the weights are roots. -/
theorem sub_smul_single_mem_roots (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.roots) {i a : I}
    (ha : a ≠ i) (hβa : β a ≠ 0) {m : ℕ} (hm : (m : ℤ) ≤ C.toWeight β i) :
    β - (m : ℤ) • Pi.single i 1 ∈ C.roots := by
  set α : I → ℤ := Pi.single i 1 with hα
  set n := C.toWeight β i with hn
  have htw : ∀ r : ℤ, C.toWeight (β - r • α) i = n - 2 * r := fun r => by
    rw [C.toWeight_sub, C.toWeight_smul, hα, Pi.sub_apply, Pi.smul_apply,
      ChevalleyTriples.toWeight_single_apply, C.cartan_diag, smul_eq_mul, hn, mul_comm]
  have hcomp : ∀ r : ℤ, (β - r • α) a = β a := fun r => by simp [hα, Pi.single_eq_of_ne ha]
  have hform : ∀ r : ℤ,
      C.form (β - r • α) (C.toWeight α) = (C.d i : ℤ) * (n - 2 * r) := fun r => by
    rw [C.form_toWeight_comm, hα, C.form_single_left, ← hα, htw]
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  -- down from the top of the string
  have hdown : ∀ r : ℕ, 2 * (r : ℤ) ≤ n + 1 → β - (r : ℤ) • α ∈ C.roots := fun r => by
    induction r with
    | zero => simp [hβ]
    | succ r ih =>
      intro hr
      push_cast at hr
      have h := hC.sub_mem_roots (ih (by omega)) (C.single_mem_roots i)
        (by rw [hform]; exact mul_pos hd (by omega))
        (fun h => hβa (by rw [← hcomp r, h, Pi.single_eq_of_ne ha]))
      rwa [sub_sub, ← hα, ← add_one_zsmul, ← Nat.cast_succ] at h
  -- up from the bottom of the string
  have hup : ∀ r : ℕ, 2 * (r : ℤ) ≤ n + 1 → β - (n - r) • α ∈ C.roots := fun r => by
    induction r with
    | zero =>
      intro _
      have h := C.rootReflection_mem_roots i hβ
      convert h using 1
      funext b
      simp [CartanDatum.rootReflection, hα, hn, Pi.single_apply]
    | succ r ih =>
      intro hr
      push_cast at hr
      have h := hC.add_mem_roots (ih (by omega)) (C.single_mem_roots i)
        (by rw [hform]; exact mul_neg_of_pos_of_neg hd (by omega))
        (fun h => hβa (by
          have := congrFun h a
          rw [Pi.add_apply, hcomp, Pi.single_eq_of_ne ha, add_zero] at this
          exact this))
      convert h using 1
      rw [← hα]
      push_cast
      module
  rcases le_or_gt (2 * (m : ℤ)) (n + 1) with h | h
  · exact hdown m h
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (m : ℤ) = n - r := ⟨(n - m).toNat, by omega⟩
    exact hr ▸ hup r (by omega)

/-- Multiplying by `k_i` adds a simple root to the weight of a monomial. -/
theorem kImage_mul_loopKMon (i : I) (μ : I → ℤ) :
    kImage (toLoop C q) i * loopKMon C q μ = loopKMon C q (μ + Pi.single i 1) := by
  rw [loopKMon, loopKMon, add_comm, kWeight_add, kWeight_single, zpow_one, map_mul]
  rfl

/-- A monomial on the generators of degree zero. -/
theorem loopKMon_mul_x (μ : I → ℤ) (s : ℤˣ) (i : I) :
    (loopKMon C q μ : QuantumLoop C q) * toLoop C q (x C q s i 0) =
      ((qPow C q i ^ ((s : ℤ) * C.toWeight μ i) : ℂˣ) : ℂ) •
        (toLoop C q (x C q s i 0) * (loopKMon C q μ : QuantumLoop C q)) := by
  have h := congrArg (toLoop C q) (kWeight_mul_x (C := C) (q := q) μ s i)
  rwa [map_mul, map_smul, map_mul] at h

/-- The commutator of the two root vectors is carried along a root string. -/
theorem commutator_lowerWord_replicate (hC : C.IsFiniteType)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (l : List I) (j i : I) {β₀ : I → ℤ} {lam : ℂ}
    (hsum : pathSum l j = β₀) (hlam : lam ≠ 0)
    (ha0 : Adjoint.adE (toLoop C q) i (Borel.lowerWord C q l j) = 0)
    (hb0 : Adjoint.adE (swapLoop C q) i (swap C q (Borel.lowerWord C q l j)) = 0)
    (h0 : Borel.lowerWord C q l j * swap C q (Borel.lowerWord C q l j) -
        swap C q (Borel.lowerWord C q l j) * Borel.lowerWord C q l j =
      lam • ((((loopKMon C q β₀)⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) -
        (loopKMon C q β₀ : QuantumLoop C q)))
    {M : ℕ} (hM : (M : ℤ) ≤ -C.toWeight β₀ i) :
    ∃ lam' : ℂ, lam' ≠ 0 ∧
      Borel.lowerWord C q (List.replicate M i ++ l) j *
          swap C q (Borel.lowerWord C q (List.replicate M i ++ l) j) -
          swap C q (Borel.lowerWord C q (List.replicate M i ++ l) j) *
            Borel.lowerWord C q (List.replicate M i ++ l) j =
        lam' • ((((loopKMon C q (β₀ + (M : ℤ) • Pi.single i 1))⁻¹ : (QuantumLoop C q)ˣ) :
            QuantumLoop C q) -
          (loopKMon C q (β₀ + (M : ℤ) • Pi.single i 1) : QuantumLoop C q)) := by
  set π := toLoop C q
  set π' := swapLoop C q
  set v := qPow C q i
  set N := C.toWeight (-β₀) i with hN
  set a₀ := Borel.lowerWord C q l j
  set b₀ := swap C q a₀
  set w : ℕ → ℂˣ := fun m => v ^ (2 * (m : ℤ) - N) with hw
  set c : ℕ → ℂ := fun m => qInt v (m : ℤ) * qInt v (N + 1 - m) with hcdef
  set L : ℕ → ℂ := fun m => lam * ∏ r ∈ Finset.range m, -((w r : ℂ) * c (r + 1)) with hLdef
  have hδ : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hmemπ : a₀ ∈ Adjoint.weight π (-β₀) := hsum ▸
    Adjoint.part_le_weight Borel.toLoop_cHalf hC hq _
      (Adjoint.foldr_mem_part_neg Borel.toLoop_cHalf hC hq l j)
  have hmemπ' : b₀ ∈ Adjoint.weight π' (-β₀) := by
    rw [← hsum, show b₀ = _ from swap_lowerWord l j]
    exact Adjoint.part_le_weight swapLoop_cHalf hC hq _
      (Adjoint.foldr_mem_part_neg swapLoop_cHalf hC hq l j)
  have hk' : ∀ m, ((kImage π i : (QuantumLoop C q)ˣ) : QuantumLoop C q) *
      (Adjoint.adF π' i ^ m) b₀ =
        (w m : ℂ) • ((Adjoint.adF π' i ^ m) b₀ * (kImage π i : QuantumLoop C q)) := fun m => by
    have h := kImage_inv_mul_pow_adF π' i hmemπ' m
    rwa [kImage_swapLoop, inv_inv] at h
  have htw : ∀ m : ℕ, C.toWeight (β₀ + (m : ℤ) • Pi.single i 1) i = 2 * (m : ℤ) - N := fun m => by
    rw [C.toWeight_add, C.toWeight_smul, Pi.add_apply, Pi.smul_apply,
      ChevalleyTriples.toWeight_single_apply, C.cartan_diag, hN, C.toWeight_neg, Pi.neg_apply,
      smul_eq_mul]
    ring
  have hc : ∀ m : ℕ, c (m + 1) = qInt v ((m : ℤ) + 1) * qInt v (N - m) := fun m => by
    simp only [hcdef, Nat.cast_succ]; congr 2; ring
  have hstr := commutator_string (e := π (x C q 1 i 0)) (f := π (x C q (-1) i 0))
    (k := (kImage π i : QuantumLoop C q)) (ki := ((kImage π i)⁻¹ : (QuantumLoop C q)ˣ))
    (a := fun m => (Adjoint.adF π i ^ m) a₀) (b := fun m => (Adjoint.adF π' i ^ m) b₀)
    (K := fun m => (loopKMon C q (β₀ + (m : ℤ) • Pi.single i 1) : QuantumLoop C q))
    (Ki := fun m => ((loopKMon C q (β₀ + (m : ℤ) • Pi.single i 1))⁻¹ : (QuantumLoop C q)ˣ))
    (w := w) (c := c) (L := L) hδ ?c0 ?hc ?hL ?h0 ?hfb0 ?ha ?hb ?hea ?hfb ?hka hk' ?hKf ?hKif
    ?hKie ?hKk ?hKik ?hKiki ?hKs ?hKis ?hef M
  case c0 => simp [hcdef]
  case hc =>
    intro m
    have h := qInt_mul_succ_sub (hq i) (m : ℤ) N
    rw [hc, ← h, mul_add, sub_inv_mul_qInt, ← add_sub_assoc]
    simp only [hcdef, hw, v, ← zpow_neg, neg_sub]
  case hL =>
    intro m
    simp only [hLdef, Finset.prod_range_succ]
    ring
  case h0 => simpa [hLdef] using h0
  case hfb0 =>
    rw [Adjoint.adE, adRaise_apply, Units.mul_left_eq_zero] at hb0
    simpa [swapLoop, π', π] using hb0
  case ha =>
    exact fun m => (chevalleyTriples π).lower_pow_succ i hmemπ m
  case hb =>
    intro m
    have h := (chevalleyTriples π').lower_pow_succ i hmemπ' m
    rw [← show π' (x C q (-1) i 0) = π (x C q 1 i 0) by simp [π', π, swapLoop]]
    exact h
  case hea =>
    intro m
    have h := adE_pow_adF π hC hq i hmemπ ha0 m
    rw [← hc, Adjoint.adE, adRaise_apply] at h
    rw [← smul_mul_assoc, ← h, Units.inv_mul_cancel_right]
  case hfb =>
    intro m
    have h := adE_pow_adF π' hC hq i hmemπ' hb0 m
    rw [← hc, Adjoint.adE, adRaise_apply, kImage_swapLoop, inv_inv,
      show π' (x C q 1 i 0) = π (x C q (-1) i 0) by simp [π', π, swapLoop]] at h
    rw [← smul_mul_assoc, ← h, Units.mul_inv_cancel_right]
  case hka => exact fun m => kImage_inv_mul_pow_adF π i hmemπ m
  case hKf =>
    intro m
    rw [loopKMon_mul_x, htw]
    simp [hw, v, π, ← zpow_neg]
  case hKif =>
    intro m
    rw [inv_mul_smul (loopKMon_mul_x _ _ _), htw]
    simp [hw, v, π, ← zpow_neg]
  case hKie =>
    intro m
    rw [inv_mul_smul (loopKMon_mul_x _ _ _), htw]
    simp [hw, v, π]
  case hKk =>
    intro m
    exact ((commute_k_kWeight 1 i _).symm.map π).eq
  case hKik =>
    intro m
    exact (Commute.units_inv_left ((commute_k_kWeight 1 i _).symm.map π)).eq
  case hKiki =>
    intro m
    rw [← Units.val_mul, ← mul_inv_rev, kImage_mul_loopKMon, Nat.cast_succ, add_smul, one_smul,
      add_assoc]
  case hKs =>
    intro m
    rw [← Units.val_mul, kImage_mul_loopKMon, Nat.cast_succ, add_smul, one_smul, add_assoc]
  case hKis =>
    intro m
    rw [← Units.val_mul, ← mul_inv_rev, Nat.cast_succ, add_smul, one_smul, ← add_assoc,
      ← kImage_mul_loopKMon]
    congr 2
    exact (Units.ext ((commute_k_kWeight 1 i _).symm.map π).eq :
      loopKMon C q _ * kImage π i = kImage π i * loopKMon C q _)
  case hef =>
    have h := toLoop_x_commutator (C := C) (q := q) i 0 0
    rwa [add_zero, phi_zero, phi_zero] at h
  refine ⟨L M, mul_ne_zero hlam (Finset.prod_ne_zero_iff.2 fun r hr => ?_), ?_⟩
  · rw [Finset.mem_range] at hr
    rw [hc, neg_ne_zero]
    refine mul_ne_zero (Units.ne_zero _) (qInt_mul_ne_zero (hq i) ?_)
    rw [hN, C.toWeight_neg, Pi.neg_apply]
    omega
  · have ha : Borel.lowerWord C q (List.replicate M i ++ l) j = (Adjoint.adF π i ^ M) a₀ :=
      foldr_replicate_append (Adjoint.adF π) i l _ M
    have hb : swap C q (Borel.lowerWord C q (List.replicate M i ++ l) j) =
        (Adjoint.adF π' i ^ M) b₀ := by
      rw [swap_lowerWord, foldr_replicate_append (Adjoint.adF π') i l _ M,
        show b₀ = _ from swap_lowerWord l j]
    rw [hb, ha]
    exact hstr

/-- **The commutators of root vectors in the loop algebra.** Every positive root has a path of
roots along which the root vector and its exchange have a nonzero multiple of `k_β⁻¹ - k_β` as
commutator. -/
theorem exists_root_commutator (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {β : I → ℤ} (hβ : β ∈ C.roots) (hnn : 0 ≤ β) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ pathSum l j = β ∧
      (∀ l', l' <:+ l → pathSum l' j ∈ C.roots) ∧
      Borel.lowerWord C q l j * swap C q (Borel.lowerWord C q l j) -
          swap C q (Borel.lowerWord C q l j) * Borel.lowerWord C q l j =
        lam • ((((loopKMon C q β)⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) -
          (loopKMon C q β : QuantumLoop C q)) := by
  classical
  induction hn : (∑ a, β a).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  have hβ0 : β ≠ 0 := CartanDatum.ne_zero_of_mem_roots hβ
  obtain ⟨i, hi⟩ : ∃ i, 0 < C.toWeight β i := by
    by_contra h
    push Not at h
    refine (hC β hβ0).not_ge (Finset.sum_nonpos fun i _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (hnn i)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))
  by_cases hsimple : β = Pi.single i 1
  · refine ⟨[], i, ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹, inv_ne_zero ?_,
      by rw [hsimple, pathSum_nil], fun l' hl' => ?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    · rw [List.suffix_nil.1 hl', pathSum_nil]; exact hsimple ▸ hβ
    · rw [Borel.lowerWord_nil, swap_x, neg_neg, ← neg_sub, toLoop_x_commutator, neg_add_cancel,
        phi_zero, phi_zero, ← smul_neg, neg_sub, hsimple, loopKMon, kWeight_single, zpow_one]
      rfl
  obtain ⟨a, hai, haβ⟩ : ∃ a, a ≠ i ∧ 0 < β a := by
    by_contra h
    push Not at h
    have hβi : β = β i • Pi.single i 1 := funext fun a => by
      rcases eq_or_ne a i with rfl | ha
      · simp
      · simp [Pi.single_eq_of_ne ha, le_antisymm (h a ha) (hnn a)]
    rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots (hβi ▸ hβ) with h1 | h1
    · exact hsimple (by rw [hβi, h1, one_smul])
    · have := hnn i; simp [h1] at this
  set α : I → ℤ := Pi.single i 1 with hα
  have hpos : ∀ m : ℤ, β - m • α ∈ C.roots → 0 ≤ β - m • α := fun m hm => by
    refine (hC.nonneg_or_nonpos_of_mem_roots hm).resolve_right fun h => ?_
    have := h a
    simp [hα, Pi.single_eq_of_ne hai] at this
    omega
  have hex : ∃ m : ℕ, β - (m : ℤ) • α ∉ C.roots := by
    refine ⟨(β i).toNat + 1, fun h => ?_⟩
    have := hpos _ h i
    simp [hα] at this
  have hlow : C.toWeight β i < (Nat.find hex : ℤ) := by
    by_contra hle
    exact Nat.find_spec hex (sub_smul_single_mem_roots hC hβ hai haβ.ne' (by omega))
  obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hin : ∀ m ≤ M, β - (m : ℤ) • α ∈ C.roots := fun m hm =>
    not_not.1 (Nat.find_min hex (by omega))
  have hout : β - ((M + 1 : ℕ) : ℤ) • α ∉ C.roots := hM ▸ Nat.find_spec hex
  set β₀ := β - (M : ℤ) • α with hβ₀
  obtain ⟨l, j, lam, hlam, hsum, hpath, hcom⟩ := ih (∑ a, β₀ a).toNat (by
    have h1 : ∑ a, β₀ a = ∑ a, β a - M := by
      simp [hβ₀, hα, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : (0 : ℤ) ≤ ∑ a, β₀ a :=
      Finset.sum_nonneg fun a _ => hpos M (hin M le_rfl) a
    omega) (hin M le_rfl) (hpos M (hin M le_rfl)) rfl
  have hbot : ∀ π : QuantumAffine C q →ₐ[ℂ] QuantumLoop C q, π (cHalf C q 1) = 1 →
      Adjoint.adE π i (l.foldr (fun i => ⇑(Adjoint.adF π i)) (π (x C q (-1) j 1))) = 0 := by
    intro π hπ
    have hmem := (Adjoint.string_part hπ hC hq i).raise_mem _ _
      (Adjoint.foldr_mem_part_neg hπ hC hq l j)
    have hb : β₀ - α = β - ((M + 1 : ℕ) : ℤ) • α := by
      rw [hβ₀, Nat.cast_succ, add_smul, one_smul, sub_sub]
    have hβa : 0 < (β₀ - α) a := by
      rw [hb]; simpa [hα, Pi.single_eq_of_ne hai] using haβ
    rw [hsum, show -β₀ + Pi.single i 1 = -(β₀ - α) by rw [hα]; abel] at hmem
    suffices h : Adjoint.part π (-(β₀ - α)) = ⊥ from
      (Submodule.mem_bot ℂ).1 (h ▸ hmem)
    by_cases h0 : 0 ≤ β₀ - α
    · by_contra hne
      refine hout (hb ▸ (Adjoint.finrank_negPart_le_one hπ hC hq h0 (fun h => ?_) hne).1)
      rw [h] at hβa; exact lt_irrefl _ hβa
    · refine Adjoint.part_eq_bot_of_mixed (fun h => ?_) fun h => h0 (neg_nonpos.1 h)
      have := neg_nonneg.1 h a
      simp only [Pi.zero_apply] at this
      omega
  obtain ⟨lam', hlam', hcom'⟩ := commutator_lowerWord_replicate hC hq l j i hsum hlam
    (hbot _ Borel.toLoop_cHalf) (by rw [swap_lowerWord]; exact hbot _ swapLoop_cHalf) hcom
    (M := M) (by
      rw [hα, C.toWeight_sub, C.toWeight_smul, Pi.sub_apply, Pi.smul_apply,
        ChevalleyTriples.toWeight_single_apply, C.cartan_diag, smul_eq_mul]
      omega)
  have hsum' : ∀ m : ℕ, pathSum (List.replicate m i ++ l) j = β - ((M : ℤ) - m) • α := fun m => by
    rw [pathSum_replicate_append, hsum, sub_smul, ← hα]; abel
  refine ⟨List.replicate M i ++ l, j, lam', hlam', by simp [hsum' M], fun l' hl' => ?_, ?_⟩
  · rcases suffix_replicate_append hl' with h | ⟨m, hm, rfl⟩
    · exact hpath l' h
    · rw [hsum' m, show (M : ℤ) - m = ((M - m : ℕ) : ℤ) by omega]
      exact hin _ (by omega)
  · simpa [hβ₀, hα] using hcom'

end GarsideBaxter.Loop
