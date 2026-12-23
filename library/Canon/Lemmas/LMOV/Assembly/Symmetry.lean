/-
The symmetries of the moments of the power sums under `q ↦ -q` and `q ↦ -q⁻¹`.
-/
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Cable.WritheParity
import Canon.Lemmas.LMOV.Congruence.ParameterSymmetry
import Canon.Lemmas.Braid.DualGarside
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.LMOV.Basic

/-!
# The symmetries of decorated bundles

Let every class `c` of a sublink `S` of decorated bundles have self-writhe zero and carry an
element with block traces the characters at the cycle of length `b c`.  A symmetry of the
parameter with the signs `η` and `κ` takes the value to `η ^ (∑ b c) κ ^ (∑ (b c - 1))` times it:
each class has an odd number of positions and two classes cross an even number of times.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.map_value_eq_of_isParamSymmetry`: the general symmetry;
* `LMOV.Assembly.map_value_of_neg`: `q ↦ -q` gives the sign `(-1) ^ (∑ b c)`;
* `LMOV.Assembly.map_value_of_neg_inv`: `q ↦ -q⁻¹` gives the sign `(-1) ^ (∑ (b c - 1))`;
* `LMOV.Assembly.exists_ringHom_neg`: the map `q ↦ -q` exists.
-/

noncomputable section

namespace LMOV.Cable

open Braid Finset

/-- The exponent sum of the crossing of two bundles further to the right. -/
theorem toAdd_exponentSum_blockProd_shift {N o g : ℕ} : ∀ m : ℕ, o + m + g ≤ N →
    Multiplicative.toAdd (BraidGroup.exponentSum N
      (ArtinFamily.blockProd (ArtinFamily.shift o (BraidGroup.σNat N)) m g)) = (m * g : ℕ)
  | 0, _ => by simp
  | m + 1, h => by
    have e : ArtinFamily.shift m (ArtinFamily.shift o (BraidGroup.σNat N)) =
        ArtinFamily.shift (o + m) (BraidGroup.σNat N) := by
      funext i
      simp only [ArtinFamily.shift_apply]
      congr 1
      omega
    rw [ArtinFamily.blockProd_succ_left, map_mul, toAdd_mul, e,
      toAdd_exponentSum_blockProd_shift m (by omega),
      DualGarside.toAdd_exponentSum_descProd (by omega), Nat.succ_mul, Nat.cast_add]

/-- The exponent sum of a cabled word through the writhes of pairs of classes. -/
theorem toAdd_exponentSum_wordBraid {N k : ℕ} (S : Finset ℕ) {g : ℕ → ℕ}
    (hg : ∀ c ∉ S, g c = 0) : ∀ {w : List (ℕ × Bool)}, IsWordOn k w → ∀ (lab sz : ℕ → ℕ),
    (∀ p < k, sz p = g (lab p)) → offset sz k ≤ N →
    Multiplicative.toAdd (BraidGroup.exponentSum N (wordBraid N w sz)) =
      ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 ≤ x.2),
        (g x.1 * g x.2 : ℤ) * classWrithe x.1 x.2 w lab
  | [], _, _, _, _, _ => by simp [wordBraid, classWrithe]
  | (i, b) :: w, hw, lab, sz, h, hN => by
    obtain ⟨hi, hw'⟩ : i + 1 < k ∧ IsWordOn k w := isWordOn_cons.1 hw
    have ih := toAdd_exponentSum_wordBraid (N := N) S hg hw' (lab ∘ swapPos i) (sz ∘ swapPos i)
      (fun p hp => h _ (by rw [swapPos_apply]; split_ifs <;> omega))
      (by rw [offset_comp_swapPos sz i k (by omega)]; exact hN)
    have hle : offset sz i + sz i + sz (i + 1) ≤ N := by
      have h1 := offset_add_le sz hi
      rw [offset_succ] at h1
      omega
    have hl : Multiplicative.toAdd (BraidGroup.exponentSum N (letterBraid N sz (i, b))) =
        cond b 1 (-1) * ((g (lab i) * g (lab (i + 1)) : ℕ) : ℤ) := by
      rw [← h i (by omega), ← h (i + 1) hi]
      cases b
      · rw [letterBraid_false, map_inv, toAdd_inv,
          toAdd_exponentSum_blockProd_shift _ (by omega)]
        simp
      · rw [letterBraid_true, toAdd_exponentSum_blockProd_shift _ (by omega)]
        simp [mul_comm]
    rw [wordBraid, map_mul, toAdd_mul, hl, ih]
    simp only [classWrithe, mul_add, sum_add_distrib]
    congr 1
    set x₀ : ℕ × ℕ := (min (lab i) (lab (i + 1)), max (lab i) (lab (i + 1))) with hx₀
    rw [sum_eq_single x₀]
    · rw [if_pos (by
        simp only [hx₀]
        rcases le_total (lab i) (lab (i + 1)) with e | e <;> simp [e])]
      rcases le_total (lab i) (lab (i + 1)) with e | e <;> cases b <;> simp [hx₀, e] <;> ring
    · intro x hx hne
      rw [if_neg, mul_zero]
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;>
        · have := (mem_filter.1 hx).2
          exact hne (Prod.ext (by simp [hx₀]; omega) (by simp [hx₀]; omega))
    · intro hx
      have : g x₀.1 = 0 ∨ g x₀.2 = 0 := by
        by_contra hne
        refine hx (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, min_le_max⟩) <;>
          by_contra hc <;> exact hne (by simp [hg _ hc])
      rcases this with e | e <;> simp [e]

end LMOV.Cable

namespace LMOV.Configuration.Bundled

open Finset Function Congruence Cable HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable {B : Bundled}

section Scalars

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- Scalars come out of the decorations. -/
theorem value_smul (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    (hS : S ⊆ B.classes) (r : ℕ → R) (D : ∀ c, Hk s (B.size c)) :
    B.value s circle param N (fun c => r c • D c) S =
      (∏ c ∈ S, r c) * B.value s circle param N D S := by
  classical
  have key : ∀ T ⊆ S,
      B.value s circle param N (T.piecewise (fun c => r c • D c) D) S =
        (∏ c ∈ T, r c) * B.value s circle param N D S := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert c T hcT ih =>
      intro hT
      rw [insert_subset_iff] at hT
      obtain ⟨τ, hτ, -⟩ := exists_trace_eq_value_update s circle param hB hN (hS hT.1) hT.1
        (T.piecewise (fun c => r c • D c) D)
      rw [piecewise_insert, hτ, map_smul, ← hτ, smul_eq_mul, prod_insert hcT, mul_assoc, ← ih hT.2]
      congr 2
      rw [← piecewise_eq_of_notMem T (fun c => r c • D c) D hcT, update_eq_self]
  rw [← key S subset_rfl]
  exact value_congr s circle param fun c _ hc => Eq.symm (piecewise_eq_of_mem (i := c) _ _ _ hc)

end Scalars

/-- The number of strands has the parity of the sum of the bundle sizes of the classes. -/
theorem even_strands_add_sum (hB : B.IsValid) {S : Finset ℕ} (hS : S ⊆ B.classes)
    (hw : ∀ c ∈ S, classWrithe c c B.word B.lab = 0) :
    Even (B.strands S + ∑ c ∈ S, B.size c) := by
  have e : B.strands S =
      ∑ c ∈ S, ((range B.k).filter fun p => B.lab p = c).card * B.size c := by
    rw [strands, sum_congr rfl fun p hp => show B.sizes S p =
      ∑ c ∈ S, if B.lab p = c then B.size c else 0 by
        rw [sum_ite_eq, sizes]
        simp [mem_range.1 hp], sum_comm]
    simp [← sum_filter]
  rw [e, ← sum_add_distrib]
  refine even_sum _ fun c hc => ?_
  obtain ⟨hk, hlab⟩ := firstPos_spec (hS hc)
  obtain ⟨r, hr⟩ := odd_card_of_classWrithe_eq_zero hB.isWordOn hB.lab_perm
    (fun p hp q hq e1 e2 => hB.sameCycle p hp q hq (e1.trans e2.symm)) ⟨_, hk, hlab⟩ (hw c hc)
  exact ⟨(r + 1) * B.size c, by rw [hr]; ring⟩

/-- The word braid of a sublink has an even exponent sum. -/
theorem even_exponentSum (hB : B.IsValid) {S : Finset ℕ} {N : ℕ} (hN : B.strands S ≤ N)
    (hw : ∀ c ∈ S, classWrithe c c B.word B.lab = 0) :
    Even (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum N (wordBraid N B.word (B.sizes S)))) := by
  rw [toAdd_exponentSum_wordBraid S (g := fun c => if c ∈ S then B.size c else 0)
    (fun c hc => if_neg hc) hB.isWordOn B.lab (B.sizes S) (fun p hp => by simp [sizes, hp]) hN]
  refine even_sum _ fun x hx => Even.mul_left ?_ _
  obtain ⟨x1, x2⟩ := x
  rcases eq_or_ne x1 x2 with rfl | hne
  · rw [hw _ (mem_product.1 (mem_filter.1 hx).1).1]
    exact ⟨0, rfl⟩
  · exact even_classWrithe hB.isWordOn hB.lab_perm hne

variable {K : Type*} [Field K] [CharZero K] {s : Kˣ} {σ : K →+* K} {η c κ : Kˣ}

omit [CharZero K] in
/-- A symmetry of the parameter takes a value to a power of the sign times the value of the
images of the decorations. -/
theorem map_value_eq_zpow_mul (h : IsParamSymmetry s σ η c κ) {cK pK : K} (hc : σ cK = η * cK)
    (hp : σ pK = c * pK) (N : ℕ) (D : ∀ c, Hk s (B.size c)) (S : Finset ℕ) :
    σ (B.value s cK pK N D S) =
      ((η ^ ((B.strands S : ℤ) + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum N (wordBraid N B.word (B.sizes S)))) : Kˣ) : K) *
      B.value s cK pK N (fun c => h.symHom (B.size c) (D c)) S := by
  rw [value, value, map_mul σ, map_pow, hc, ← h.map_family hp, map_mul (h.symHom N),
    h.symHom_crossHom, mul_smul_comm, map_smul, smul_eq_mul]
  have hd : h.symHom N (B.decoProd s N S D) =
      B.decoProd s N S fun c => h.symHom (B.size c) (D c) := by
    rw [decoProd, decoProd, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    rw [Function.comp_apply, apply_ite (h.symHom N), map_one, h.symHom_slot]
  rw [hd, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val η, mul_pow]
  ring

/-- **The symmetry of decorated bundles.** -/
theorem map_value_eq_of_isParamSymmetry [DecidableEq YoungDiagram]
    (h : IsParamSymmetry s σ η c κ) (ht : Admissible (s ^ 2)) {cK pK : K}
    (hc : σ cK = η * cK) (hp : σ pK = c * pK) (hB : B.IsValid) {N : ℕ}
    (hN : B.strands B.classes ≤ N) {S : Finset ℕ} (hS : S ⊆ B.classes)
    (hw : ∀ c ∈ S, classWrithe c c B.word B.lab = 0) {D : ∀ c, Hk s (B.size c)}
    (hD : ∀ c ∈ S, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K)) :
    σ (B.value s cK pK N D S) =
      (η : K) ^ (∑ c ∈ S, B.size c) * (κ : K) ^ (∑ c ∈ S, (B.size c - 1)) *
        B.value s cK pK N D S := by
  have hNS := (B.strands_mono hS).trans hN
  have hval : B.value s cK pK N (fun c => h.symHom (B.size c) (D c)) S =
      (κ : K) ^ (∑ c ∈ S, (B.size c - 1)) * B.value s cK pK N D S := by
    rw [← prod_pow_eq_pow_sum, ← value_smul s cK pK hB hNS hS]
    refine value_eq_of_blockTrace_eq s cK pK ht hB hN hS fun c hc ν hν => ?_
    rw [h.blockTrace_symHom_eq ht (hD c hc) hν, map_smul, ← hD c hc ν hν]
    simp [Matrix.blockTrace, mul_sum]
  rw [map_value_eq_zpow_mul h hc hp, hval, ← mul_assoc]
  congr 2
  obtain ⟨r, hr⟩ := even_exponentSum hB hNS hw
  obtain ⟨r', hr'⟩ := even_strands_add_sum hB hS hw
  have e2 : η ^ (2 : ℤ) = 1 := by rw [zpow_two, h.mul_self]
  rw [hr, ← Units.val_pow_eq_pow_val]
  congr 1
  rw [show ((B.strands S : ℤ) + (r + r)) =
    (2 : ℤ) * ((r' : ℤ) - (∑ c ∈ S, B.size c : ℕ) + r) + (∑ c ∈ S, B.size c : ℕ) by omega,
    zpow_add, zpow_mul, e2, one_zpow, one_mul, zpow_natCast]

end LMOV.Configuration.Bundled

namespace LMOV.Assembly

open Finset Homfly Congruence Cable LMOV.Configuration HeckeAlgebraB.ContentRep YoungDiagram

/-- An endomorphism of `ℚ(a, q)` that fixes `a` and squares to one at `q` is an involution. -/
theorem involutive_of_apply_q {σ : AQField →+* AQField}
    (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (σ (AQField.q : AQField)) = AQField.q) (x : AQField) : σ (σ x) = x := by
  have h : σ.comp σ = RingHom.id AQField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
    · exact DFunLike.congr_fun (RingHom.ext_rat
        (((σ.comp σ).comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp MvPolynomial.C)
        (((RingHom.id AQField).comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp
          MvPolynomial.C)) r
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      fin_cases i
      · exact show σ (σ (AQField.a : AQField)) = AQField.a by rw [ha, ha]
      · exact hq
  exact DFunLike.congr_fun h x

/-- The square of `q` is not one. -/
theorem sq_q_sub_one_ne_zero : ((AQField.q ^ 2 : AQFieldˣ) : AQField) - 1 ≠ 0 := by
  intro h
  refine Polynomial.X_pow_sub_C_ne_zero (R := ℚ) two_pos 1 (AQField.aeval_q_injective ?_)
  rw [map_zero, map_sub, map_pow, Polynomial.aeval_X, map_one, map_one]
  simpa using h

/-- The map `a ↦ a`, `q ↦ -q` of `ℚ(a, q)` exists. -/
theorem exists_ringHom_neg : ∃ σ : AQField →+* AQField,
    σ (AQField.a : AQField) = AQField.a ∧ σ (AQField.q : AQField) = -(AQField.q : AQField) := by
  set f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] with hf
  have hff : f.comp f = AlgHom.id ℚ _ := MvPolynomial.algHom_ext fun i => by
    fin_cases i <;> simp [hf]
  have hinj : Function.Injective f := fun x y e => by
    simpa using (DFunLike.congr_fun hff x).symm.trans
      ((congrArg f e).trans (DFunLike.congr_fun hff y))
  refine ⟨IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp f.toRingHom)
    ((IsFractionRing.injective _ AQField).comp hinj), ?_, ?_⟩
  · exact (IsFractionRing.lift_algebraMap _ (MvPolynomial.X 0)).trans (by simp [hf]; rfl)
  · exact (IsFractionRing.lift_algebraMap _ (MvPolynomial.X 1)).trans (by simp [hf]; rfl)

variable {σ : AQField →+* AQField}

/-- The symmetry `q ↦ -q`. -/
theorem isParamSymmetry_neg (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -(AQField.q : AQField)) :
    IsParamSymmetry AQField.q σ (-1) 1 1 where
  map_unit := by rw [hq]; simp
  mul_self := by simp
  map_sub_one := by simp [hq]
  map_qnum n _ := by simp [qnum_natCast, hq]
  involutive := involutive_of_apply_q ha (by rw [hq, map_neg, hq, neg_neg])

/-- The symmetry `q ↦ -q⁻¹`. -/
theorem isParamSymmetry_neg_inv (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -((AQField.q⁻¹ : AQFieldˣ) : AQField)) :
    IsParamSymmetry AQField.q σ 1 (-(AQField.q ^ 2)⁻¹) (-1) where
  map_unit := by
    rw [hq]
    simp [sq]
  mul_self := by simp
  map_sub_one := by
    simp only [Units.val_pow_eq_pow_val, map_pow, hq, Units.val_neg, Units.val_inv_eq_inv_val,
      neg_sq, inv_pow]
    field_simp [AQField.q.ne_zero]
    ring
  map_qnum n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine mul_left_cancel₀ sq_q_sub_one_ne_zero ?_
    have e1 := sub_one_mul_qnum (AQField.q ^ 2) ((m + 1 : ℕ) : ℤ)
    have e2 := congrArg σ e1
    rw [zp_natCast, map_mul, map_sub, map_sub, map_pow, map_one] at e2
    have et : σ ((AQField.q ^ 2 : AQFieldˣ) : AQField) =
        (((AQField.q ^ 2)⁻¹ : AQFieldˣ) : AQField) := by
      simp [hq, inv_pow]
    rw [et] at e2
    rw [zp_natCast] at e1
    rw [Units.val_inv_eq_inv_val] at e2
    simp only [Nat.add_sub_cancel, ← mul_pow, Units.val_neg, Units.val_one,
      Units.val_inv_eq_inv_val, neg_mul_neg, one_mul]
    generalize hT : ((AQField.q ^ 2 : AQFieldˣ) : AQField) = T at e1 e2 ⊢
    have hu : T⁻¹ * T = 1 := inv_mul_cancel₀ (hT ▸ Units.ne_zero _)
    have hP : T⁻¹ ^ m * T ^ m = 1 := by rw [← mul_pow, hu, one_pow]
    rw [pow_succ T] at e1
    rw [pow_succ T⁻¹] at e2
    linear_combination (-T) * e2 - T⁻¹ ^ m * e1 +
      (σ (qnum (AQField.q ^ 2) ((m + 1 : ℕ) : ℤ)) - T⁻¹ ^ m) * hu - T * hP
  involutive := involutive_of_apply_q ha (by
    rw [hq, map_neg, Units.val_inv_eq_inv_val, map_inv₀, hq, Units.val_inv_eq_inv_val, inv_neg,
      inv_inv, neg_neg])

variable {B : Bundled} [DecidableEq YoungDiagram]

/-- **The symmetry `q ↦ -q` of the moments.** -/
theorem map_value_of_neg (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -(AQField.q : AQField))
    (ht : Admissible (AQField.q ^ 2)) {v : AQField} (hv : σ v = v) (hB : B.IsValid) {N : ℕ}
    (hN : B.strands B.classes ≤ N) {S : Finset ℕ} (hS : S ⊆ B.classes)
    (hw : ∀ c ∈ S, classWrithe c c B.word B.lab = 0) {D : ∀ c, Hk AQField.q (B.size c)}
    (hD : ∀ c ∈ S, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : AQField)) :
    σ (B.value AQField.q ((v⁻¹ - v) / skeinZ AQField.q)
        ((AQField.q : AQField) * skeinZ AQField.q / (1 - v ^ 2)) N D S) =
      (-1) ^ (∑ c ∈ S, B.size c) * B.value AQField.q ((v⁻¹ - v) / skeinZ AQField.q)
        ((AQField.q : AQField) * skeinZ AQField.q / (1 - v ^ 2)) N D S := by
  have hz : σ (skeinZ AQField.q) = -skeinZ AQField.q := by
    simp only [skeinZ, Units.val_inv_eq_inv_val, map_sub, map_inv₀, hq, inv_neg]
    ring
  rw [Bundled.map_value_eq_of_isParamSymmetry (isParamSymmetry_neg ha hq) ht
    (by simp [hz, hv, div_neg]) (by simp [hz, hv, hq]) hB hN hS hw hD]
  simp

/-- **The symmetry `q ↦ -q⁻¹` of the moments.** -/
theorem map_value_of_neg_inv (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -((AQField.q⁻¹ : AQFieldˣ) : AQField))
    (ht : Admissible (AQField.q ^ 2)) {v : AQField} (hv : σ v = v) (hB : B.IsValid) {N : ℕ}
    (hN : B.strands B.classes ≤ N) {S : Finset ℕ} (hS : S ⊆ B.classes)
    (hw : ∀ c ∈ S, classWrithe c c B.word B.lab = 0) {D : ∀ c, Hk AQField.q (B.size c)}
    (hD : ∀ c ∈ S, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : AQField)) :
    σ (B.value AQField.q ((v⁻¹ - v) / skeinZ AQField.q)
        ((AQField.q : AQField) * skeinZ AQField.q / (1 - v ^ 2)) N D S) =
      (-1) ^ (∑ c ∈ S, (B.size c - 1)) * B.value AQField.q ((v⁻¹ - v) / skeinZ AQField.q)
        ((AQField.q : AQField) * skeinZ AQField.q / (1 - v ^ 2)) N D S := by
  have hz : σ (skeinZ AQField.q) = skeinZ AQField.q := by
    simp only [skeinZ, Units.val_inv_eq_inv_val, map_sub, map_inv₀, hq, inv_neg, inv_inv]
    ring
  rw [Bundled.map_value_eq_of_isParamSymmetry (isParamSymmetry_neg_inv ha hq) ht
    (by simp [hz, hv])
    (by
      simp only [map_mul, map_div₀, map_sub, map_one, map_pow, hz, hv, hq, Units.val_neg,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [AQField.q.ne_zero]) hB hN hS hw hD]
  simp

end LMOV.Assembly

end
