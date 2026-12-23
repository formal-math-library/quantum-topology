/-
The twist of a positive configuration is positive.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.TwistRecognition
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveConfiguration
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentInverse

/-!
# The sign of the twist

Let `(F, H, E, G)` be positive, with `F` and `G` the attracting and the repelling flag of a
monodromy that is triangular in the frame of the side `F H` of the triangle `F H E`.  In the
eigenframe the flag `H` is then `W E⁻` with `W` totally positive unitriangular.  So an element that
exchanges the flags of two such configurations and puts `H` on the other side is a twist by
positive numbers.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_eigenFrame_smul`: the second vertex in the eigenframe.
* `GarsideBaxter.HigherTeichmuller.twist_pos`: the sign.
* `GarsideBaxter.HigherTeichmuller.exists_eq_twistClass`: the element is a positive twist.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The frame of a side gives the first vector of the third flag alternating signs. -/
theorem frameRow_dotProduct_third {K : Type*} [Field K] {g : Fin 3 → Matrix (Fin m) (Fin m) K}
    (hg : IsGenericFrames g) (i : Fin m) :
    frameMatrix g i ⬝ᵥ colVec (g 2) 0 = (-1) ^ (i : ℕ) := by
  change frameRow g i (m - 1 - i) 0 ⬝ᵥ _ = _
  rw [frameRow_dotProduct g (by omega)]
  simp only [prefixCols_zero, List.nil_append]
  have hne : frameMinor g i (m - 1 - i) 1 ≠ 0 := hg _ _ _ (by omega)
  have hf : frameMinor g i (m - 1 - i) (0 + 1) =
      rowsDet (prefixCols (g 0) i ++ (prefixCols (g 1) (m - 1 - i) ++ [colVec (g 2) 0])) := by
    simp [frameMinor, prefixCols_succ]
  rw [← hf, div_mul_cancel₀ _ hne]

/-- The frame of the first side of a positive triple in normal form is diagonal with alternating
signs. -/
theorem exists_projFrame_normalForm (hm : 0 < m) {u : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) :
    ∃ t : GL (Fin m) ℝ, (t : Matrix (Fin m) (Fin m) ℝ).IsDiag ∧
      (∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * t i i) ∧
      projFrame ![plusFlag m, minusFlag m, u • minusFlag m] = ProjGenLinGroup.mk t := by
  set g : Fin 3 → GL (Fin m) ℝ := ![1, revFrame, u * revFrame]
  have hS : (![plusFlag m, minusFlag m, u • minusFlag m] : Fin 3 → RealFlag m) =
      fun i => (g i : RealFlag m) := funext fun i => by
    fin_cases i <;> simp [g, minusFlag_eq, plusFlag]
  have hpos : IsPositiveTuple ![plusFlag m, minusFlag m, u • minusFlag m] :=
    ⟨1, fun _ => u, fun _ => hu, fun k => by fin_cases k <;> simp⟩
  have hgen := isGenericTriple_of_isPositiveTuple hpos
  rw [hS] at hgen
  have hgen' := (isGenericFrames_iff g).2 hgen
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (det_frameMatrix_ne_zero hgen'), ?_⟩
  set t := GeneralLinearGroup.mkOfDetNeZero _ (det_frameMatrix_ne_zero hgen')
  have ht : projFrame ![plusFlag m, minusFlag m, u • minusFlag m] = ProjGenLinGroup.mk t := by
    rw [hS, projFrame_mk g hm hgen', projFrameOf, dif_pos (det_frameMatrix_ne_zero hgen')]
  have hd : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
    obtain ⟨h0, h1⟩ := projFrame_smul_first hgen hm
    rw [← hS, ht] at h0 h1
    refine isDiag_of_smul_eq_self h0 ?_
    rw [minusFlag_eq]
    exact h1
  refine ⟨hd, fun i => ?_, ht⟩
  have e := frameRow_dotProduct_third hgen' i
  rw [colVec, dif_pos hm, dotProduct, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)] at e
  · have he : (t : Matrix (Fin m) (Fin m) ℝ) i i *
        (u : Matrix (Fin m) (Fin m) ℝ) i (Fin.rev ⟨0, hm⟩) = (-1) ^ (i : ℕ) := by
      rw [← mul_revFrame_apply]
      exact e
    have hu' : 0 < (u : Matrix (Fin m) (Fin m) ℝ) i (Fin.rev ⟨0, hm⟩) :=
      IsTotallyPositiveUnipotent.apply_pos hu (Fin.le_def.2 (by rw [Fin.val_rev]; simp only; omega))
    refine pos_of_mul_pos_left ?_ hu'.le
    rw [mul_assoc, he, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    exact one_pos
  · exact mul_eq_zero_of_left (hd hk.symm) _

/-- The product of diagonal matrices. -/
theorem mul_apply_of_isDiag {t : GL (Fin m) ℝ} (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    (u : GL (Fin m) ℝ) (i j : Fin m) : (t * u) i j = t i i * u i j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by
    rw [ht hk.symm, zero_mul]) (by simp)]

/-- **The second vertex in the eigenframe.** -/
theorem exists_eigenFrame_smul (hm : 0 < m) {F H E G : RealFlag m} (X : PGL(m, ℝ))
    (hq : IsPositiveTuple ![F, H, E, G])
    (hG : eigenFrame (projFrame ![F, H, E]) X • G = ((revFrame : GL (Fin m) ℝ) : RealFlag m)) :
    ∃ W : GL (Fin m) ℝ, IsTotallyPositiveUnipotent W ∧
      eigenFrame (projFrame ![F, H, E]) X • H = W • minusFlag m := by
  obtain ⟨g, u, hu, h⟩ := hq
  have h0 : g • F = plusFlag m := by simpa using h 0
  have h1 : g • H = minusFlag m := by simpa using h 1
  have h2 : g • E = u 0 • minusFlag m := by simpa using h 2
  have h3 : g • G = (u 0 * u 1) • minusFlag m := by simpa [List.range_succ] using h 3
  obtain ⟨t, ht, htsign, htP⟩ := exists_projFrame_normalForm hm (hu 0)
  have hS : ![F, H, E] = fun i => ProjGenLinGroup.mk g⁻¹ •
      (![plusFlag m, minusFlag m, u 0 • minusFlag m] i : RealFlag m) := funext fun i => by
    rw [← h2, ← h0, ← h1]
    fin_cases i <;> exact (inv_smul_smul g _).symm
  have hgen : IsGenericTriple ![plusFlag m, minusFlag m, u 0 • minusFlag m] :=
    isGenericTriple_of_isPositiveTuple
      ⟨1, fun _ => u 0, fun _ => hu 0, fun k => by fin_cases k <;> simp⟩
  have hP : projFrame ![F, H, E] = ProjGenLinGroup.mk (t * g) := by
    have e := projFrame_smul hgen (ProjGenLinGroup.mk g⁻¹) hm
    rw [← hS, htP, map_inv, mul_inv_eq_iff_eq_mul] at e
    rw [e, map_mul]
  obtain ⟨B, hB⟩ := ProjGenLinGroup.mk_surjective
    (projFrame ![F, H, E] * X * (projFrame ![F, H, E])⁻¹)
  set V := eigenGL (B : Matrix (Fin m) (Fin m) ℝ)
  have hT : eigenFrame (projFrame ![F, H, E]) X = ProjGenLinGroup.mk (V⁻¹ * (t * g)) := by
    rw [eigenFrame, ← hB, eigenClass_mk, hP, map_mul ProjGenLinGroup.mk V⁻¹, map_inv]
  set q := u 0 * u 1
  have hq' : IsTotallyPositiveUnipotent q := IsTotallyPositiveUnipotent.mul (hu 0) (hu 1)
  have hV : V = t * q * t⁻¹ := by
    refine eq_of_smul_minusFlag_eq (eigenGL_mem_borelUpper _) (fun i => eigenMatrix_self _ i)
      (fun i j hij => ?_) (fun i => ?_) ?_
    · rw [conj_apply_of_isDiag ht, hq'.2.1 hij, mul_zero, zero_div]
    · rw [conj_apply_of_isDiag ht, hq'.1, mul_one, div_self (apply_self_ne_zero_of_isDiag ht i)]
    · rw [hT] at hG
      change (V⁻¹ * (t * g)) • G = ((revFrame : GL (Fin m) ℝ) : RealFlag m) at hG
      rw [mul_smul, mul_smul, h3, smul_smul_minusFlag_of_isDiag ht, ← minusFlag_eq,
        inv_smul_eq_iff] at hG
      exact hG.symm
  obtain ⟨s, hs, hs'⟩ := exists_alternating m
  have hts : ((t * s⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag := fun i j hij => by
    change (t * s⁻¹) i j = 0
    rw [mul_apply_of_isDiag ht]
    refine mul_eq_zero_of_right _ ?_
    have e := mul_apply_of_isDiag hs s⁻¹ i j
    rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hij] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (apply_self_ne_zero_of_isDiag hs i)
  have htspos : ∀ i, 0 < (t * s⁻¹) i i := fun i => by
    have e := mul_apply_of_isDiag hts s i i
    rw [inv_mul_cancel_right] at e
    have := htsign i
    rw [e, hs', mul_left_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one] at this
    exact this
  refine ⟨V⁻¹, ?_, ?_⟩
  · rw [hV, show (t * q * t⁻¹)⁻¹ = t * s⁻¹ * (s * q⁻¹ * s⁻¹) * (t * s⁻¹)⁻¹ by group]
    exact isTotallyPositiveUnipotent_conj hts (fun i j => mul_pos (htspos i) (htspos j))
      (isTotallyPositiveUnipotent_sign_conj_inv hs hs' hq')
  · rw [hT]
    change (V⁻¹ * (t * g)) • H = _
    rw [mul_smul, mul_smul, h1, smul_minusFlag_of_isDiag ht]

/-- **The twist of a positive configuration is positive.** -/
theorem twist_pos {F' H' G' K' : RealFlag m} {T' : PGL(m, ℝ)} {W W' : GL (Fin m) ℝ} {s : ℕ → ℝ}
    (hs : ∀ a, 0 < a → a < m → s a ≠ 0) (hW : IsTotallyPositiveUnipotent W)
    (hW' : IsTotallyPositiveUnipotent W')
    (hF : T' • F' = ((1 : GL (Fin m) ℝ) : RealFlag m))
    (hH : T' • H' = W' • minusFlag m)
    (hG : T' • G' = ((revFrame : GL (Fin m) ℝ) : RealFlag m))
    (hq : IsPositiveTuple ![F', H', G', K'])
    (hK : (crossClass s : PGL(m, ℝ)) • (W • minusFlag m) = T' • K') {a : ℕ} (ha : 0 < a)
    (ham : a < m) : 0 < s a := by
  obtain ⟨N, rfl⟩ := ProjGenLinGroup.mk_surjective T'
  change N • F' = plusFlag m at hF
  change N • H' = _ at hH
  change N • G' = _ at hG
  obtain ⟨g, u, hu, h⟩ := hq
  have h0 : g • F' = plusFlag m := by simpa using h 0
  have h1 : g • H' = minusFlag m := by simpa using h 1
  have h2 : g • G' = u 0 • minusFlag m := by simpa using h 2
  have h3 : g • K' = (u 0 * u 1) • minusFlag m := by simpa [List.range_succ] using h 3
  set D := N * g⁻¹ * u 0
  have hD : (D : Matrix (Fin m) (Fin m) ℝ).IsDiag := isDiag_of_smul_eq_self
    (by rw [mul_smul, (smul_plusFlag_eq_self_iff _).2 (hu 0).2.1, ← h0, mul_smul, inv_smul_smul, hF,
      h0])
    (by rw [mul_smul, ← h2, mul_smul, inv_smul_smul, hG, minusFlag_eq])
  have hN : N = D * (u 0)⁻¹ * g := by simp [D, mul_assoc]
  obtain ⟨σ, hσ, hσ'⟩ := exists_alternating m
  have hinv := isTotallyPositiveUnipotent_sign_conj_inv hσ hσ' (hu 0)
  have hW'eq : W' = D * (u 0)⁻¹ * D⁻¹ := by
    have hup : (((u 0)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
      (smul_plusFlag_eq_self_iff _).1
        (inv_smul_eq_iff.2 ((smul_plusFlag_eq_self_iff (u 0)).2 (hu 0).2.1).symm)
    refine eq_of_smul_minusFlag_eq hW'.2.1 hW'.1 (fun i j hij => ?_) (fun i => ?_) ?_
    · rw [conj_apply_of_isDiag hD, hup hij, mul_zero, zero_div]
    · have h := hinv.1 i
      rw [conj_apply_of_isDiag hσ, mul_div_right_comm, div_self (apply_self_ne_zero_of_isDiag hσ i),
        one_mul] at h
      rw [conj_apply_of_isDiag hD, h, mul_one, div_self (apply_self_ne_zero_of_isDiag hD i)]
    · rw [← hH, hN, mul_smul, mul_smul, h1, smul_smul_minusFlag_of_isDiag hD]
  have hsign : ∀ i j : Fin m, i ≤ j →
      0 < (-1) ^ (i : ℕ) * D i i * ((-1) ^ (j : ℕ) * D j j) := fun i j hij => by
    have p1 := IsTotallyPositiveUnipotent.apply_pos hW' hij
    rw [hW'eq, conj_apply_of_isDiag hD] at p1
    have p2 := IsTotallyPositiveUnipotent.apply_pos hinv hij
    rw [conj_apply_of_isDiag hσ, hσ', hσ', div_eq_mul_inv, ← inv_pow, inv_neg_one] at p2
    have hj : (D : Matrix (Fin m) (Fin m) ℝ) j j ≠ 0 := apply_self_ne_zero_of_isDiag hD j
    have hu0 : ((u 0)⁻¹ : GL (Fin m) ℝ) i j ≠ 0 := fun h0 => by simp [h0] at p2
    have key : 0 < (-1 : ℝ) ^ (i : ℕ) * D i i * ((-1) ^ (j : ℕ) * D j j) *
        (((u 0)⁻¹ : GL (Fin m) ℝ) i j / D j j) ^ 2 := by
      refine lt_of_lt_of_eq (mul_pos p1 p2) ?_
      field_simp
    exact pos_of_mul_pos_left key (sq_nonneg _)
  have hK' : N • K' = ((D * (u 1 * revFrame) : GL (Fin m) ℝ) : RealFlag m) := by
    rw [hN, mul_smul (D * (u 0)⁻¹), mul_smul D, h3, mul_smul (u 0), inv_smul_smul,
      minusFlag_eq]
    rfl
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hs)] at hK
  set C := GeneralLinearGroup.mkOfDetNeZero _ (det_crossMatrix_ne_zero hs)
  change C • W • minusFlag m = N • K' at hK
  rw [hK', minusFlag_eq] at hK
  set b := (D * (u 1 * revFrame))⁻¹ * (C * (W * revFrame))
  have hb : (b : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
    QuotientGroup.eq (a := D * (u 1 * revFrame)) (b := C * (W * revFrame)).1 hK.symm
  have hprod : C * (W * revFrame) = D * (u 1 * revFrame) * b := (mul_inv_cancel_left _ _).symm
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le a) ham
  set z : Fin m := ⟨0, hm⟩
  set κ := (b : Matrix (Fin m) (Fin m) ℝ) z z
  have hle : ∀ i : Fin m, i ≤ z.rev := fun i => Fin.le_def.2 (by
    rw [Fin.val_rev]; simp only [z]; omega)
  have hrow : ∀ i : Fin m,
      (∏ k ∈ Finset.range (i.rev : ℕ), s (k + 1)) * W i.rev z.rev =
        ((-1) ^ (i : ℕ) * D i i) * (u 1 i z.rev * κ) := fun i => by
    have e : ((C * (W * revFrame) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i z =
        ((D * (u 1 * revFrame) * b : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i z := by
      rw [hprod]
    rw [Units.val_mul C, Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => by
      simp [C, crossMatrix, hk]) (by simp), Units.val_mul _ b, Matrix.mul_apply,
      Finset.sum_eq_single z (fun k _ hk => ?_) (by simp), mul_apply_of_isDiag hD,
      mul_revFrame_apply, mul_revFrame_apply] at e
    · simp only [C, GeneralLinearGroup.val_mkOfDetNeZero, crossMatrix, of_apply, if_true] at e
      have hi : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ℝ) ^ (i : ℕ) * e -
        (∏ k ∈ Finset.range (i.rev : ℕ), s (k + 1)) * W i.rev z.rev * hi
    · refine mul_eq_zero_of_right _ (hb ?_)
      rcases lt_or_gt_of_ne hk with h' | h'
      · exact absurd h' (Nat.not_lt_zero _)
      · exact h'
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have e1 := hrow (Fin.rev ⟨n + 1, ham⟩)
  have e0 := hrow (Fin.rev ⟨n, by omega⟩)
  simp only [Fin.rev_rev, Finset.prod_range_succ] at e1 e0
  have hw0 := IsTotallyPositiveUnipotent.apply_pos hW (hle ⟨n, by omega⟩)
  have hw1 := IsTotallyPositiveUnipotent.apply_pos hW (hle ⟨n + 1, ham⟩)
  have hv0 := IsTotallyPositiveUnipotent.apply_pos (hu 1) (hle (Fin.rev ⟨n, by omega⟩))
  have hv1 := IsTotallyPositiveUnipotent.apply_pos (hu 1) (hle (Fin.rev ⟨n + 1, ham⟩))
  have hd := hsign (Fin.rev ⟨n + 1, ham⟩) (Fin.rev ⟨n, by omega⟩)
    (Fin.rev_le_rev.2 (Fin.le_def.2 (by simp)))
  have hp : ∏ k ∈ Finset.range n, s (k + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk =>
    hs _ k.succ_pos (by have := Finset.mem_range.1 hk; omega)
  have hκ : κ ≠ 0 := fun hκ => by
    rw [hκ, mul_zero, mul_zero] at e0
    exact mul_ne_zero hp hw0.ne' e0
  set p := ∏ k ∈ Finset.range n, s (k + 1)
  set W0 := (W : Matrix (Fin m) (Fin m) ℝ) ⟨n, by omega⟩ z.rev
  set W1 := (W : Matrix (Fin m) (Fin m) ℝ) ⟨n + 1, ham⟩ z.rev
  have key : 0 < s (n + 1) * (p ^ 2 * W0 * W1) := by
    rw [show s (n + 1) * (p ^ 2 * W0 * W1) = p * W0 * (p * s (n + 1) * W1) by ring, e0, e1]
    refine lt_of_lt_of_eq (mul_pos (mul_pos hd (mul_pos hv0 hv1)) (mul_self_pos.2 hκ)) ?_
    ring
  exact pos_of_mul_pos_left key (mul_pos (mul_pos (sq_pos_of_ne_zero hp) hw0) hw1).le

/-- **The gluing element of a positive configuration is a positive twist.** -/
theorem exists_eq_twistClass (hm : 0 < m) {F H E G F' H' E' G' : RealFlag m}
    {X X' A : PGL(m, ℝ)} {d d' : Fin m → ℝ}
    (h : IsTriangularClass (projFrame ![F, H, E] * X * (projFrame ![F, H, E])⁻¹) d)
    (hd : Function.Injective d) (hG : X • G = G) (hq : IsPositiveTuple ![F, H, E, G])
    (h' : IsTriangularClass (projFrame ![F', H', E'] * X' * (projFrame ![F', H', E'])⁻¹) d')
    (hd' : Function.Injective d') (hG' : X' • G' = G') (hq' : IsPositiveTuple ![F', H', E', G'])
    (hA : A • F = G') (hA' : A • G = F') (hAH : IsPositiveTuple ![F', H', G', A • H]) :
    ∃ s : ℕ → ℝ, (∀ a, 0 < a → a < m → 0 < s a) ∧
      A = twistClass (projFrame ![F, H, E]) X (projFrame ![F', H', E']) X' s := by
  have aux : ∀ {F H E G : RealFlag m} {X : PGL(m, ℝ)} {d : Fin m → ℝ},
      IsTriangularClass (projFrame ![F, H, E] * X * (projFrame ![F, H, E])⁻¹) d →
      Function.Injective d → X • G = G → IsPositiveTuple ![F, H, E, G] →
      projFrame ![F, H, E] • F = ((1 : GL (Fin m) ℝ) : RealFlag m) ∧
      eigenFrame (projFrame ![F, H, E]) X • G = ((revFrame : GL (Fin m) ℝ) : RealFlag m) ∧
      ∃ R : PGL(m, ℝ), R • F = ((1 : GL (Fin m) ℝ) : RealFlag m) ∧
        R • G = ((revFrame : GL (Fin m) ℝ) : RealFlag m) := by
    intro F H E G X d h hd hG hq
    obtain ⟨g, u, hu, e⟩ := hq
    have h0 : g • F = plusFlag m := by simpa using e 0
    have h3 : g • G = (u 0 * u 1) • minusFlag m := by simpa [List.range_succ] using e 3
    have hpos : IsPositiveTuple ![F, H, E] := ⟨g, u, hu, fun k => by
      fin_cases k
      exacts [e 0, e 1, e 2]⟩
    have hP : projFrame ![F, H, E] • F = _ :=
      (projFrame_smul_first (isGenericTriple_of_isPositiveTuple hpos) hm).1
    have hR0 : ((u 0 * u 1)⁻¹ * g) • F = plusFlag m := by
      rw [mul_smul, h0, inv_smul_eq_iff, mul_smul, (smul_plusFlag_eq_self_iff _).2 (hu 1).2.1,
        (smul_plusFlag_eq_self_iff _).2 (hu 0).2.1]
    have hR1 : ((u 0 * u 1)⁻¹ * g) • G = ((revFrame : GL (Fin m) ℝ) : RealFlag m) := by
      rw [mul_smul, h3, inv_smul_smul, minusFlag_eq]
    exact ⟨hP, eigenFrame_smul_eq_revFrame (R := ProjGenLinGroup.mk ((u 0 * u 1)⁻¹ * g))
      h hd hP hG hR0 hR1, ProjGenLinGroup.mk ((u 0 * u 1)⁻¹ * g), hR0, hR1⟩
  obtain ⟨hP, hT, R, hR, hRG⟩ := aux h hd hG hq
  obtain ⟨hP', hT', R', hR', hRG'⟩ := aux h' hd' hG' hq'
  obtain ⟨hne, he⟩ := eq_twistClass h hd hP hG hR hRG h' hd' hP' hG' hR' hRG' hA hA'
  refine ⟨_, fun a ha ham => ?_, he⟩
  obtain ⟨W, hW, hWH⟩ := exists_eigenFrame_smul hm X hq hT
  obtain ⟨W', hW', hWH'⟩ := exists_eigenFrame_smul hm X' hq' hT'
  refine twist_pos hne hW hW' (eigenFrame_smul X' hP') hWH' hT' hAH ?_ ha ham
  conv_rhs => rw [he, twistClass, mul_smul, mul_smul, smul_inv_smul, hWH]

end GarsideBaxter.HigherTeichmuller
