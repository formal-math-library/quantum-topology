/-
The hat complex of the two by two grid diagram of the unknot retracts on one class.
-/
import Canon.Grid.HatTau
import Canon.Lemmas.Grid.HatTauUnknot
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Module.ZMod

/-!
# The complex `Ĉ` of the two by two diagram of the unknot retracts on one class

For either column `i` the quotient `Ĉ(G)` of `Grid.Diagram.unknotTwo` retracts, over the field
with two elements, on the class of the transposition, which has Maslov grading `0` and level `0`.
The homotopy divides the coefficient of the transposition by the variable of the other column and
moves it to the identity state; it keeps every level and raises the Maslov grading by one.

## Main results

* `GridConcordance.exists_unknotTwo_hat_retraction`: the retraction and its homotopy.
* `GridConcordance.unknotTwo_apply_swap_ne_zero`: a map with a homotopy left inverse does not kill
  the class of the transposition.
-/

namespace GridConcordance

open Grid Grid.Diagram MvPolynomial

/-- The chain group of the complex `Ĉ` of a diagram of two columns, the variable `i` set to
zero. -/
abbrev UnknotTwoHat (i : Fin 2) :=
  (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) ⧸ IsHatTau.varMultiples 2 i

/-- Two distinct columns of a diagram with two columns are `0` and `1` in one of the orders. -/
theorem fin_two_cases : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  decide

/-- Dividing `U^a` by a variable that does not occur in it gives zero. -/
theorem divMonomial_monomial_of_eq_zero {j : Fin 2} {a : Fin 2 →₀ ℕ} (haj : a j = 0) :
    (monomial a (1 : ZMod 2)).divMonomial (Finsupp.single j 1) = 0 := by
  ext m
  simp only [coeff_divMonomial, coeff_monomial, coeff_zero, ite_eq_right_iff]
  intro h
  rw [h] at haj
  simp at haj

/-- The complex `Ĉ` of the two by two diagram of the unknot retracts on the class of the
transposition by a filtered chain homotopy of degree one: the projection `p` kills the boundaries,
the levels below `0` and the Maslov gradings other than `0`, the inclusion `s` lands in a cycle,
and `1 + s ∘ p = ∂ h + h ∂`. -/
theorem exists_unknotTwo_hat_retraction (i : Fin 2) :
    ∃ (p : UnknotTwoHat i →ₗ[ZMod 2] ZMod 2) (s : ZMod 2 →ₗ[ZMod 2] UnknotTwoHat i)
      (h : UnknotTwoHat i →ₗ[ZMod 2] UnknotTwoHat i),
      p (s 1) = 1 ∧
      s 1 = (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) 1) ∧
      (∀ q, p (IsHatTau.differential unknotTwo i q) = 0) ∧
      IsHatTau.differential unknotTwo i (s 1) = 0 ∧
      (∀ q, q + s (p q) = IsHatTau.differential unknotTwo i (h q) +
        h (IsHatTau.differential unknotTwo i q)) ∧
      (∀ (m : ℤ) q, q ∈ IsHatTau.level unknotTwo i m →
        h q ∈ IsHatTau.level unknotTwo i m) ∧
      (∀ (m : ℤ) q, q ∈ IsHatTau.level unknotTwo i m → m < 0 → p q = 0) ∧
      (∀ (d : ℤ) (c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)),
        c ∈ unknotTwo.maslovPiece (ZMod 2) d →
          (d ≠ 0 → p ((IsHatTau.varMultiples 2 i).mkQ c) = 0) ∧
          ∃ c' ∈ unknotTwo.maslovPiece (ZMod 2) (d + 1),
            h ((IsHatTau.varMultiples 2 i).mkQ c) = (IsHatTau.varMultiples 2 i).mkQ c') := by
  classical
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
  set N := IsHatTau.varMultiples 2 i with hNdef
  have hN : ∀ c, c ∈ N ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • e = c := by
    intro c; simp [hNdef, IsHatTau.varMultiples]
  let dv : MvPolynomial (Fin 2) (ZMod 2) →+ MvPolynomial (Fin 2) (ZMod 2) :=
    { toFun := fun p => p.divMonomial (Finsupp.single j 1)
      map_zero' := zero_divMonomial _
      map_add' := fun p q => add_divMonomial p q _ }
  let p0 : (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    AddMonoidHom.toZModLinearMap 2
      ((constantCoeff : MvPolynomial (Fin 2) (ZMod 2) →+* ZMod 2).toAddMonoidHom.comp
        (Finsupp.applyAddHom (Equiv.swap 0 1)))
  let h0 :
      (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[ZMod 2] UnknotTwoHat i :=
    AddMonoidHom.toZModLinearMap 2
      (N.mkQ.toAddMonoidHom.comp ((Finsupp.singleAddHom 1).comp
        (dv.comp (Finsupp.applyAddHom (Equiv.swap 0 1)))))
  have hp0 : ∀ c, p0 c = constantCoeff (c (Equiv.swap 0 1)) := fun _ => rfl
  have hh0 : ∀ c, h0 c = N.mkQ (Finsupp.single 1
      ((c (Equiv.swap 0 1)).divMonomial (Finsupp.single j 1))) := fun _ => rfl
  have hdvX : ∀ q : MvPolynomial (Fin 2) (ZMod 2),
      (X i * q).divMonomial (Finsupp.single j 1) = X i * q.divMonomial (Finsupp.single j 1) := by
    intro q
    ext m
    rw [coeff_divMonomial, coeff_X_mul', coeff_X_mul', coeff_divMonomial]
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne hij, zero_add]
    split_ifs with h
    · congr 1
      ext k
      by_cases hk : k = i
      · subst hk; simp [Finsupp.single_eq_of_ne hij]
      · simp [Finsupp.single_eq_of_ne hk]
    · rfl
  have hpN : ∀ c ∈ N.restrictScalars (ZMod 2), p0 c = 0 := by
    intro c hc
    obtain ⟨e, rfl⟩ := (hN c).1 hc
    simp [hp0]
  have hhN : ∀ c ∈ N.restrictScalars (ZMod 2), h0 c = 0 := by
    intro c hc
    obtain ⟨e, rfl⟩ := (hN c).1 hc
    rw [hh0, Finsupp.smul_apply, smul_eq_mul, hdvX]
    exact (Submodule.Quotient.mk_eq_zero N).2 ((single_mem_iff_X_dvd hN).2 (dvd_mul_right _ _))
  let eQ := (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) N).symm.toLinearMap
  let p := ((N.restrictScalars (ZMod 2)).liftQ p0 hpN).comp eQ
  let h := ((N.restrictScalars (ZMod 2)).liftQ h0 hhN).comp eQ
  have hp : ∀ c, p (N.mkQ c) = p0 c := fun _ => rfl
  have hh : ∀ c, h (N.mkQ c) = h0 c := fun _ => rfl
  let s := LinearMap.toSpanSingleton (ZMod 2) (UnknotTwoHat i)
    (N.mkQ (Finsupp.single (Equiv.swap 0 1) 1))
  have hs : ∀ a, s a = a • N.mkQ (Finsupp.single (Equiv.swap 0 1) 1) := fun _ => rfl
  have hd : ∀ c, IsHatTau.differential unknotTwo i (N.mkQ c) =
      N.mkQ (unknotTwo.differential (ZMod 2) (fun _ => 1) c) := fun _ => rfl
  have hdsplit : ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2),
      c = Finsupp.single 1 (c 1) + Finsupp.single (Equiv.swap 0 1) (c (Equiv.swap 0 1)) := by
    intro c
    ext x
    rcases perm_fin_two x with rfl | rfl <;>
      simp [show (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 by decide]
  have hXX : ∀ q : MvPolynomial (Fin 2) (ZMod 2), (X 0 + X 1) * q = X i * q + X j * q := by
    intro q
    rcases fin_two_cases i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  refine ⟨p, s, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, one_smul, hp, hp0, Finsupp.single_eq_same, map_one]
  · rw [hs, one_smul]
  · intro q
    obtain ⟨c, rfl⟩ := N.mkQ_surjective q
    rw [hd, hp, hp0, unknotTwo_constantCoeff_differential_swap]
  · rw [hs, one_smul, hd, unknotTwo_differential_single_swap, map_zero]
  · intro q
    obtain ⟨c, rfl⟩ := N.mkQ_surjective q
    rw [hh, hh0, hd, hd, hh, hh0, hp, hp0, hs, unknotTwo_differential_apply_swap,
      unknotTwo_differential_single_one, hXX, hXX]
    generalize ha : c 1 = a
    generalize hb : c (Equiv.swap 0 1) = b
    have hXdv : ∀ a : MvPolynomial (Fin 2) (ZMod 2),
        (X i * a + X j * a).divMonomial (Finsupp.single j 1) =
          X i * a.divMonomial (Finsupp.single j 1) + a := by
      intro a
      rw [add_divMonomial, hdvX, X_mul_divMonomial]
    rw [hXdv]
    conv_lhs => rw [hdsplit c, ha, hb]
    obtain ⟨r, hr⟩ : ∃ r, b + X j * b.divMonomial (Finsupp.single j 1) =
        C (constantCoeff b) + X i * r := by
      have : (X i : MvPolynomial (Fin 2) (ZMod 2)) ∣
          b + X j * b.divMonomial (Finsupp.single j 1) - C (constantCoeff b) := by
        rw [X_dvd_iff_modMonomial_eq_zero]
        ext m
        by_cases hm : Finsupp.single i 1 ≤ m
        · rw [coeff_modMonomial_of_le _ hm, coeff_zero]
        rw [coeff_modMonomial_of_not_le _ hm, coeff_zero, coeff_sub, coeff_add, coeff_X_mul',
          coeff_C, constantCoeff_eq]
        have hmi : m i = 0 := by
          by_contra h0
          exact hm (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
        by_cases hmj : m j = 0
        · have : m = 0 := by
            ext k
            rcases ((by decide : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j) i j k hij) with
              rfl | rfl <;> simpa
          subst this
          simp
        · rw [if_pos (Finsupp.mem_support_iff.2 hmj), if_neg (fun h => hmj (by rw [← h]; rfl)),
            coeff_divMonomial, add_tsub_cancel_of_le
              (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmj))]
          simp [CharTwo.add_self_eq_zero]
      obtain ⟨r, hr⟩ := this
      exact ⟨r, by rw [← hr]; ring⟩
    have hCs : constantCoeff b • (Finsupp.single (Equiv.swap (0 : Fin 2) 1)
        (1 : MvPolynomial (Fin 2) (ZMod 2))) =
        Finsupp.single (Equiv.swap 0 1) (C (constantCoeff b)) := by
      rw [Finsupp.smul_single, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [← LinearMap.map_smul_of_tower, hCs, ← map_add N.mkQ, ← map_add N.mkQ]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hN]
    refine ⟨Finsupp.single (Equiv.swap 0 1) (r - b.divMonomial (Finsupp.single j 1)) +
      Finsupp.single 1 (- a.divMonomial (Finsupp.single j 1)), ?_⟩
    ext x : 1
    rcases perm_fin_two x with rfl | rfl <;>
      simp [show (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 by decide]
    have h20 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := CharTwo.two_eq_zero
    linear_combination -hr + (X j * b.divMonomial (Finsupp.single j 1) -
      C (constantCoeff b)) * h20
  · intro m q hq
    have hle : (IsHatTau.level unknotTwo i m).restrictScalars (ZMod 2) ≤
        ((IsHatTau.level unknotTwo i m).restrictScalars (ZMod 2)).comap h := by
      rw [show (IsHatTau.level unknotTwo i m).restrictScalars (ZMod 2) = _ from
        unknotTwo.map_mkQ_alexanderFiltration_restrictScalars_eq_span hN m]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, a, hai, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hh, hh0]
      rcases perm_fin_two x with rfl | rfl
      · simp
      · rw [Finsupp.single_eq_same]
        by_cases haj : a j = 0
        · rw [divMonomial_monomial_of_eq_zero haj]
          simp
        · refine Submodule.subset_span ⟨1, a - Finsupp.single j 1, ?_, fun comp => ?_, ?_⟩
          · simp [hai]
          · have h1 := ha comp
            rw [unknotTwo_columns, Fin.sum_univ_two, unknotTwo_alexander_swap] at h1
            rw [unknotTwo_columns, Fin.sum_univ_two, unknotTwo_alexander_one]
            rcases fin_two_cases i j hij with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [hai, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hij, zero_tsub, Nat.cast_zero, zero_add, add_zero,
                Nat.cast_pred (Nat.pos_of_ne_zero haj)] at h1 ⊢
              linarith
          · have : (monomial a (1 : ZMod 2)).divMonomial (Finsupp.single j 1) =
                monomial (a - Finsupp.single j 1) 1 := by
              ext m
              simp only [coeff_divMonomial, coeff_monomial]
              congr 1
              have : Finsupp.single j 1 ≤ a :=
                Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 haj)
              rw [eq_iff_iff]
              constructor
              · intro h; rw [h, add_tsub_cancel_left]
              · intro h; rw [← h, add_tsub_cancel_of_le this]
            rw [this]
    exact hle hq
  · intro m q hq hm
    have hle : (IsHatTau.level unknotTwo i m).restrictScalars (ZMod 2) ≤ LinearMap.ker p := by
      rw [show (IsHatTau.level unknotTwo i m).restrictScalars (ZMod 2) = _ from
        unknotTwo.map_mkQ_alexanderFiltration_restrictScalars_eq_span hN m]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, a, hai, ha, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hp, hp0]
      rcases perm_fin_two x with rfl | rfl
      · simp
      · rw [Finsupp.single_eq_same, constantCoeff_monomial, if_neg]
        rintro rfl
        have h1 := ha (unknotTwo.comp 0)
        rw [unknotTwo_alexander_swap] at h1
        simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
          sub_zero] at h1
        have : (0 : ℤ) ≤ m := by exact_mod_cast h1
        omega
    exact LinearMap.mem_ker.1 (hle hq)
  · intro d c hc
    induction hc using Submodule.span_induction with
    | zero => exact ⟨fun _ => by simp, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, x', hx', hx''⟩ := hx
      obtain ⟨hy1, y', hy', hy''⟩ := hy
      exact ⟨fun hd => by rw [map_add, map_add, hx1 hd, hy1 hd, add_zero], x' + y',
        add_mem hx' hy', by rw [map_add, map_add, hx'', hy'', map_add]⟩
    | smul a x _ hx =>
      obtain ⟨hx1, x', hx', hx''⟩ := hx
      exact ⟨fun hd => by rw [LinearMap.map_smul_of_tower, map_smul, hx1 hd, smul_zero], a • x',
        Submodule.smul_mem _ a hx', by
          rw [LinearMap.map_smul_of_tower, map_smul, hx'', LinearMap.map_smul_of_tower]⟩
    | mem c hc =>
      obtain ⟨x, a, had, rfl⟩ := hc
      rw [hp, hp0, hh, hh0]
      rcases perm_fin_two x with rfl | rfl
      · exact ⟨fun _ => by simp, 0, zero_mem _, by simp⟩
      · rw [Finsupp.single_eq_same]
        constructor
        · intro hd
          rw [constantCoeff_monomial, if_neg]
          rintro rfl
          rw [unknotTwo_maslov_swap] at had
          simp at had
          omega
        · refine ⟨Finsupp.single 1 ((monomial a (1 : ZMod 2)).divMonomial (Finsupp.single j 1)),
            ?_, rfl⟩
          by_cases haj : a j = 0
          · rw [divMonomial_monomial_of_eq_zero haj]
            simp
          · obtain ⟨b, rfl⟩ : ∃ b, a = Finsupp.single j 1 + b := ⟨a - Finsupp.single j 1,
              (add_tsub_cancel_of_le
                (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 haj))).symm⟩
            refine Submodule.subset_span ⟨1, b, ?_, ?_⟩
            · rw [unknotTwo_maslov_one]
              rw [unknotTwo_maslov_swap, Fin.sum_univ_two] at had
              rw [Fin.sum_univ_two]
              rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl <;>
                simp at had ⊢ <;> omega
            · rw [show (monomial (Finsupp.single j 1 + b) (1 : ZMod 2)).divMonomial
                (Finsupp.single j 1) = monomial b 1 by
                ext m; simp [coeff_divMonomial, coeff_monomial]]

/-- A linear map out of the complex `Ĉ` of the two by two diagram of the unknot that has a left
inverse up to chain homotopy does not kill the class of the transposition. -/
theorem unknotTwo_apply_swap_ne_zero {i : Fin 2} {B : Type*} [AddCommGroup B]
    [Module (ZMod 2) B] (f : UnknotTwoHat i →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] UnknotTwoHat i)
    (k : UnknotTwoHat i →ₗ[ZMod 2] UnknotTwoHat i)
    (hgf : (IsHatTau.differential unknotTwo i).restrictScalars (ZMod 2) ∘ₗ k +
        k ∘ₗ (IsHatTau.differential unknotTwo i).restrictScalars (ZMod 2) =
      g ∘ₗ f - LinearMap.id) :
    f ((IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) 1)) ≠ 0 := by
  intro h0
  obtain ⟨p, s, h, hps, hs, hpd, hds, -⟩ := exists_unknotTwo_hat_retraction i
  rw [← hs] at h0
  have h1 := LinearMap.congr_fun hgf (s 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    h0, map_zero, zero_sub, LinearMap.coe_restrictScalars, hds, add_zero] at h1
  have h2 := congrArg p h1
  rw [hpd, map_neg, hps] at h2
  exact absurd h2.symm (by decide)

end GridConcordance
