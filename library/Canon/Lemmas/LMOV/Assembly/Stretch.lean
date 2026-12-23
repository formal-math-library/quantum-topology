/-
The Adams operations on series in the power sums of several families.
-/
import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Canon.Lemmas.LMOV.Assembly.PlethysmCongruence
import Canon.Lemmas.LMOV.Assembly.PrimeRing
import Canon.Lemmas.LMOV.Assembly.SchurIntegral
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The Adams operations on series in power sums

The operation `ψ_d` sends `p_m` to `p_(d m)` and `a`, `q` to their powers `d`.  It keeps the
integrality of series in the basis of Schur functions, and at a prime `l` it is the power `l`
modulo `l` over the valuation ring at `l`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset MvPolynomial Homfly SymmetricFunction

namespace LMOV.Assembly

variable {k : ℕ}

instance (d : ℕ+) : Filter.TendstoCofinite (scalePart (k := k) d) :=
  Filter.TendstoCofinite.embedding ⟨_, scalePart_injective d.pos⟩

/-- The operation `ψ_d` on polynomials. -/
def stretchPoly (d : ℕ) :
    MvPolynomial (Fin k × ℕ) AQField →+* MvPolynomial (Fin k × ℕ) AQField :=
  (rename (scalePart d)).toRingHom.comp (MvPolynomial.map (AQField.adams d))

/-- The operation `ψ_d` on series. -/
def stretchSeries (d : ℕ+) :
    MvPowerSeries (Fin k × ℕ) AQField →+* MvPowerSeries (Fin k × ℕ) AQField :=
  (MvPowerSeries.rename (scalePart d)).toRingHom.comp (MvPowerSeries.map (AQField.adams d))

/-- The two operations agree on polynomials. -/
theorem stretchSeries_coe (d : ℕ+) (p : MvPolynomial (Fin k × ℕ) AQField) :
    stretchSeries d (p : MvPowerSeries (Fin k × ℕ) AQField) =
      (stretchPoly d p : MvPolynomial _ _) := by
  rw [stretchSeries, stretchPoly, RingHom.comp_apply, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← MvPowerSeries.rename_coe]
  congr 1

/-- The coefficients of `ψ_d` are those at the monomials with the parts divided by `d`. -/
theorem coeff_stretchSeries (d : ℕ+) (G : MvPowerSeries (Fin k × ℕ) AQField)
    (n : Fin k × ℕ →₀ ℕ) :
    MvPowerSeries.coeff n (stretchSeries d G) = if (d : ℕ) ∣ partsGcd n then
      AQField.adams d (MvPowerSeries.coeff (divideParts d n) G) else 0 := by
  simp only [stretchSeries, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs with h
  · conv_lhs => rw [← mapDomain_scalePart_divideParts h]
    have e := MvPowerSeries.coeff_embDomain_rename (e := ⟨_, scalePart_injective d.pos⟩)
      (MvPowerSeries.map (AQField.adams d) G) (divideParts d n)
    rw [Finsupp.embDomain_eq_mapDomain] at e
    exact e.trans (MvPowerSeries.coeff_map _ _ _)
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
    rintro ⟨m, hm⟩
    exact h (hm ▸ partsGcd_mapDomain_scalePart d.pos m ▸ dvd_mul_right _ _)

/-- The degree in a family as a weight. -/
theorem familyDegree_eq_weight (n : Fin k × ℕ →₀ ℕ) (i : Fin k) :
    familyDegree n i =
      Finsupp.weight (fun p : Fin k × ℕ => if p.1 = i then p.2 + 1 else 0) n := by
  rw [familyDegree, Finsupp.weight_apply, Finsupp.weight_apply,
    ← Finsupp.sum_curry_index n
      (fun a b c => c • (fun p : Fin k × ℕ => if p.1 = i then p.2 + 1 else 0) (a, b))]
  rw [Finsupp.sum_fintype n.curry _ (by simp), sum_eq_single i]
  · simp [partWeight]
  · intro j _ hj
    simp [hj]
  · simp

/-- The degrees after multiplying the parts. -/
theorem familyDegree_mapDomain_scalePart {d : ℕ} (hd : 0 < d) (m : Fin k × ℕ →₀ ℕ) (i : Fin k) :
    familyDegree (m.mapDomain (scalePart d)) i = d * familyDegree m i := by
  rw [familyDegree_eq_weight, familyDegree_eq_weight, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (scalePart_injective hd), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  simp only [smul_eq_mul, scalePart_snd_add_one hd]
  by_cases h : p.1 = i <;> simp [scalePart, h, mul_left_comm]

/-- Agreement of two series up to given degrees in the families. -/
def AgreeUpTo (N : Fin k → ℕ) (G G' : MvPowerSeries (Fin k × ℕ) AQField) : Prop :=
  ∀ n, (∀ i, familyDegree n i ≤ N i) → MvPowerSeries.coeff n G = MvPowerSeries.coeff n G'

/-- Agreement is compatible with products. -/
theorem AgreeUpTo.mul {N : Fin k → ℕ} {G G' H H' : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : AgreeUpTo N G G') (hH : AgreeUpTo N H H') : AgreeUpTo N (G * H) (G' * H') := by
  classical
  intro n hn
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have h : ∀ i, familyDegree x.1 i ≤ N i ∧ familyDegree x.2 i ≤ N i := fun i => by
    have e := hn i
    rw [← HasAntidiagonal.mem_antidiagonal.1 hx, familyDegree_add, Pi.add_apply] at e
    omega
  rw [hG _ fun i => (h i).1, hH _ fun i => (h i).2]

/-- Agreement is compatible with powers. -/
theorem AgreeUpTo.pow {N : Fin k → ℕ} {G G' : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : AgreeUpTo N G G') (e : ℕ) : AgreeUpTo N (G ^ e) (G' ^ e) := by
  induction e with
  | zero => exact fun n _ => by simp
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hG

/-- Agreement is compatible with `ψ_d`. -/
theorem AgreeUpTo.stretch {N : Fin k → ℕ} {G G' : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : AgreeUpTo N G G') (d : ℕ+) : AgreeUpTo N (stretchSeries d G) (stretchSeries d G') := by
  intro n hn
  rw [coeff_stretchSeries, coeff_stretchSeries]
  split_ifs with h
  · rw [hG _ fun i => ?_]
    have := hn i
    rw [← mapDomain_scalePart_divideParts h, familyDegree_mapDomain_scalePart d.pos] at this
    exact (Nat.le_mul_of_pos_left _ d.pos).trans this
  · rfl

/-- Series that agree up to the sizes of a tuple have the same coordinate there. -/
theorem AgreeUpTo.schurCoord_eq {A : Fin k → YoungDiagram}
    {G G' : MvPowerSeries (Fin k × ℕ) AQField} (h : AgreeUpTo (fun i => (A i).card) G G') :
    schurCoord G A = schurCoord G' A :=
  sum_congr rfl fun n hn => by rw [h n fun i => (congrFun (mem_monomialsOfSize.1 hn) i).le]

/-- A series agrees with its truncation. -/
theorem agreeUpTo_truncation (G : MvPowerSeries (Fin k × ℕ) AQField) (N : Fin k → ℕ) :
    AgreeUpTo N G (truncation G N : MvPolynomial _ _) :=
  fun n hn => by rw [MvPolynomial.coeff_coe, coeff_truncation G hn]

/-- The change of coefficients of a power sum. -/
theorem map_powerSum_intCast (j : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (powerSum ℤ j) = powerSum ℚ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [powerSum]
    | succ j =>
      have hc : ∀ a : ℤ, MvPolynomial.map (Int.castRingHom ℚ) (complete ℤ a) = complete ℚ a :=
        fun a => by unfold complete; split_ifs <;> simp
      rw [powerSum, powerSum, map_sub, map_mul, map_natCast, hc, map_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [map_mul, hc, ih _ (by omega)])

/-- The power sums of a family. -/
theorem familyHom_powerSum (e : ℕ) (i : Fin k) (j : ℕ) :
    familyHom e i (powerSum ℤ (j + 1)) = X (i, e * (j + 1) - 1) := by
  rw [familyHom, RingHom.comp_apply, map_powerSum_intCast]
  exact specializePowerSum_apply_powerSum _ j

/-- The complete functions of a family under `ψ_d`. -/
theorem familyHom_plethysm {d : ℕ} (hd : 0 < d) {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm d ψ) (i : Fin k) (x : MvPolynomial ℕ ℤ) :
    familyHom 1 i (ψ x) = familyHom d i x := by
  have key : ∀ j : ℕ, familyHom 1 i (ψ (complete ℤ (j : ℤ))) =
      familyHom d i (complete ℤ (j : ℤ)) := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simp only [SymmetricFunction.complete_zero, map_one]
      | succ j =>
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero :
          ((j + 1 : ℕ) : MvPolynomial (Fin k × ℕ) AQField) ≠ 0) ?_
        have h1 := congrArg (familyHom (k := k) 1 i) (hψ.succ_mul j)
        have h2 := congrArg (familyHom (k := k) d i) (succ_mul_complete ℤ j)
        rw [map_mul, map_natCast, map_sum] at h1 h2
        rw [h1, h2]
        refine sum_congr rfl fun t _ => ?_
        rw [map_mul, map_mul, ih (j - t) (by omega), familyHom_powerSum]
        obtain ⟨e, he⟩ : ∃ e, d * (t + 1) = e + 1 :=
          ⟨d * (t + 1) - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
        rw [he, familyHom_powerSum, one_mul]
  refine DFunLike.congr_fun (ringHom_ext' (f := (familyHom 1 i).comp ψ) (g := familyHom d i)
    (RingHom.ext_int _ _) fun j => ?_) x
  rw [RingHom.comp_apply, ← complete_succ]
  exact key (j + 1)

/-- The operation `ψ_d` on products of Schur functions. -/
theorem stretchPoly_schurProduct (d : ℕ) (A : Fin k → YoungDiagram) :
    stretchPoly d (schurProduct 1 A) = schurProduct d A := by
  rw [schurProduct_eq_rename (d := d), stretchPoly, RingHom.comp_apply]
  refine congrArg (rename (scalePart d)) ?_
  ext m
  rw [coeff_map, coeff_schurProduct_one, eq_ratCast, map_ratCast]

/-- A Schur function of one family as a product of Schur functions. -/
theorem familyHom_schur (d : ℕ) (i : Fin k) (ν : YoungDiagram) :
    familyHom d i (schur ℤ ν) =
      schurProduct d (Function.update (fun _ : Fin k => (⊥ : YoungDiagram)) i ν) := by
  classical
  rw [schurProduct_eq_prod_familyHom, prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj, schur, Matrix.det_eq_one_of_card_eq_zero, map_one]
    rw [Fintype.card_fin]
    by_contra hne
    exact YoungDiagram.notMem_bot _
      (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  · simp

/-- The operation `ψ_d` on the functions of one family. -/
theorem stretchPoly_familyHom (d : ℕ) (i : Fin k) (x : MvPolynomial ℕ ℤ) :
    stretchPoly d (familyHom 1 i x) = familyHom d i x := by
  rw [← (schurBasis ℤ).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, map_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, schurBasis_apply, familyHom_schur, familyHom_schur,
    stretchPoly_schurProduct]

variable (O : Subring AQField)

/-- The integral functions of one family are in the ring. -/
theorem familyHom_mem_schurPolys (i : Fin k) (x : MvPolynomial ℕ ℤ) :
    familyHom 1 i x ∈ schurPolys O := by
  rw [← (schurBasis ℤ).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine sum_mem fun ν _ => ?_
  rw [map_zsmul, schurBasis_apply, familyHom_schur]
  refine zsmul_mem ?_ _
  exact Subring.subset_closure (Or.inr ⟨_, rfl⟩)

/-- The ring is stable under `ψ_d`. -/
theorem stretchPoly_mem_schurPolys {d : ℕ} (hd : 0 < d) (hO : ∀ c ∈ O, AQField.adams d c ∈ O)
    {p : MvPolynomial (Fin k × ℕ) AQField} (hp : p ∈ schurPolys O) :
    stretchPoly d p ∈ schurPolys O := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨A, rfl⟩
    · exact Subring.subset_closure (Or.inl ⟨_, hO c hc, by simp [stretchPoly]⟩)
    · obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hd
      rw [stretchPoly_schurProduct, schurProduct_eq_prod_familyHom]
      exact prod_mem fun i _ => familyHom_plethysm hd hψ i _ ▸ familyHom_mem_schurPolys O i _
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The truncations of integral series are integral. -/
theorem truncation_mem_schurPolys {G : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : G ∈ integralSeries O) (N : Fin k → ℕ) : truncation G N ∈ schurPolys O :=
  sum_mem fun _ _ => sum_mem fun B _ => mul_mem
    (Subring.subset_closure (Or.inl ⟨_, hG B, rfl⟩)) (Subring.subset_closure (Or.inr ⟨B, rfl⟩))

/-- Integrality is kept by `ψ_d`. -/
theorem stretchSeries_mem (d : ℕ+) (hO : ∀ c ∈ O, AQField.adams d c ∈ O)
    {G : MvPowerSeries (Fin k × ℕ) AQField} (hG : G ∈ integralSeries O) :
    stretchSeries d G ∈ integralSeries O := fun A => by
  rw [((agreeUpTo_truncation G fun i => (A i).card).stretch d).schurCoord_eq, stretchSeries_coe]
  exact schurCoord_mem_of_mem_schurPolys O
    (stretchPoly_mem_schurPolys O d.pos hO (truncation_mem_schurPolys O hG _)) A

variable (l : ℕ) [hl : Fact l.Prime]

/-- A prime as a positive natural number. -/
def primePNat : ℕ+ := ⟨l, hl.out.pos⟩

/-- The value of `primePNat`. -/
theorem coe_primePNat : (primePNat l : ℕ) = l := rfl

/-- The power `l` is additive modulo `l` in a subring. -/
theorem exists_add_pow_eq {R : Type*} [CommRing R] {S : Subring R} {x y : R} (hx : x ∈ S)
    (hy : y ∈ S) : ∃ u ∈ S, (x + y) ^ l = x ^ l + y ^ l + (l : R) * u := by
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hl.out (⟨x, hx⟩ : S) ⟨y, hy⟩
  refine ⟨x * y * u, mul_mem (mul_mem hx hy) u.2, ?_⟩
  have e := congrArg Subtype.val hu
  push_cast at e
  rw [e]
  ring

/-- An element of the ring whose image under `ψ_l` is its power `l` modulo `l`. -/
def IsStretchPow (p : MvPolynomial (Fin k × ℕ) AQField) : Prop :=
  p ∈ schurPolys (primeRing l) ∧ ∃ r ∈ schurPolys (primeRing l),
    stretchPoly l p = p ^ l + (l : MvPolynomial (Fin k × ℕ) AQField) * r

/-- These elements are closed under products. -/
theorem IsStretchPow.mul {x y : MvPolynomial (Fin k × ℕ) AQField} (hx : IsStretchPow l x)
    (hy : IsStretchPow l y) : IsStretchPow l (x * y) := by
  obtain ⟨hx, r, hr, e⟩ := hx
  obtain ⟨hy, s, hs, f⟩ := hy
  exact ⟨mul_mem hx hy, x ^ l * s + r * y ^ l + (l : MvPolynomial (Fin k × ℕ) AQField) * r * s,
    add_mem (add_mem (mul_mem (pow_mem hx l) hs) (mul_mem hr (pow_mem hy l)))
      (mul_mem (mul_mem (natCast_mem _ l) hr) hs), by rw [map_mul, e, f]; ring⟩

/-- The constants. -/
theorem isStretchPow_C {c : AQField} (hc : c ∈ primeRing l) :
    IsStretchPow (k := k) l (C c) := by
  obtain ⟨y, hy, e⟩ := exists_adams_sub_pow l hc
  refine ⟨Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩),
    C y, Subring.subset_closure (Or.inl ⟨y, hy, rfl⟩), ?_⟩
  have h : stretchPoly (k := k) l (C c) = C (AQField.adams l c) := by simp [stretchPoly]
  rw [h, eq_add_of_sub_eq e, map_add, map_mul, map_pow, map_natCast, add_comm]

/-- The products of Schur functions. -/
theorem isStretchPow_schurProduct (A : Fin k → YoungDiagram) :
    IsStretchPow l (schurProduct 1 A) := by
  classical
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hl.out.pos
  rw [schurProduct_eq_prod_familyHom]
  refine prod_induction _ _ (fun x y => IsStretchPow.mul l)
    ⟨one_mem _, 0, zero_mem _, by simp⟩ fun i _ => ?_
  obtain ⟨c, hc⟩ := C_dvd_plethysm_sub_pow hψ (schur ℤ (A i))
  refine ⟨familyHom_mem_schurPolys _ i _, familyHom 1 i c, familyHom_mem_schurPolys _ i c, ?_⟩
  rw [stretchPoly_familyHom, ← familyHom_plethysm hl.out.pos hψ, eq_add_of_sub_eq hc, map_add,
    map_mul, map_pow, add_comm]
  simp

/-- At a prime `ψ_l` is the power `l` modulo `l` on the polynomials. -/
theorem isStretchPow_of_mem {p : MvPolynomial (Fin k × ℕ) AQField}
    (hp : p ∈ schurPolys (primeRing l)) : IsStretchPow l p := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨A, rfl⟩
    · exact isStretchPow_C l hc
    · exact isStretchPow_schurProduct l A
  | zero => exact ⟨zero_mem _, 0, zero_mem _, by simp [hl.out.ne_zero]⟩
  | one => exact ⟨one_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx, r, hr, e⟩ := hx
    obtain ⟨hy, s, hs, f⟩ := hy
    obtain ⟨u, hu, hu'⟩ := exists_add_pow_eq l hx hy
    exact ⟨add_mem hx hy, r + s - u, sub_mem (add_mem hr hs) hu,
      by rw [map_add, e, f, hu']; ring⟩
  | neg x _ hx =>
    have h := (isStretchPow_C (k := k) l (neg_mem (one_mem _))).mul l hx
    convert h using 1
    rw [map_neg, map_one]
    ring
  | mul x y _ _ hx hy => exact hx.mul l hy

/-- The series that are `l` times an integral series lie in their span. -/
theorem exists_stretchSeries_sub_pow {G : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : G ∈ integralSeries (primeRing l)) :
    ∃ Y ∈ integralSeries (primeRing l),
      G ^ l - stretchSeries (primePNat l) G =
        (l : MvPowerSeries (Fin k × ℕ) AQField) * Y := by
  have hl0 : (l : AQField) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  refine ⟨MvPowerSeries.C (l : AQField)⁻¹ * (G ^ l - stretchSeries (primePNat l) G),
    fun A => ?_, ?_⟩
  · obtain ⟨-, r, hr, e⟩ := isStretchPow_of_mem l
      (truncation_mem_schurPolys _ hG fun i => (A i).card)
    have hT := agreeUpTo_truncation G fun i => (A i).card
    have h : AgreeUpTo (fun i => (A i).card)
        (MvPowerSeries.C (l : AQField)⁻¹ * (G ^ l - stretchSeries (primePNat l) G))
        ((-r : MvPolynomial (Fin k × ℕ) AQField) : MvPowerSeries (Fin k × ℕ) AQField) := by
      intro n hn
      rw [MvPowerSeries.coeff_C_mul, map_sub, (hT.pow l) n hn, (hT.stretch _) n hn,
        stretchSeries_coe, coe_primePNat, e, ← MvPolynomial.coe_pow]
      simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_add, MvPolynomial.coeff_neg]
      rw [← map_natCast (C : AQField →+* MvPolynomial (Fin k × ℕ) AQField), coeff_C_mul]
      field_simp
      ring
    rw [h.schurCoord_eq]
    exact schurCoord_mem_of_mem_schurPolys _ (neg_mem hr) A
  · rw [← map_natCast (MvPowerSeries.C (σ := Fin k × ℕ) (R := AQField)), ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hl0, map_one, one_mul]

end LMOV.Assembly
