/-
The functions of the free energy lie in the valuation rings at the primes.
-/
import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Canon.Lemmas.LMOV.Assembly.Stretch
import Canon.Lemmas.QuiverSeries.PlethysticExp

/-!
# The logarithm at a prime

For a prime `l` put `H = G - ψ_l G / l` for the logarithm `G` of the generating series `Z`.  Then
`l H` is the logarithm of `Z ^ l / ψ_l Z`, which is one plus `l` times an integral series, so `H`
is integral.  The coefficient of `H` at a monomial is the sum of `ψ_d f / d` over the `d` prime to
`l`, so the functions `f` are integral by induction on the sizes.

## Main result

* `LMOV.Assembly.freeEnergy_mem_primeRing`: if all `W_A` lie in the valuation ring at `l`, then
  so do all `f_A`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset Homfly SymmetricFunction QuiverSeries

namespace LMOV.Assembly

variable {k : ℕ}

/-- The coordinates of a generating series are its functions. -/
theorem schurCoord_partitionFunction (W : (Fin k → YoungDiagram) → AQField)
    (A : Fin k → YoungDiagram) : schurCoord (partitionFunction W) A = W A :=
  (eq_sum_tupleExpansion W A).symm

/-- The gcd of the parts of the empty monomial. -/
theorem partsGcd_zero : partsGcd (0 : Fin k × ℕ →₀ ℕ) = 0 := by
  simp [partsGcd]

/-- The constant term is moved by the operation on `a` and `q` alone. -/
theorem constantCoeff_stretchSeries (d : ℕ+) (G : MvPowerSeries (Fin k × ℕ) AQField) :
    MvPowerSeries.constantCoeff (stretchSeries d G) =
      AQField.adams d (MvPowerSeries.constantCoeff G) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stretchSeries, partsGcd_zero,
    if_pos (dvd_zero _), divideParts, Finsupp.mapDomain_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The Euler operator commutes with `ψ_d`. -/
theorem euler_stretchSeries (d : ℕ+) (G : MvPowerSeries (Fin k × ℕ) AQField) :
    euler (stretchSeries d G) = stretchSeries d (euler G) := by
  ext n
  rw [coeff_euler, coeff_stretchSeries, coeff_stretchSeries]
  split_ifs with h
  · rw [coeff_euler, map_mul, map_natCast]
    congr 2
    rw [divideParts, Finsupp.degree_mapDomain]
  · rw [mul_zero]

/-- The series `∑ cⁱ Xⁱ` at a series is the inverse of one minus `c` times the series. -/
theorem subst_geometric_mul {σ K : Type*} [CommRing K] {Y : MvPowerSeries σ K}
    (hY : MvPowerSeries.constantCoeff Y = 0) (c : K) :
    (PowerSeries.mk fun d => c ^ d).subst Y * (1 - MvPowerSeries.C c * Y) = 1 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hY
  have e : (PowerSeries.mk fun d => c ^ d) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
    ext (_ | d)
    · simp
    · rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        if_neg d.succ_ne_zero, pow_succ, sub_self]
  have := congrArg (PowerSeries.substAlgHom (S := K) hs) e
  rw [map_mul, map_sub, map_mul, map_one, PowerSeries.substAlgHom_X] at this
  rwa [PowerSeries.coe_substAlgHom, show PowerSeries.C c = algebraMap K (PowerSeries K) c from rfl,
    ← PowerSeries.coe_substAlgHom hs, AlgHom.commutes, PowerSeries.coe_substAlgHom,
    MvPowerSeries.algebraMap_apply] at this

variable (l : ℕ) [hl : Fact l.Prime]

/-- The coefficients of `log (1 + l X) / l` lie in the ring at `l`. -/
theorem neg_pow_div_succ_mem (d : ℕ) :
    (-(l : AQField)) ^ d / (d + 1 : ℕ) ∈ primeRing l := by
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd d.succ_ne_zero l hl.out.ne_one
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero l)
  have hv : v ≤ d := by
    have h1 : v < l ^ v := Nat.lt_pow_self hl.out.one_lt
    have h2 : l ^ v ≤ l ^ v * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
    omega
  have key : (-(l : AQField)) ^ d / (d + 1 : ℕ) =
      (-1) ^ d * (l : AQField) ^ (d - v) * (m : AQField)⁻¹ := by
    rw [show d + 1 = l ^ v * m from e, Nat.cast_mul, Nat.cast_pow, neg_pow, div_eq_mul_inv,
      mul_inv, ← pow_sub_mul_pow (l : AQField) hv]
    have : (l : AQField) ^ v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
    field_simp
  rw [key]
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) d) (pow_mem (natCast_mem _ l) _))
    (inv_natCast_mem l hm)

/-- For the logarithm `G` of an integral series with constant term one the series
`G - ψ_l G / l` is integral. -/
theorem sub_stretchSeries_mem {G : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : MvPowerSeries.constantCoeff G = 0)
    (hZ : (PowerSeries.exp AQField).subst G ∈ integralSeries (primeRing l)) :
    G - MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) G ∈
      integralSeries (primeRing l) := by
  classical
  set Z := (PowerSeries.exp AQField).subst G
  have hl0 : (l : AQField) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  have hC : (l : MvPowerSeries (Fin k × ℕ) AQField) * MvPowerSeries.C (l : AQField)⁻¹ = 1 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin k × ℕ) (R := AQField)), ← map_mul,
      mul_inv_cancel₀ hl0, map_one]
  have hZ0 : MvPowerSeries.constantCoeff Z = 1 := constantCoeff_exp_subst hG
  have hψ0 : MvPowerSeries.constantCoeff (stretchSeries (primePNat l) Z) = 1 := by
    rw [constantCoeff_stretchSeries, hZ0, map_one]
  have hψZ : stretchSeries (primePNat l) Z ∈ integralSeries (primeRing l) :=
    stretchSeries_mem _ _ (fun c hc => adams_mem l (primePNat l).ne_zero hc) hZ
  set P := (PowerSeries.mk fun d => (-1 : AQField) ^ d).subst (stretchSeries (primePNat l) Z - 1)
  have hP : P * stretchSeries (primePNat l) Z = 1 := by
    have h := subst_geometric_mul (c := (-1 : AQField)) (Y := stretchSeries (primePNat l) Z - 1)
      (by simp [hψ0])
    rw [map_neg, map_one, neg_one_mul, sub_neg_eq_add, add_sub_cancel] at h
    exact h
  have hPmem : P ∈ integralSeries (primeRing l) := subst_mem_integralSeries _
    (fun d => by simpa using pow_mem (neg_mem (one_mem (primeRing l))) d)
    (sub_mem hψZ (one_mem _)) (by simp [hψ0])
  obtain ⟨Y₀, hY₀, eY⟩ := exists_stretchSeries_sub_pow l hZ
  have hY0 : MvPowerSeries.constantCoeff Y₀ = 0 := by
    have h := congrArg MvPowerSeries.constantCoeff eY
    rw [map_sub, map_pow, hZ0, hψ0, one_pow, sub_self, map_mul, map_natCast] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hl0
  obtain ⟨Y, hYmem, hYc, hU⟩ : ∃ Y ∈ integralSeries (primeRing l),
      MvPowerSeries.constantCoeff Y = 0 ∧
        (1 + (l : MvPowerSeries (Fin k × ℕ) AQField) * Y) * stretchSeries (primePNat l) Z =
          Z ^ l :=
    ⟨Y₀ * P, mul_mem hY₀ hPmem, by simp [hY0], by
      linear_combination (l : MvPowerSeries (Fin k × ℕ) AQField) * Y₀ * hP - eY⟩
  have eZ : euler Z = Z * euler G := by rw [euler_subst hG, PowerSeries.derivative_exp]
  set H := G - MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) G
  have eH : euler H =
      euler G - MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) (euler G) := by
    rw [map_sub, euler_mul, euler_C, zero_mul, zero_add, euler_stretchSeries]
  have eU : euler Y = (1 + (l : MvPowerSeries (Fin k × ℕ) AQField) * Y) * euler H := by
    have h := congrArg euler hU
    obtain ⟨j, hj⟩ : ∃ j, l = j + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_pos hl.out.pos).symm⟩
    have hpow : euler (Z ^ l) = (l : MvPowerSeries (Fin k × ℕ) AQField) * (Z ^ l * euler G) := by
      subst hj
      rw [euler_pow, eZ, pow_succ]
      ring
    have hl' : euler (l : MvPowerSeries (Fin k × ℕ) AQField) = 0 := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin k × ℕ) (R := AQField)), euler_C]
    rw [euler_mul, map_add, euler_one, zero_add, euler_mul, hl', zero_mul, zero_add,
      euler_stretchSeries, eZ, map_mul (stretchSeries (primePNat l)), hpow, ← hU] at h
    rw [eH]
    linear_combination (MvPowerSeries.C (l : AQField)⁻¹ * P) * h +
      (-euler Y + (1 + (l : MvPowerSeries (Fin k × ℕ) AQField) * Y) *
        (euler G - MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) (euler G))) * hP +
      (P * stretchSeries (primePNat l) Z * (-euler Y +
        (1 + (l : MvPowerSeries (Fin k × ℕ) AQField) * Y) * euler G)) * hC
  set g : PowerSeries AQField :=
    PowerSeries.mk fun d => if d = 0 then 0 else (-(l : AQField)) ^ (d - 1) / (d : AQField)
  have hg : PowerSeries.derivative AQField g = PowerSeries.mk fun d => (-(l : AQField)) ^ d := by
    ext d
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      if_neg d.succ_ne_zero, Nat.cast_add_one, Nat.add_sub_cancel,
      div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero d)]
  have eg : euler (g.subst Y) = euler H := by
    have h := subst_geometric_mul (c := -(l : AQField)) hYc
    rw [map_neg, neg_mul, sub_neg_eq_add, map_natCast] at h
    rw [euler_subst hYc, hg, eU, ← mul_assoc, h, one_mul]
  have hmem : g.subst Y ∈ integralSeries (primeRing l) := by
    refine subst_mem_integralSeries _ (fun d => ?_) hYmem hYc
    rw [PowerSeries.coeff_mk]
    rcases d with - | d
    · rw [if_pos rfl]; exact zero_mem _
    · rw [if_neg d.succ_ne_zero, Nat.add_sub_cancel]
      exact neg_pow_div_succ_mem l d
  suffices e : H = g.subst Y by rwa [e]
  have e0 : euler (H - g.subst Y) = 0 := by rw [map_sub, eg, sub_self]
  rw [← sub_eq_zero, eq_C_of_euler_eq_zero e0]
  have hg0 : MvPowerSeries.constantCoeff (g.subst Y) = 0 := by
    have h := subst_sub_sum_mem_tail hYc g 1
    rw [mem_tail_one, map_sub, sum_range_one, pow_zero, mul_one,
      MvPowerSeries.constantCoeff_C, PowerSeries.coeff_mk, if_pos rfl, sub_zero] at h
    exact h
  simp [H, hg0, hG, constantCoeff_stretchSeries]

/-- The coefficient of `G - ψ_l G / l` for the logarithm `G`. -/
theorem coeff_sub_stretchSeries (f : (Fin k → YoungDiagram) → AQField)
    {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    MvPowerSeries.coeff n (plethysticSum f -
        MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) (plethysticSum f)) =
      ∑ d ∈ (partsGcd n).divisors with ¬l ∣ d,
        (d : AQField)⁻¹ * AQField.adams d (partitionFunction f (divideParts d n)) := by
  rw [map_sub, MvPowerSeries.coeff_C_mul, coeff_stretchSeries, coe_primePNat,
    MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply, plethysticSum_eq_sum_divisors f hn,
    ← sum_filter_add_sum_filter_not (partsGcd n).divisors (l ∣ ·), sub_eq_iff_eq_add']
  congr 1
  split_ifs with h
  · have hne : divideParts l n ≠ 0 := fun e => hn (by
      rw [← mapDomain_scalePart_divideParts h, e, Finsupp.mapDomain_zero])
    rw [plethysticSum_eq_sum_divisors f hne, map_sum, mul_sum, partsGcd_divideParts hn h]
    refine sum_nbij' (fun d => d / l) (fun e => l * e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_div hd.2 hd.1.1,
        (Nat.div_pos (Nat.le_of_dvd (partsGcd_pos hn) h) hl.out.pos).ne'⟩
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he ⊢
      exact ⟨⟨(Nat.dvd_div_iff_mul_dvd h).1 he.1, (partsGcd_pos hn).ne'⟩, dvd_mul_right l e⟩
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.1 hd).2
    · intro e _
      exact Nat.mul_div_cancel_left e hl.out.pos
    · intro d hd
      obtain ⟨hd, e, rfl⟩ := mem_filter.1 hd
      have he : 0 < e := Nat.pos_of_mul_pos_left (Nat.pos_of_mem_divisors hd)
      rw [Nat.mul_div_cancel_left e hl.out.pos, map_mul, map_inv₀, map_natCast,
        adams_adams hl.out.pos he, divideParts_divideParts h, Nat.cast_mul, mul_inv, mul_assoc]
  · rw [mul_zero]
    exact sum_eq_zero fun d hd =>
      absurd ((mem_filter.1 hd).2.trans (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)) h

/-- The gcd of the parts is at most the sum of the degrees. -/
theorem partsGcd_le_sum_familyDegree {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    partsGcd n ≤ ∑ i, familyDegree n i := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hn
  refine le_trans ?_ (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ p.1))
  rw [familyDegree_eq_weight, Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hp)
  rw [if_pos rfl, smul_eq_mul]
  exact (Nat.le_of_dvd p.2.succ_pos (Finset.gcd_dvd (f := fun p : Fin k × ℕ => p.2 + 1) hp)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)))

/-- **The functions of the free energy are integral at `l`** when the coloured invariants are. -/
theorem freeEnergy_mem_primeRing {W f : (Fin k → YoungDiagram) → AQField}
    (hWf : IsFreeEnergyFamily W f) (hW : ∀ A, W A ∈ primeRing l) (A : Fin k → YoungDiagram) :
    f A ∈ primeRing l := by
  classical
  have hH : plethysticSum f -
      MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) (plethysticSum f) ∈
        integralSeries (primeRing l) :=
    sub_stretchSeries_mem l (LMOV.constantCoeff_plethysticSum hWf.1)
      (hWf.2 ▸ fun B => by rw [schurCoord_partitionFunction]; exact hW B)
  set H := plethysticSum f -
    MvPowerSeries.C (l : AQField)⁻¹ * stretchSeries (primePNat l) (plethysticSum f) with hHdef
  generalize hm : totalSize A = m
  induction m using Nat.strong_induction_on generalizing A with
  | _ m ih =>
  rcases eq_or_ne A (fun _ => ⊥) with rfl | hA
  · rw [hWf.1]; exact zero_mem _
  let f' : (Fin k → YoungDiagram) → AQField := fun B => if totalSize B < m then f B else 0
  have hF' : partitionFunction f' ∈ integralSeries (primeRing l) := fun B => by
    rw [schurCoord_partitionFunction]
    simp only [f']
    split_ifs with h
    · exact ih _ h B rfl
    · exact zero_mem _
  let R : MvPowerSeries (Fin k × ℕ) AQField := ∑ d ∈ Icc 2 m with ¬l ∣ d,
    MvPowerSeries.C (d : AQField)⁻¹ * stretchSeries d.toPNat' (partitionFunction f')
  have hR : R ∈ integralSeries (primeRing l) := sum_mem fun d hd => mul_mem
    (C_mem_integralSeries _ (inv_natCast_mem l (mem_filter.1 hd).2))
    (stretchSeries_mem _ _ (fun c hc => adams_mem l (PNat.ne_zero _) hc) hF')
  have key : ∀ n ∈ monomialsOfSize (fun i => (A i).card),
      partitionFunction f n = MvPowerSeries.coeff n (H - R) := by
    intro n hn
    have hn0 : n ≠ 0 := ne_zero_of_mem_monomialsOfSize hA hn
    have hdeg : ∑ i, familyDegree n i = m := by rw [mem_monomialsOfSize.1 hn, ← hm]; rfl
    have hg : partsGcd n ≤ m := hdeg ▸ partsGcd_le_sum_familyDegree hn0
    have hm0 : 0 < m := (partsGcd_pos hn0).trans_le hg
    have h1 : (1 : ℕ) ∈ ((partsGcd n).divisors.filter fun d => ¬l ∣ d) :=
      mem_filter.2 ⟨Nat.one_mem_divisors.2 (partsGcd_pos hn0).ne', hl.out.not_dvd_one⟩
    rw [map_sub, hHdef, coeff_sub_stretchSeries l f hn0, ← add_sum_erase _ _ h1]
    have hone : AQField.adams 1 (partitionFunction f (divideParts 1 n)) =
        partitionFunction f n := by
      simp [QuiverSeries.adams_one, divideParts, ← Function.id_def]
    rw [hone, Nat.cast_one, inv_one, one_mul]
    refine eq_sub_of_add_eq (congrArg _ ?_)
    simp only [R, map_sum, MvPowerSeries.coeff_C_mul, coeff_stretchSeries, mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun d hd => ?_
    · ext d
      simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨h2, -⟩, hld⟩, hdvd⟩
        rw [PNat.toPNat'_coe (by omega : 0 < d)] at hdvd
        exact ⟨by omega, ⟨hdvd, (partsGcd_pos hn0).ne'⟩, hld⟩
      · rintro ⟨h1', ⟨hdvd, -⟩, hld⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (partsGcd_pos hn0)
        rw [PNat.toPNat'_coe hd0]
        exact ⟨⟨⟨by omega, (Nat.le_of_dvd (partsGcd_pos hn0) hdvd).trans hg⟩, hld⟩, hdvd⟩
    · simp only [mem_erase, mem_filter, Nat.mem_divisors] at hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1.1 (partsGcd_pos hn0)
      rw [PNat.toPNat'_coe hd0, MvPowerSeries.coeff_apply]
      congr 2
      rw [partitionFunction_apply, partitionFunction_apply]
      refine sum_congr rfl fun B hB => ?_
      have hB' : totalSize B < m := by
        have e : ∀ i, familyDegree n i = d * (B i).card := fun i => by
          conv_lhs => rw [← mapDomain_scalePart_divideParts hd.2.1.1,
            familyDegree_mapDomain_scalePart hd0]
          rw [mem_tuplesOfSize.1 hB i]
        have hsum : d * totalSize B = m := by
          rw [totalSize, mul_sum, ← hdeg]
          exact sum_congr rfl fun i _ => (e i).symm
        have hpos : 0 < totalSize B := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hsum; omega
        have h2 : 2 ≤ d := by omega
        nlinarith
      simp only [f', if_pos hB']
  rw [← schurCoord_partitionFunction f A,
    show schurCoord (partitionFunction f) A = schurCoord (H - R) A from
      sum_congr rfl fun n hn => congrArg _ (key n hn)]
  exact sub_mem hH hR A

end LMOV.Assembly
