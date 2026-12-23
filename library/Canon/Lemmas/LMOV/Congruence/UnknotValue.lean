/-
The value of the circle decorated by a power sum.
-/
import Canon.Lemmas.Hecke.Seminormal.MarkovFamily
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.Lemmas.SymmetricFunction.PowerSumDual

/-!
# The decorated circle

Put `q = s²`, `δ = (v⁻¹ - v)/(s - s⁻¹)` and `δ p = s v⁻¹`.  The values `h k` of the rescaled
Markov trace at the rows satisfy `(q ^ (k+1) - 1) h (k+1) = (s v⁻¹ q ^ k - s v) h k`, the
recursion of the complete functions with the power sums `(v⁻ᵏ - vᵏ)/(sᵏ - s⁻ᵏ)`.  An element
whose block traces are the characters at the cycle of length `n` so has the `n`-th power sum as
value.

* `LMOV.Congruence.sum_cycleCharacter_smul_schur`: `p_n` in Schur functions.
* `LMOV.Congruence.rowValue_markovFamily_eq`: the values at the rows.
* `LMOV.Congruence.unknot_value`: the value of the circle with the decoration `z • X`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep SymmetricFunction

namespace LMOV.Congruence

section Symmetric

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- If `q ^ k P k + d ^ k = P k + c ^ k`, the complete functions of the power sums `P` satisfy a
recursion of first order. -/
theorem completeOfPowerSum_recursion {q c d : K} {P : ℕ → K}
    (hP : ∀ k, q ^ k * P k + d ^ k = P k + c ^ k) (k : ℕ) :
    (q ^ (k + 1) - 1) * completeOfPowerSum P (k + 1) =
      (c * q ^ k - d) * completeOfPowerSum P k := by
  have h : completeSeries (fun k => q ^ k * P k) * JacobiTrudi.geomSeries d =
      completeSeries P * JacobiTrudi.geomSeries c := by
    rw [← completeSeries_pow, ← completeSeries_pow, ← completeSeries_add, ← completeSeries_add]
    exact congrArg completeSeries (funext hP)
  have h' : completeSeries (fun k => q ^ k * P k) * (1 - PowerSeries.C c * PowerSeries.X) =
      completeSeries P * (1 - PowerSeries.C d * PowerSeries.X) := by
    have hc := JacobiTrudi.geomSeries_mul c
    have hd := JacobiTrudi.geomSeries_mul d
    linear_combination
      (1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X) * h -
      completeSeries (fun k => q ^ k * P k) * (1 - PowerSeries.C c * PowerSeries.X) * hd +
      completeSeries P * (1 - PowerSeries.C d * PowerSeries.X) * hc
  have h1 := congrArg (PowerSeries.coeff (k + 1)) h'
  rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X, coeff_completeSeries, coeff_completeSeries, mul_sub, mul_one,
    map_sub, mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
    coeff_completeSeries, coeff_completeSeries, completeOfPowerSum_scale,
    completeOfPowerSum_scale] at h1
  linear_combination h1

end Symmetric

/-- **A power sum in Schur functions**, with the values of the characters at a cycle. -/
theorem sum_cycleCharacter_smul_schur {n : ℕ} (hn : 0 < n) :
    ∑ ν ∈ diagramsOfSize n, cycleCharacter n ν • schur ℚ ν = powerSum ℚ n := by
  classical
  set μ : ℕ →₀ ℕ := Finsupp.single (n - 1) 1
  have hp : (μ.prod fun j e => powerSum ℚ (j + 1) ^ e) = powerSum ℚ n := by
    rw [Finsupp.prod_single_index (by rw [pow_zero]), pow_one, Nat.sub_add_cancel hn]
  have hz : cycleTypeCentralizer μ = n := by
    rw [cycleTypeCentralizer, Finsupp.prod_single_index (by simp), pow_one,
      Nat.sub_add_cancel hn, Nat.factorial_one, mul_one]
  have hrep : ∀ ν, cycleCharacter n ν = (schurBasis ℚ).repr (powerSum ℚ n) ν := fun ν => by
    rw [← hp, schurBasis_repr_prod_powerSum, symmetricCharacter, hz]
    rfl
  have hsupp : ((schurBasis ℚ).repr (powerSum ℚ n)).support ⊆ diagramsOfSize n := fun ν hν => by
    have h1 := Finsupp.mem_support_iff.1 hν
    rw [← hrep, cycleCharacter] at h1
    have h2 := weight_eq_card_of_coeff_ne_zero (right_ne_zero_of_mul h1)
    rw [mem_diagramsOfSize, ← h2, Finsupp.weight_single]
    simp only [partWeight, smul_eq_mul, one_mul]
    omega
  conv_rhs => rw [← (schurBasis ℚ).linearCombination_repr (powerSum ℚ n)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsupp
    (fun ν c => c • schurBasis ℚ ν) fun _ _ => zero_smul _ _]
  exact sum_congr rfl fun ν _ => by rw [hrep, schurBasis_apply]

section Field

variable {K : Type*} [Field K] (s v : Kˣ)

/-- The power sums of the rows. -/
def circlePowerSum (k : ℕ) : K :=
  (((v⁻¹ ^ k : Kˣ) : K) - ((v ^ k : Kˣ) : K)) / skeinE s k

variable {s}

/-- The quantum integer `[k]` in the coordinates of the skein relation, over any ring. -/
theorem skeinE_eq_skeinZ_mul_bundleNum {R : Type*} [CommRing R] (s : Rˣ) {k : ℕ} (hk : 0 < k) :
    skeinE s k = skeinZ s * bundleNum s k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := sub_one_mul_qnum (s ^ 2) ((m + 1 : ℕ) : ℤ)
  rw [zp_natCast, Units.val_pow_eq_pow_val] at h
  have h1 : ((s⁻¹ : Rˣ) : R) * (s : R) = 1 := s.inv_mul
  have h2 : ((s⁻¹ : Rˣ) : R) ^ (m + 1) * (s : R) ^ (m + 1) = 1 := by rw [← mul_pow, h1, one_pow]
  simp only [skeinE, skeinZ, bundleNum, Nat.succ_eq_add_one, Nat.add_sub_cancel, ← inv_pow,
    Units.val_pow_eq_pow_val]
  linear_combination (-((s⁻¹ : Rˣ) : R) ^ (m + 1)) * h -
    (s : R) ^ (m + 1) * h2 +
    qnum (s ^ 2) ((m + 1 : ℕ) : ℤ) * ((s⁻¹ : Rˣ) : R) ^ m * (s : R) * h1

variable (ht : Admissible (s ^ 2)) (hz : skeinZ s ≠ 0)

include ht hz

/-- `s ^ k - s ^ (-k)` is not zero. -/
theorem skeinE_ne_zero {k : ℕ} (hk : 0 < k) : skeinE s k ≠ 0 := by
  rw [skeinE_eq_skeinZ_mul_bundleNum s hk]
  exact mul_ne_zero hz (mul_ne_zero (Units.ne_zero _)
    (ht.isUnit_qnum (Int.natCast_ne_zero.2 hk.ne')).ne_zero)

/-- The functional equation of the power sums of the rows. -/
theorem circlePowerSum_eq (k : ℕ) :
    ((s : K) ^ 2) ^ k * circlePowerSum s v k + ((s : K) * v) ^ k =
      circlePowerSum s v k + ((s : K) * ((v⁻¹ : Kˣ) : K)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h : circlePowerSum s v k * skeinE s k =
      ((v⁻¹ : Kˣ) : K) ^ k - (v : K) ^ k := by
    rw [circlePowerSum, div_mul_cancel₀ _ (skeinE_ne_zero ht hz hk), Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  have h1 : (s : K) ^ k * ((s⁻¹ : Kˣ) : K) ^ k = 1 := by rw [← mul_pow, s.mul_inv, one_pow]
  have h2 : skeinE s k = (s : K) ^ k - ((s⁻¹ : Kˣ) : K) ^ k := by
    rw [skeinE, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
  linear_combination (s : K) ^ k * h + circlePowerSum s v k * h1 -
    (s : K) ^ k * circlePowerSum s v k * h2

/-- **The values at the rows** at any framing. -/
theorem rowValue_markovFamily_eq [CharZero K] {δ p : K}
    (hδ : δ * skeinZ s = ((v⁻¹ : Kˣ) : K) - v) (hp : δ * p = (s : K) * ((v⁻¹ : Kˣ) : K)) :
    rowValue (markovFamily (s ^ 2) δ p) ht = completeOfPowerSum (circlePowerSum s v) := by
  have hfam := isTraceFamily_markovFamily (t := s ^ 2) δ p
  set c := completeOfPowerSum (circlePowerSum s v) with hc
  have hs : ((s ^ 2 : Kˣ) : K) - 1 = (s : K) * skeinZ s := by
    rw [Units.val_pow_eq_pow_val, skeinZ]
    linear_combination s.mul_inv
  have hq : ((s ^ 2 : Kˣ) : K) - 1 ≠ 0 := hs ▸ mul_ne_zero s.ne_zero hz
  have hstep : ∀ k : ℕ, c (k + 1) * qnum (s ^ 2) ((k : ℤ) + 1) =
      c k * (δ + qnum (s ^ 2) (k : ℤ) * (δ * p)) := fun k => by
    have hr := completeOfPowerSum_recursion (circlePowerSum_eq v ht hz) k
    have ha := sub_one_mul_qnum (s ^ 2) ((k + 1 : ℕ) : ℤ)
    have hb := sub_one_mul_qnum (s ^ 2) (k : ℤ)
    rw [zp_natCast, Nat.cast_succ] at ha
    rw [zp_natCast] at hb
    rw [Units.val_pow_eq_pow_val] at ha hb hs
    refine mul_left_cancel₀ hq ?_
    rw [Units.val_pow_eq_pow_val]
    linear_combination c (k + 1) * ha + hr - c k * δ * p * hb -
      c k * δ * hs - c k * (s : K) * hδ - c k * (((s : K) ^ 2) ^ k - 1) * hp
  have hprod : ∀ k : ℕ, c k * ∏ j ∈ range k, qnum (s ^ 2) ((j : ℤ) + 1) =
      ∏ j ∈ range k, (δ + qnum (s ^ 2) (j : ℤ) * (δ * p)) := fun k => by
    induction k with
    | zero => simp [hc, completeOfPowerSum]
    | succ k ih =>
      rw [prod_range_succ, prod_range_succ, ← ih]
      linear_combination (∏ j ∈ range k, qnum (s ^ 2) ((j : ℤ) + 1)) * hstep k
  funext k
  cases k with
  | zero => rw [hfam.rowValue_zero, hc]; simp [completeOfPowerSum]
  | succ k =>
    have key := markov_matUnit_row_mul_prod ht (markovFamily (s ^ 2) δ p) δ (δ * p)
      (by rw [markovFamily_apply, Induced.family_one, pow_one, mul_one]) hfam.map_mul_comm
      (fun m x => markovFamily_incl δ p (m + 1) x)
      (fun m x => markovFamily_incl_mul_T δ p m x) k
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at key
    have hne : ∏ j ∈ range (k + 1), qnum (s ^ 2) ((j : ℤ) + 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ => (ht j).ne_zero
    refine mul_right_cancel₀ hne ?_
    exact key.trans (hprod (k + 1)).symm

/-- **The value of an element with the block traces of a power sum.** -/
theorem markovFamily_eq_of_blockTrace [CharZero K] [DecidableEq YoungDiagram] {δ p : K}
    (hδ : δ * skeinZ s = ((v⁻¹ : Kˣ) : K) - v) (hp : δ * p = (s : K) * ((v⁻¹ : Kˣ) : K))
    {n : ℕ} (hn : 0 < n) (m : K) (x : Hk s n)
    (hx : ∀ ν : YoungDiagram, ν.card = n →
      Matrix.blockTrace (seminormalRep ht n x) YoungDiagram.Std.shape ν =
        m * (cycleCharacter n ν : K)) :
    markovFamily (s ^ 2) δ p n x = m * circlePowerSum s v n := by
  have himage : (univ : Finset (YoungDiagram.Std n)).image YoungDiagram.Std.shape =
      diagramsOfSize n := by
    ext ν
    simp only [mem_image, mem_univ, true_and, mem_diagramsOfSize]
    refine ⟨fun ⟨U, hU⟩ => hU ▸ U.card_shape, fun h => ?_⟩
    obtain ⟨U, hU, -⟩ := YoungDiagram.exists_std_rowReading ν h
    exact ⟨U, hU⟩
  have hφ : specializePowerSum (circlePowerSum s v) (powerSum ℚ n) = circlePowerSum s v n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact specializePowerSum_apply_powerSum _ k
  rw [(isTraceFamily_markovFamily δ p).apply_eq_sum_blockTrace ht x, himage,
    rowValue_markovFamily_eq v ht hz hδ hp, ← hφ, ← sum_cycleCharacter_smul_schur hn, map_sum,
    mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hsch : specializePowerSum (circlePowerSum s v) (schur ℚ ν) =
      JacobiTrudi.jtDet (completeOfPowerSum (circlePowerSum s v))
        (ν.rowSeq (ν.colLen 0)) :=
    JacobiTrudi.map_schur (specializePowerSum (circlePowerSum s v)).toRingHom
      (completeOfPowerSum.eq_1 _) (fun j => by simp [specializePowerSum]) ν le_rfl
  rw [hx ν (mem_diagramsOfSize.1 hν), map_smul, hsch, Algebra.smul_def (cycleCharacter n ν),
    smul_eq_mul, eq_ratCast, mul_assoc]

omit ht in
/-- The same value, with the parameter given up to an equation. -/
theorem markovFamily_eq_of_blockTrace' [CharZero K] [DecidableEq YoungDiagram] {δ p : K}
    (hδ : δ * skeinZ s = ((v⁻¹ : Kˣ) : K) - v) (hp : δ * p = (s : K) * ((v⁻¹ : Kˣ) : K))
    {n : ℕ} (hn : 0 < n) {t : Kˣ} (hts : t = s ^ 2) (ht : Admissible t) (m : K)
    (x : HeckeAlgebraB K ((t : K) - 1) t n)
    (hx : ∀ ν : YoungDiagram, ν.card = n →
      Matrix.blockTrace (seminormalRep ht n x) YoungDiagram.Std.shape ν =
        m * (cycleCharacter n ν : K)) :
    δ ^ n * Induced.family p n x = m * circlePowerSum s v n := by
  subst hts
  exact markovFamily_eq_of_blockTrace v ht hz hδ hp hn m x hx

end Field

/-- The trace commutes with a change of the ground ring. -/
theorem family_mapUnit {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (t : Rˣ) (p : R) :
    ∀ {n : ℕ} (x : HeckeAlgebraB R ((t : R) - 1) t n),
      Induced.family (f p) n (mapUnit f t n x) = f (Induced.family p n x)
  | 0, x => by
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
    rw [mapUnit_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, Induced.family_one, Induced.family_one, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  | _ + 1, x => trGen_mapUnit f p x

/-- **The circle decorated by `z • X`.** -/
theorem unknot_value {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {f : R →+* K}
    (hf : Function.Injective f) {s v : Rˣ}
    {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {n : ℕ} {ε : R} (hs : IsRootParam s n ε)
    {X : Hk s n} (hX : IsPowerSumElt s f ht n X) {circle p : R}
    (hc : circle * skeinZ s = ((v⁻¹ : Rˣ) : R) - v)
    (hp : p * (1 - (v : R) ^ 2) = s * skeinZ s) :
    circle ^ n * Induced.family p n (skeinZ s • X) =
      ((v⁻¹ ^ n : Rˣ) : R) - ((v ^ n : Rˣ) : R) := by
  classical
  have hn : 0 < n := zero_lt_two.trans_le hs.two_le
  set S : Kˣ := Units.map (f : R →* K) s
  set V : Kˣ := Units.map (f : R →* K) v
  have hS : Units.map (f : R →* K) (s ^ 2) = S ^ 2 := map_pow _ _ _
  have hZ : skeinZ S = f (skeinZ s) := by simp [skeinZ, S]
  have hz : skeinZ S ≠ 0 := by rw [hZ]; exact (hs.isUnit_z.map f).ne_zero
  have hδ : f circle * skeinZ S = ((V⁻¹ : Kˣ) : K) - V := by
    rw [hZ, ← map_mul, hc, map_sub]
    simp [V]
  have hp' : f circle * f p = (S : K) * ((V⁻¹ : Kˣ) : K) := by
    refine mul_right_cancel₀ hz ?_
    rw [hZ, show (S : K) = f s from rfl, show ((V⁻¹ : Kˣ) : K) = f (v⁻¹ : Rˣ) by simp [V],
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine congrArg f ?_
    linear_combination p * hc + ((v⁻¹ : Rˣ) : R) * hp + p * (v : R) * v.mul_inv
  have hB : f (bundleNum s n) * skeinZ S = skeinE S n := by
    rw [hZ, ← map_mul, mul_comm, ← skeinE_eq_skeinZ_mul_bundleNum s hn, skeinE, skeinE, map_sub]
    simp [S]
  have key : f (circle ^ n * Induced.family p n X) =
      f (bundleNum s n) * circlePowerSum S V n := by
    rw [map_mul, map_pow, ← family_mapUnit f (s ^ 2) p X]
    exact markovFamily_eq_of_blockTrace' V hz hδ hp' hn hS ht _ _
      fun ν hν => hX.blockTrace_eq ν hν
  apply hf
  rw [map_smul, smul_eq_mul, mul_left_comm, map_mul, key, ← hZ, circlePowerSum, ← mul_assoc,
    mul_comm (skeinZ S), hB, mul_div_cancel₀]
  · simp [V]
  · exact skeinE_ne_zero (hS ▸ ht) hz hn

end LMOV.Congruence
