/-
The weight of a crossing with integer labels against its classical part.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.HomogeneousBraid.Map
import Canon.Lemmas.HomogeneousBraid.PolyFun
import Canon.Lemmas.MelvinMorton.Rational

/-!
# The local ratio of the inverted state sum

At `Q = 1 + X` the weight of a crossing between integer labels is its value at `Q = 1` times the
polynomial continuation of `MelvinMorton.weightRatio`, which is computed at natural labels.

* `HomogeneousBraid.qChoose_succ`: the Pascal rule at every integer upper argument.
* `HomogeneousBraid.exists_isPolySeries_moveChoose`: the binomial part of the ratio.
* `HomogeneousBraid.exists_isPolySeries_ratio`: the ratio of a crossing.
-/

open PowerSeries MelvinMorton DifferenceDegree

namespace HomogeneousBraid

variable {ι : Type*} {S : Type*} [CommRing S]

/-- The Gaussian binomial coefficient with lower argument `0`. -/
theorem qChoose_zero (Q : Sˣ) (a : ℤ) : qChoose Q a 0 = 1 := by
  unfold qChoose
  split_ifs <;> simp [gaussBinom_zero_right]

/-- The Pascal rule holds at every integer upper argument. -/
theorem qChoose_succ (Q : Sˣ) (a : ℤ) (k : ℕ) :
    qChoose Q (a + 1) (k + 1) = qChoose Q a k + (Q : S) ^ (k + 1) * qChoose Q a (k + 1) := by
  have hc : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [qChoose, Int.natCast_nonneg, if_true, Int.toNat_natCast,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
    rfl
  · rcases n with _ | _ | m
    · simp only [qChoose, CharP.cast_eq_zero, neg_zero, le_refl, if_true, Int.toNat_zero, zero_add,
        zero_le_one, Int.toNat_one]
      rfl
    · -- the upper argument `-1`
      have hr : qChoose Q (-(((0 : ℕ) + 1 : ℕ) : ℤ) + 1) (k + 1) = 0 := by
        simp [qChoose, gaussBinom]
      rw [hr]
      simp only [qChoose, zero_add, Nat.cast_one, 
        show ¬ (0 : ℤ) ≤ -1 by norm_num, if_false, neg_neg, Int.toNat_one,
        show 1 + k - 1 = k by omega, show 1 + (k + 1) - 1 = k + 1 by omega, gaussBinom_self]
      rw [← Units.val_pow_eq_pow_val, ← mul_assoc, mul_left_comm (((Q ^ (k + 1) : Sˣ)) : S),
        ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      rw [show ((k + 1 : ℕ) : ℤ) + ((-1) * ((k + 1 : ℕ) : ℤ) - ((k + 1).choose 2 : ℤ)) =
        -1 * (k : ℤ) - (k.choose 2 : ℤ) by rw [hc]; push_cast; ring]
      ring
    · have hlt : ¬ (0 : ℤ) ≤ -((m + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
      have hlt' : ¬ (0 : ℤ) ≤ -((m + 1 + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
      simp only [qChoose, hlt, hlt', if_false, neg_neg, Int.toNat_natCast]
      rw [show (-(-((m + 1 + 1 : ℕ) : ℤ) + 1)).toNat + (k + 1) - 1 = m + 1 + k by omega,
        show m + 1 + 1 + k - 1 = m + 1 + k by omega,
        show m + 1 + 1 + (k + 1) - 1 = m + 1 + k + 1 by omega, gaussBinom_succ_add]
      set e : ℤ := -((m : ℤ) + 1) * ((k : ℤ) + 1) - (k.choose 2 : ℤ) - k with he
      rw [show (-((m + 1 + 1 : ℕ) : ℤ) + 1) * ((k + 1 : ℕ) : ℤ) - ((k + 1).choose 2 : ℤ) = e by
          rw [he, hc]; push_cast; ring,
        show -((m + 1 + 1 : ℕ) : ℤ) * (k : ℤ) - (k.choose 2 : ℤ) = e + ((m + 1 : ℕ) : ℤ) by
          rw [he]; push_cast; ring,
        show -((m + 1 + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) - ((k + 1).choose 2 : ℤ) =
            e - ((k + 1 : ℕ) : ℤ) by rw [he, hc]; push_cast; ring,
        zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
      have h1 : ((Q ^ e : Sˣ) : S) =
          (Q : S) ^ (k + 1) * ((Q ^ (e - ((k + 1 : ℕ) : ℤ)) : Sˣ) : S) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
        congr 2
        ring
      rw [h1]
      ring

/-- The Gaussian binomial coefficients at integer upper arguments are determined by the natural
ones and the Pascal rule. -/
theorem eq_qChoose (Q : Sˣ) {F : ℕ → ℤ → S} (h0 : ∀ a, F 0 a = 1)
    (hs : ∀ k a, F (k + 1) (a + 1) = F k a + (Q : S) ^ (k + 1) * F (k + 1) a)
    (hn : ∀ k n : ℕ, F k (n : ℤ) = gaussBinom (Q : S) n k) (k : ℕ) (a : ℤ) :
    F k a = qChoose Q a k := by
  induction k generalizing a with
  | zero => rw [h0, qChoose_zero]
  | succ k ih =>
    induction a with
    | zero => simpa [qChoose] using hn (k + 1) 0
    | succ n _ =>
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, hn, qChoose,
        if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    | pred n ihn =>
      have h1 := hs k (-(n : ℤ) - 1)
      have h2 := qChoose_succ Q (-(n : ℤ) - 1) k
      rw [sub_add_cancel] at h1 h2
      rw [ihn, ih, h2] at h1
      exact ((Q.isUnit.pow (k + 1)).mul_left_cancel (add_left_cancel h1)).symm

/-- The product rule of `zprod`. -/
theorem zprod_add_one {G : Type*} [CommGroup G] (f : ℤ → G) (n : ℤ) :
    zprod f (n + 1) = zprod f n * f n := by
  rcases n with m | _ | m
  · exact Finset.prod_range_succ (fun z : ℕ => f z) m
  · simp [zprod]
  · rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
    simp only [zprod]
    rw [Finset.prod_range_succ _ (m + 1), mul_inv, mul_assoc,
      show (-1 - ((m + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) by omega, inv_mul_cancel, mul_one]

/-- A constant factor comes out of `zprod`. -/
theorem zprod_const_mul {G : Type*} [CommGroup G] (a : G) (f : ℤ → G) (n : ℤ) :
    zprod (fun z => a * f z) n = a ^ n * zprod f n := by
  induction n with
  | zero => simp [zprod]
  | succ n ih =>
    rw [zprod_add_one, zprod_add_one, ih, zpow_add_one]
    exact mul_mul_mul_comm _ _ _ _
  | pred n ih =>
    have h1 := zprod_add_one (fun z => a * f z) (-(n : ℤ) - 1)
    have h2 := zprod_add_one f (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    refine mul_right_cancel (b := a * f (-(n : ℤ) - 1)) (h1.symm.trans ?_)
    rw [zpow_sub_one, mul_mul_mul_comm, inv_mul_cancel_right]

/-- A function with the product rule of `zprod` that is `1` at `0` is the value of `zprod`. -/
theorem eq_val_zprod {G : Type*} [CommMonoid G] (f : ℤ → Gˣ) {F : ℤ → G} (h0 : F 0 = 1)
    (hs : ∀ n, F (n + 1) = F n * f n) (n : ℤ) : F n = (zprod f n : Gˣ) := by
  induction n with
  | zero => simpa [zprod] using h0
  | succ n ih => rw [hs, zprod_add_one, Units.val_mul, ih]
  | pred n ih =>
    have h1 := hs (-(n : ℤ) - 1)
    have h2 := zprod_add_one f (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, Units.val_mul] at h1
    exact ((f _).isUnit.mul_right_cancel h1).symm

variable {σ : Type*} {A B : Type*} [CommRing A] [CommRing B]

/-- Differences of polynomial functions. -/
theorem IsPolyFun.sub {f g : (σ → ℤ) → A} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun m => f m - g m := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun m => by simp [hP, hQ]⟩

/-- Sums of series with polynomial coefficients. -/
theorem IsPolySeries.add {F G : (σ → ℤ) → PowerSeries A} (hF : IsPolySeries F)
    (hG : IsPolySeries G) : IsPolySeries fun m => F m + G m :=
  fun j => by simpa only [map_add] using (hF j).add (hG j)

/-- Differences of series with polynomial coefficients. -/
theorem IsPolySeries.sub {F G : (σ → ℤ) → PowerSeries A} (hF : IsPolySeries F)
    (hG : IsPolySeries G) : IsPolySeries fun m => F m - G m :=
  fun j => by simpa only [map_sub] using (hF j).sub (hG j)

/-- Series with polynomial coefficients under a ring homomorphism of the coefficients. -/
theorem IsPolySeries.map {F : (σ → ℤ) → PowerSeries A} (hF : IsPolySeries F) (φ : A →+* B) :
    IsPolySeries fun m => PowerSeries.map φ (F m) := fun j => by
  obtain ⟨P, hP⟩ := hF j
  refine ⟨MvPolynomial.map φ P, fun m => ?_⟩
  have h : coeff j (F m) = MvPolynomial.eval (fun v => (m v : A)) P := hP m
  beta_reduce
  rw [PowerSeries.coeff_map, h, MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  simp [Function.comp_def]

/-- At `Q = 1 + X` the Gaussian binomial coefficient of a crossing is the binomial coefficient
times the polynomial continuation of `MelvinMorton.gaussRatio`. -/
theorem exists_isPolySeries_moveChoose :
    ∃ G : (Fin 2 → ℤ) → PowerSeries ℚ, IsPolySeries G ∧
      (∀ l n : ℕ, G ![(l : ℤ), (n : ℤ)] = gaussRatio (1 + X : PowerSeries ℚ) l n) ∧
      ∀ n l : ℤ, (0 ≤ n ∨ 0 ≤ l) →
        moveChoose (qSer ℚ) n l = C (moveChoose (1 : ℚˣ) n l) * G ![l, n] := by
  obtain ⟨G, hG, hGn⟩ := exists_isPolySeries_of_hasSlope
    (hasSlope_gaussRatio (A := ℚ) (σ := Fin 2) (il := 0) (jn := 1) (by decide))
  have hGv : ∀ l n : ℕ, G ![(l : ℤ), (n : ℤ)] = gaussRatio (1 + X : PowerSeries ℚ) l n :=
    fun l n => by
      rw [← show (fun i => ((![l, n] i : ℕ) : ℤ)) = ![(l : ℤ), (n : ℤ)] by
        funext i; fin_cases i <;> rfl, hGn]
      simp
  refine ⟨G, hG, hGv, ?_⟩
  have hsymm : ∀ l n : ℤ, G ![l, n] = G ![n, l] := fun l n => by
    have h := IsPolySeries.eq_of_forall_natCast hG (hG.comp (l := fun m => ![m 1, m 0]) fun i => by
      fin_cases i <;> simpa using isPolyFun_apply _) fun s => by
        rw [hGn, show (![((s 1 : ℕ) : ℤ), (s 0 : ℤ)]) = fun i => ((![s 1, s 0] i : ℕ) : ℤ) by
          funext i; fin_cases i <;> rfl, hGn]
        simp only [gaussRatio, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← gaussBinom_symm (1 + X : PowerSeries ℚ) (s 0) (s 1), add_comm (s 1) (s 0)]
        rw [Nat.choose_symm_add]
    exact congrFun h ![l, n]
  -- the binomial coefficients as polynomials in the upper argument
  have hp : ∀ k : ℕ, ∃ p : (Fin 1 → ℤ) → ℚ, IsPolyFun p ∧
      ∀ s : Fin 1 → ℕ, p (fun i => (s i : ℤ)) = ((s 0).choose k : ℚ) := fun k => by
    obtain ⟨P, hP⟩ := (degLT_choose (R := ℚ) (isStep_apply (0 : Fin 1)) k).exists_polynomial
    exact ⟨fun m => MvPolynomial.eval (fun i => (m i : ℚ)) P, ⟨P, fun m => rfl⟩,
      fun s => by simp [hP]⟩
  choose p hpP hps using hp
  let R : ℕ → (Fin 1 → ℤ) → PowerSeries ℚ := fun k m => C (p k m) * G ![m 0 - k, k]
  have hRP : ∀ k, IsPolySeries (R k) := fun k => by
    refine IsPolySeries.mul (fun j => ?_) (hG.comp (l := fun m => ![m 0 - k, k]) fun i => ?_)
    · rcases j with _ | j
      · simpa using hpP k
      · simpa [coeff_C] using isPolyFun_const (K := ℚ) (σ := Fin 1) 0
    · fin_cases i
      · simpa using (isPolyFun_apply (K := ℚ) (0 : Fin 1)).sub (isPolyFun_const (k : ℚ))
      · simpa using isPolyFun_const (K := ℚ) (σ := Fin 1) (k : ℚ)
  have hRn : ∀ (k : ℕ) (s : Fin 1 → ℕ),
      R k (fun i => (s i : ℤ)) = gaussBinom ((qSer ℚ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) (s 0) k :=
    fun k s => by
      simp only [R, hps, val_qSer]
      rcases lt_or_ge (s 0) k with h | h
      · rw [Nat.choose_eq_zero_of_lt h, gaussBinom_eq_zero_of_lt _ h, Nat.cast_zero, map_zero,
          zero_mul]
      · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' h
        rw [hl, show ((l + k : ℕ) : ℤ) - k = l by push_cast; ring, hGv, map_natCast,
          choose_mul_gaussRatio]
  have hshift : ∀ i : Fin 1, IsPolyFun (A := ℚ)
      fun x : Fin 1 → ℤ => (((fun j => x j + 1) i : ℤ) : ℚ) := fun i => by
    simpa only [Int.cast_add, Int.cast_one] using (isPolyFun_apply i).add (isPolyFun_const 1)
  have hq : ∀ (k : ℕ) (a : ℤ), R k (fun _ => a) = qChoose (qSer ℚ) a k := by
    refine fun k a => eq_qChoose (qSer ℚ) (F := fun k a => R k fun _ => a)
      (fun a => ?_) (fun k a => ?_) (fun k n => hRn k fun _ => n) k a
    · exact congrFun ((hRP 0).eq_of_forall_natCast (isPolySeries_const 1) fun s => by
        rw [hRn, gaussBinom_zero_right]) fun _ => a
    · exact congrFun (((hRP (k + 1)).comp hshift).eq_of_forall_natCast
        ((hRP k).add ((isPolySeries_const _).mul (hRP (k + 1)))) fun s => by
          have h := hRn (k + 1) fun i => s i + 1
          simp only [Nat.cast_add, Nat.cast_one] at h
          rw [hRn, hRn, h]
          rfl) fun _ => a
  have hone : ∀ (k : ℕ) (a : ℤ), p k (fun _ => a) = qChoose (1 : ℚˣ) a k := by
    refine fun k a => eq_qChoose 1 (F := fun k a => p k fun _ => a) (fun a => ?_)
      (fun k a => ?_) (fun k n => ?_) k a
    · exact congrFun ((hpP 0).eq_of_forall_natCast (isPolyFun_const 1) fun s => by
        simp [hps]) fun _ => a
    · simp only [Units.val_one, one_pow, one_mul]
      exact congrFun (((hpP (k + 1)).comp hshift).eq_of_forall_natCast
        ((hpP k).add (hpP (k + 1))) fun s => by
          have h := hps (k + 1) fun i => s i + 1
          simp only [Nat.cast_add, Nat.cast_one] at h
          rw [hps, hps, h, Nat.choose_succ_succ', Nat.cast_add]) fun _ => a
    · rw [hps _ fun _ => n, Units.val_one, gaussBinom_one]
  intro n l hnl
  unfold moveChoose
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Int.toNat_natCast, ← hq, ← hone]
    simp only [R, add_sub_cancel_right]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (hnl.resolve_left hn)
    rw [Int.toNat_natCast, ← hq, ← hone, hsymm (k : ℤ) n]
    simp only [R, add_sub_cancel_left]

/-- The exchange of the variables sends a constant series to the series with its coefficients as
constants. -/
theorem swapVars_C (a : PowerSeries A) :
    swapVars (C a) = PowerSeries.map (C : A →+* PowerSeries A) a := by
  ext j i
  rw [coeff_coeff_swapVars, coeff_C, coeff_map, coeff_C]
  split_ifs <;> simp

/-- The exchange of the variables sends the outer variable to the inner one. -/
theorem swapVars_X : swapVars (X : PowerSeries (PowerSeries A)) = C (X : PowerSeries A) := by
  ext j i
  rw [coeff_coeff_swapVars, coeff_X, coeff_C]
  by_cases hj : j = 0 <;> by_cases hi : i = 1 <;> simp [hj, hi, coeff_X, coeff_one]

/-- Powers of `1 + X` with series as exponents under the inclusion of the constants. -/
theorem map_C_qSer_zpow (e : ℤ) :
    PowerSeries.map (C : A →+* PowerSeries A)
        ((qSer A ^ e : (PowerSeries A)ˣ) : PowerSeries A) =
      ((qSer (PowerSeries A) ^ e : (PowerSeries (PowerSeries A))ˣ) :
        PowerSeries (PowerSeries A)) := by
  have h : Units.map ((PowerSeries.map (C : A →+* PowerSeries A)) :
      PowerSeries A →* PowerSeries (PowerSeries A)) (qSer A) = qSer (PowerSeries A) :=
    Units.ext (by simp [val_qSer])
  rw [map_val_zpow, h]

/-- At `Q = 1 + X` the weight of a crossing between integer labels is its value at `Q = 1` times
a series whose coefficients are polynomial in the units moved and the labels of the target, and
which is `MelvinMorton.weightRatio` when these are natural numbers. -/
theorem exists_isPolySeries_ratio (c : Crossing ι) :
    ∃ P : (Fin 3 → ℤ) → PowerSeries (PowerSeries ℚ), IsPolySeries P ∧
      (∀ n l u : ℕ, P ![(n : ℤ), (l : ℤ), (u : ℤ)] =
        weightRatio (1 + X) (c.qa (qSer (PowerSeries ℚ))) (c.qb (qSer (PowerSeries ℚ))) 1
          (C (gamma c)) n l u) ∧
      ∀ (inv : ι → Bool) (rx ry : ι → ℕ), Admissible inv c (label inv rx) (label inv ry) →
        swapVars (weight (qSer ℚ) c (label inv rx) (label inv ry)) =
          C (weight (1 : ℚˣ) c (label inv rx) (label inv ry)) *
            P ![units c (label inv rx) (label inv ry), label inv rx (tgt c),
              label inv ry (tgt c)] := by
  have : CharZero (PowerSeries ℚ) := charZero_of_injective_ringHom C_injective
  obtain ⟨G, hG, hGn, hGm⟩ := exists_isPolySeries_moveChoose
  set QK := qSer (PowerSeries ℚ) with hQK
  have hQ1 : constantCoeff (QK : PowerSeries (PowerSeries ℚ)) = 1 := by simp [hQK, val_qSer]
  set qA : (PowerSeries (PowerSeries ℚ))ˣ := if c.pos then QK⁻¹ else QK with hqA
  have hA1 : constantCoeff (qA : PowerSeries (PowerSeries ℚ)) = 1 := by
    rw [hqA]
    split_ifs
    · have h := congrArg constantCoeff QK.inv_mul
      rwa [map_mul, hQ1, mul_one, map_one] at h
    · exact hQ1
  have hqa : c.qa QK = (qA : PowerSeries (PowerSeries ℚ)) := by
    rw [hqA, Crossing.qa]
    split_ifs <;> rfl
  have hpow : ∀ m : ℤ, constantCoeff ((qA ^ m : (PowerSeries (PowerSeries ℚ))ˣ) :
      PowerSeries (PowerSeries ℚ)) = 1 := fun m => by
    rw [map_val_zpow, show Units.map ((constantCoeff : PowerSeries (PowerSeries ℚ) →+* _) :
      PowerSeries (PowerSeries ℚ) →* PowerSeries ℚ) qA = 1 from Units.ext hA1, one_zpow,
      Units.val_one]
  -- the factors of the product
  let w : ℤ → (PowerSeries (PowerSeries ℚ))ˣ := fun m => IsUnit.unit
    (a := 1 - C (gamma c) * (((qA ^ m : (PowerSeries (PowerSeries ℚ))ˣ) :
      PowerSeries (PowerSeries ℚ)) - 1))
    (isUnit_iff_constantCoeff.2 (by simp [hpow]))
  have hzQ := isPolySeries_zpow hQ1
  have hzA := isPolySeries_zpow hA1
  obtain ⟨F, hF, hFn⟩ := exists_isPolySeries_of_hasSlope
    (hasSlope_prod_one_sub (σ := Fin 2) (C (gamma c)) hA1 (jn := 0) (iu := 1) (by decide))
  have hFz : ∀ n u : ℤ, F ![n, u] =
      ((zprod (fun z => w (u + 1 + z)) n : (PowerSeries (PowerSeries ℚ))ˣ) :
        PowerSeries (PowerSeries ℚ)) := by
    intro n u
    refine eq_val_zprod (fun z => w (u + 1 + z)) (F := fun n => F ![n, u]) ?_ (fun m => ?_) n
    · exact congrFun ((hF.comp (l := fun x : Fin 1 → ℤ => ![0, x 0]) fun i => by
        fin_cases i
        · simpa using isPolyFun_const (K := PowerSeries ℚ) (σ := Fin 1) 0
        · simpa using isPolyFun_apply (K := PowerSeries ℚ) (0 : Fin 1)).eq_of_forall_natCast
        (isPolySeries_const 1) fun s => by
          rw [show (![(0 : ℤ), (s 0 : ℤ)]) = fun i => ((![0, s 0] i : ℕ) : ℤ) by
            funext i; fin_cases i <;> rfl, hFn]
          simp) fun _ => u
    · exact congrFun ((hF.comp (l := fun x : Fin 2 → ℤ => ![x 0 + 1, x 1]) fun i => by
        fin_cases i
        · simpa using (isPolyFun_apply (K := PowerSeries ℚ) (0 : Fin 2)).add (isPolyFun_const 1)
        · simpa using isPolyFun_apply (K := PowerSeries ℚ) (1 : Fin 2)).eq_of_forall_natCast
        (hF.mul ((isPolySeries_const 1).sub ((isPolySeries_const (C (gamma c))).mul
          ((hzA.comp (l := fun x : Fin 2 → ℤ => fun _ : Fin 1 => x 1 + 1 + x 0) fun _ => by
            simpa using ((isPolyFun_apply (K := PowerSeries ℚ) (1 : Fin 2)).add
              (isPolyFun_const 1)).add (isPolyFun_apply 0)).sub (isPolySeries_const 1)))))
        fun s => by
          rw [show (![(s 0 : ℤ) + 1, (s 1 : ℤ)]) = fun i => ((![s 0 + 1, s 1] i : ℕ) : ℤ) by
            funext i; fin_cases i <;> simp, hFn, hFn]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_range_succ]
          rw [show ((s 1 : ℤ) + 1 + (s 0 : ℤ)) = ((s 1 + 1 + s 0 : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast, Units.val_pow_eq_pow_val]) ![m, u]
  refine ⟨fun x => ((QK ^ weightExponent c (x 0) (x 1) (x 2) :
      (PowerSeries (PowerSeries ℚ))ˣ) : PowerSeries (PowerSeries ℚ)) *
    PowerSeries.map C (G ![x 1, x 0]) * F ![x 0, x 2], ?_, fun n l u => ?_,
    fun inv rx ry hadm => ?_⟩
  · refine ((hzQ.comp (l := fun x : Fin 3 → ℤ => fun _ : Fin 1 =>
      weightExponent c (x 0) (x 1) (x 2)) fun _ => ?_).mul
      ((hG.map C).comp (l := fun x : Fin 3 → ℤ => ![x 1, x 0]) fun i => ?_)).mul
      (hF.comp (l := fun x : Fin 3 → ℤ => ![x 0, x 2]) fun i => ?_)
    · unfold weightExponent
      have a1 := isPolyFun_apply (K := PowerSeries ℚ) (σ := Fin 3)
      split_ifs
      · simpa using ((isPolyFun_const 0).sub ((a1 1).mul ((a1 2).add (isPolyFun_const 1)))).sub
          ((a1 1).mul (a1 0))
      · simpa using (a1 1).mul ((a1 2).add (isPolyFun_const 1))
    all_goals fin_cases i <;> simpa using isPolyFun_apply _
  · have hF' : F ![(n : ℤ), (u : ℤ)] = ∏ a ∈ Finset.range n,
        (1 - C (gamma c) * ((qA : PowerSeries (PowerSeries ℚ)) ^ (u + 1 + a) - 1)) := by
      rw [show (![(n : ℤ), (u : ℤ)]) = fun i => ((![n, u] i : ℕ) : ℤ) by
        funext i; fin_cases i <;> rfl, hFn]
      simp
    have hexp : c.qa QK ^ (l * (u + 1)) * c.qb QK ^ (l * n) =
        ((QK ^ weightExponent c n l u : (PowerSeries (PowerSeries ℚ))ˣ) :
          PowerSeries (PowerSeries ℚ)) := by
      unfold weightExponent Crossing.qa Crossing.qb
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add]
        push_cast
        ring_nf
      · rw [one_pow, mul_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
        push_cast
        rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hGn, hF', weightRatio,
      ← hqa, hexp]
    simp only [gaussRatio, map_rat_smul, map_gaussBinom, map_add, map_one, PowerSeries.map_X]
  · set x := label inv rx with hx
    set y := label inv ry with hy
    have hl : 0 ≤ units c x y ∨ 0 ≤ x (tgt c) :=
      hadm.dir.imp_right fun h => by simp [hx, label, h.2]
    have hγ : ((factor (1 : ℚˣ) c 0 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * gamma c =
        if c.pos then X else 1 := by
      rw [gamma, mul_left_comm, Units.mul_inv, mul_one]
    have hfac : ∀ m : ℤ, Units.map ((swapVars :
          PowerSeries (PowerSeries ℚ) →+* PowerSeries (PowerSeries ℚ)) :
          PowerSeries (PowerSeries ℚ) →* PowerSeries (PowerSeries ℚ))
          (factor (qSer ℚ) c ((if c.pos then -1 else 1) * m)) =
        Units.map ((C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) :
            PowerSeries ℚ →* PowerSeries (PowerSeries ℚ)) (factor (1 : ℚˣ) c 0) *
          w m := by
      intro m
      have h := congrArg (C : PowerSeries ℚ → PowerSeries (PowerSeries ℚ)) hγ
      ext1
      simp only [Units.coe_map, Units.val_mul, MonoidHom.coe_coe, w, IsUnit.unit_spec, factor,
        one_zpow, Units.val_one, map_one, one_mul] at h ⊢
      rw [hqA]
      split_ifs at h ⊢ with hc
      · simp only [map_sub, map_one, map_mul, swapVars_C, swapVars_X, map_C_qSer_zpow,
          neg_mul, one_mul, inv_zpow'] at h ⊢
        linear_combination (((QK ^ (-m) : (PowerSeries (PowerSeries ℚ))ˣ) :
          PowerSeries (PowerSeries ℚ)) - 1) * h
      · simp only [map_sub, map_one, map_mul, swapVars_C, swapVars_X, map_C_qSer_zpow,
          one_mul] at h ⊢
        linear_combination (((QK ^ m : (PowerSeries (PowerSeries ℚ))ˣ) :
          PowerSeries (PowerSeries ℚ)) - 1) * h
    have hone : ∀ (n : ℤ) (e : ℤ → ℤ),
        zprod (fun z => factor (1 : ℚˣ) c (e z)) n = factor (1 : ℚˣ) c 0 ^ n := fun n e => by
      have he : ∀ z, factor (1 : ℚˣ) c (e z) = factor (1 : ℚˣ) c 0 * 1 := fun z => by
        ext1
        simp [factor]
      simp only [he, zprod_const_mul]
      cases n <;> simp [zprod]
    have hval : ∀ (g : (PowerSeries (PowerSeries ℚ))ˣ),
        swapVars (g : PowerSeries (PowerSeries ℚ)) = ((Units.map ((swapVars :
          PowerSeries (PowerSeries ℚ) →+* PowerSeries (PowerSeries ℚ)) :
          PowerSeries (PowerSeries ℚ) →* PowerSeries (PowerSeries ℚ)) g :
            (PowerSeries (PowerSeries ℚ))ˣ) : PowerSeries (PowerSeries ℚ)) := fun g => rfl
    simp only [weight, map_mul, map_pow, swapVars_C, swapVars_X, hval, map_zprod, hfac,
      zprod_const_mul, hone, one_zpow, Units.val_one, one_mul, Units.val_mul, hGm _ _ hl,
      map_C_qSer_zpow, PowerSeries.map_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hFz]
    simp only [map_val_zpow, hQK]
    ring

end HomogeneousBraid
