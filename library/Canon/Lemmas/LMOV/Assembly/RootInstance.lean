/-
The setting at a root of unity in the field `ℚ(a, q)`.
-/
import Canon.Lemmas.LMOV.Assembly.Moebius
import Canon.Lemmas.LMOV.Assembly.RootSetting
import Canon.Lemmas.LMOV.Configuration.Induction.Bound
import Canon.Lemmas.LMOV.Configuration.Induction.Congruence
import Canon.Lemmas.LMOV.Congruence.LocalExists

/-!
# The root settings exist

At every root of unity in `q` of order `N` not dividing `2` the setting with `s = q` and `v = a⁻¹`
over the local ring in `ℚ(a, q)` is a root setting, and the bounds on the cumulants of
configurations hold in it.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.isRootSetting_localSetting`: the conditions of a root setting.
* `LMOV.Assembly.exists_rootSetting`: the settings at the roots of unity in `ℚ(a, q)`.
-/

noncomputable section

namespace LMOV.Assembly

open Congruence Configuration HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Finset

/-- The two base changes of the Hecke algebra agree in the seminormal representation. -/
theorem seminormalRep_mapHk {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (s : Rˣ)
    (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))
    (ht' : Admissible (Units.map (f : R →* K) s ^ 2)) (m : ℕ) (x : Hk s m) :
    seminormalRep ht' m (mapHk f s m x) = seminormalRep ht m (mapUnit f (s ^ 2) m x) := by
  have key : ∀ {t' : Kˣ} (_ : Units.map (f : R →* K) (s ^ 2) = t') (h' : Admissible t')
      (G : Hk s m →+* HeckeAlgebraB K ((t' : K) - 1) (t' : K) m)
      (_ : ∀ i, G (T _ _ i) = T _ _ i)
      (_ : ∀ r, G (algebraMap R _ r) = algebraMap K _ (f r)),
      seminormalRep h' m (G x) = seminormalRep ht m (mapUnit f (s ^ 2) m x) := by
    rintro t' rfl h' G hT hr
    rw [show G = mapUnit f (s ^ 2) m from RingHom.ext fun y => by
      induction y using HeckeAlgebraB.induction_on with
      | scalar r => rw [hr, mapUnit_algebraMap]
      | gen i => rw [hT, mapUnit_T]
      | add y z hy hz => rw [map_add, map_add, hy, hz]
      | mul y z hy hz => rw [map_mul, map_mul, hy, hz]]
  exact key (map_pow _ s 2) ht' _ (mapHk_T f s m) (mapHk_algebraMap f s m)

section Local

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type} [Field K] [CharZero K]
  [DecidableEq YoungDiagram] {f : R →+* K} {s v : Rˣ} {n : ℕ} {ε : Rˣ}

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] [Algebra ℚ R] in
/-- The difference `e` is a unit multiple of `[n]`. -/
theorem exists_unit_skeinE_eq (hs : IsRootParam s n (ε : R)) :
    ∃ u : Rˣ, skeinE s n = u * qnum (s ^ 2) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  refine ⟨hs.isUnit_z.unit * s⁻¹ ^ (m + 1 - 1), ?_⟩
  rw [skeinE_eq_mul, bundleNum, Units.val_mul, IsUnit.unit_spec, mul_assoc]

/-- The power sum of fewer than `n` strands has coefficients in the ring. -/
theorem exists_powerSum_lt (hs : IsRootParam s n (ε : R))
    (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))
    (ht' : Admissible (Units.map (f : R →* K) s ^ 2)) {g : ℕ} (hg : 0 < g) (hgn : g < n) :
    ∃ y : Hk s g, ∀ ν : YoungDiagram, ν.card = g →
      Matrix.blockTrace (seminormalRep ht' g (mapHk f s g y)) Std.shape ν =
        (cycleCharacter g ν : K) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hν : ∀ ν : {ν // ν ∈ diagramsOfSize (m + 1)}, ν.1.card = m + 1 :=
    fun ν => mem_diagramsOfSize.1 ν.2
  choose y _ _ hy using fun ν => exists_shapeElt s f ht (hν ν)
  refine ⟨∑ ν, (algebraMap ℚ R (cycleCharacter (m + 1) ν.1) *
    Ring.inverse (hookScalar s ν.1)) • y ν, fun μ hμ => ?_⟩
  have hq : ∀ q : ℚ, f (algebraMap ℚ R q) = (q : K) := fun q =>
    eq_ratCast (f.comp (algebraMap ℚ R)) q
  rw [seminormalRep_mapHk f s ht ht']
  simp only [map_sum, mapUnit_smul, map_smul, Matrix.blockTrace, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [Fintype.sum_eq_single ⟨μ, mem_diagramsOfSize.2 hμ⟩ fun ν hne => ?_]
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ⟨μ, mem_diagramsOfSize.2 hμ⟩ μ, if_pos rfl,
      ← hq, ← map_mul, mul_assoc, Ring.inverse_mul_cancel _ (hs.isUnit_hookScalar s
        (lt_of_eq_of_lt hμ hgn)), mul_one]
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ν μ,
      if_neg fun h => hne (Subtype.ext h.symm), mul_zero]

/-- **The conditions of a root setting** hold at a root parameter. -/
theorem isRootSetting_localSetting (hf : Function.Injective f)
    (hs : IsRootParam s n (ε : R)) (hv : IsUnit (1 - (v : R) ^ 2))
    (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))
    (ht' : Admissible (Units.map (f : R →* K) s ^ 2)) (he : skeinE s n ≠ 0)
    (hv' : (f v ^ n) ^ 2 ≠ 1)
    (hmem : ∀ x : K, ∃ (a : ℕ) (r : R), f (skeinE s n) ^ a * x = f r)
    {X : Hk s n} (hX : IsPowerSumElt s f ht n X) :
    IsRootSetting f (localSetting s v n (ε : R) X) ε ht' where
  standard := isStandard_localSetting hs hv
  levelOne_standard := Setting.levelOne_isStandard _ _ ((map_ne_zero_iff f hf).2 he) hv'
  injective := hf
  e_ne_zero := he
  exists_mul_mem := hmem
  n_pos := Nat.zero_lt_of_lt hs.two_le
  sign_sq := Units.ext (by simpa [sq] using hs.mul_self)
  dvd_sub := by
    obtain ⟨u, hu⟩ := exists_unit_skeinE_eq hs
    change skeinE s n ∣ ((s ^ n : Rˣ) : R) - ε
    rw [hu, Units.mul_left_dvd, Units.val_pow_eq_pow_val]
    exact hs.dvd_pow_sub
  weight_eq := (Units.val_pow_eq_pow_val ε (n - 1)).symm
  blockTrace_deco ν hν := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
    change Matrix.blockTrace (seminormalRep ht' (m + 1) (mapHk f s (m + 1) (skeinZ s • X)))
      Std.shape ν = f (skeinE s (m + 1)) * _
    rw [seminormalRep_mapHk f s ht ht', mapUnit_smul, map_smul]
    simp only [Matrix.blockTrace, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    rw [skeinE_eq_mul, map_mul, mul_assoc]
    exact congrArg _ (hX.blockTrace_eq ν hν)
  exists_small g hg hgn :=
    exists_powerSum_lt hs ht ht' (Nat.pos_of_dvd_of_pos hg (Nat.zero_lt_of_lt hs.two_le)) hgn

omit [Algebra ℚ R] [CharZero K] [DecidableEq YoungDiagram] in
/-- The bounds on the cumulants of configurations follow from the local identities. -/
theorem hasKhatBounds_of_hasLocal {P : Setting R} (hn : 0 < P.n) (hP : P.IsStandard)
    (he : f (skeinE P.s P.n) ≠ 0) (hv : (f P.v ^ P.n) ^ 2 ≠ 1) {ys ym : Hk P.s (P.n + P.n)}
    {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n} (hL : P.HasLocal ys ym ya ya' yf yf') :
    HasKhatBounds f P where
  ordinary _ _ hC hN h := Config.dvd_khat_of_ordinary hP hL hC hN subset_rfl h
  allMarked _ _ hC hN h hne :=
    Config.exists_khat_eq_levelOne hn hP hL he hv hC hN subset_rfl h hne

end Local

section RootRing

open Homfly MvPolynomial

/-- The powers of `q` are not one in the field. -/
theorem rootQ_pow_ne_one {m : ℕ} (hm : 0 < m) : (AQField.q : AQField) ^ m ≠ 1 := fun h => by
  have h' : Polynomial.aeval (AQField.q : AQField) ((Polynomial.X : Polynomial ℚ) ^ m) =
      Polynomial.aeval (AQField.q : AQField) (1 : Polynomial ℚ) := by simpa using h
  simpa [hm.ne'] using congrArg Polynomial.natDegree (AQField.aeval_q_injective h')

/-- The powers of `a` are not one in the field. -/
theorem rootA_pow_ne_one {m : ℕ} (hm : 0 < m) : (AQField.a : AQField) ^ m ≠ 1 := fun h => by
  have h' : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0 ^ m) =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField 1 := by
    simpa [AQField.a, AQField.var] using h
  simpa [hm.ne'] using congrArg totalDegree (algebraMap_AQField_injective h')

variable (N : ℕ) [NeZero N]

/-- The difference `1 - a⁻²` is a unit of the ring. -/
theorem isUnit_one_sub_rootA :
    IsUnit (1 - (((rootA N)⁻¹ : (rootRing N)ˣ) : rootRing N) ^ 2) := by
  have h : ¬rootPoly N ∣ (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) := fun h => by
    have h1 := map_dvd (aeval (![2, Polynomial.X] : Fin 2 → Polynomial ℚ)) h
    have h2 : aeval (![2, Polynomial.X] : Fin 2 → Polynomial ℚ) (rootPoly N) =
        Polynomial.cyclotomic N ℚ := by
      rw [rootPoly, qPoly, ← Polynomial.aeval_algHom_apply, aeval_X]
      simp
    rw [h2] at h1
    have h3 : IsUnit (aeval (![2, Polynomial.X] : Fin 2 → Polynomial ℚ)
        (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ)) := by
      simp only [map_sub, map_pow, aeval_X, map_one, Matrix.cons_val_zero]
      rw [show (2 : Polynomial ℚ) ^ 2 - 1 = Polynomial.C 3 by rw [map_ofNat]; norm_num,
        Polynomial.isUnit_C]
      norm_num
    exact (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)).not_isUnit
      (isUnit_of_dvd_unit h1 h3)
  obtain ⟨w, hw⟩ := (isUnit_rootMap_iff N).2 h
  refine ⟨(rootA N)⁻¹ ^ 2 * w, ?_⟩
  rw [Units.val_mul, hw, Units.val_pow_eq_pow_val, map_sub, map_pow, map_one, mul_sub, mul_one,
    ← mul_pow, show rootMap N (X 0) = (rootA N : rootRing N) from rfl, Units.inv_mul, one_pow]

/-- Every element of the field is in the ring after a multiplication by a power of a nonzero
element of the maximal ideal. -/
theorem exists_pow_mul_eq {e : rootRing N} (he : e ≠ 0) (hu : ¬IsUnit e) (x : AQField) :
    ∃ (a : ℕ) (r : rootRing N), (e : AQField) ^ a * x = r := by
  obtain ⟨p, d, hd, hx⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) x
  have hd0 : rootMap N d ≠ 0 := fun h => nonZeroDivisors.ne_zero hd
    (algebraMap_AQField_injective (by simpa using congrArg Subtype.val h))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (rootRing N)
  obtain ⟨i, u, hi⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible he hϖ
  obtain ⟨j, u', hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hϖ
  have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h => hu (by simp [hi, h])
  obtain ⟨c, hc⟩ : rootMap N d ∣ e ^ j := by
    rw [hj, hi, mul_pow, ← pow_mul, ← Units.val_pow_eq_pow_val, Units.dvd_mul_left,
      Units.mul_left_dvd]
    exact pow_dvd_pow ϖ (Nat.le_mul_of_pos_left j hi0)
  refine ⟨j, c * rootMap N p, ?_⟩
  have hc' := congrArg Subtype.val hc
  push_cast at hc' ⊢
  have hd' : algebraMap (MvPolynomial (Fin 2) ℚ) AQField d ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hd (algebraMap_AQField_injective (by simpa using h))
  rw [hc', coe_rootMap, coe_rootMap, ← hx]
  field_simp

/-- **The settings at the roots of unity:** with `s = q` and `v = a⁻¹`, and `n` the order of
`q²` at the roots of order `N`. -/
theorem exists_rootSetting [DecidableEq YoungDiagram] (h2 : ¬N ∣ 2) :
    ∃ (P : Setting (rootRing N)) (ε : (rootRing N)ˣ)
      (ht : Admissible
        (Units.map ((rootRing N).val.toRingHom : rootRing N →* AQField) P.s ^ 2)),
      P.s = rootQ N ∧ P.v = (rootA N)⁻¹ ∧ P.n = N / N.gcd 2 ∧
        IsRootSetting (rootRing N).val.toRingHom P ε ht ∧
        HasKhatBounds (rootRing N).val.toRingHom P := by
  classical
  set f := (rootRing N).val.toRingHom with hf'
  set n := N / N.gcd 2 with hn'
  have hn : 0 < n := Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  have hiff : ∀ k, N ∣ 2 * k ↔ n ∣ k := fun k => dvd_two_mul_iff (NeZero.pos N)
  have hs' := isRootParam_rootQ (N := N) hn h2 ((hiff n).2 dvd_rfl) fun k hk hkn h =>
    absurd (Nat.le_of_dvd hk ((hiff k).1 h)) (not_le.2 hkn)
  obtain ⟨ε, hε⟩ : ∃ ε : (rootRing N)ˣ, (ε : rootRing N) = if N ∣ n then 1 else -1 := by
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  rw [← hε] at hs'
  have hinj : Function.Injective f := Subtype.val_injective
  have ht := admissible_rootQ (N := N)
  have ht' : Admissible (Units.map (f : rootRing N →* AQField) (rootQ N) ^ 2) := by
    rw [← map_pow]
    exact ht
  have hv := isUnit_one_sub_rootA N
  have hef : f (skeinE (rootQ N) n) ≠ 0 := fun h => by
    have hq : f (skeinE (rootQ N) n) =
        ((AQField.q ^ n : AQFieldˣ) : AQField) - (((AQField.q ^ n)⁻¹ : AQFieldˣ) : AQField) := by
      rw [← map_rootQ N, ← map_pow, ← map_inv, skeinE, map_sub]
      rfl
    have h' : (AQField.q : AQField) ^ n - ((AQField.q : AQField) ^ n)⁻¹ = 0 := by
      rw [h, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at hq
      exact hq.symm
    refine rootQ_pow_ne_one (Nat.mul_pos two_pos hn) ?_
    rw [sub_eq_zero] at h'
    rw [two_mul, pow_add]
    nth_rw 2 [h']
    exact mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))
  have he : skeinE (rootQ N) n ≠ 0 := fun h => hef (by rw [h, map_zero])
  have hu : ¬IsUnit (skeinE (rootQ N) n) := fun h => by
    obtain ⟨u, hu⟩ := exists_unit_skeinE_eq hs'
    rw [hu, Units.isUnit_units_mul] at h
    have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
    have h1 : IsUnit ((qnum (rootQ N ^ 2) n : rootRing N) * ((rootQ N : rootRing N) ^ 2 - 1)) → ¬
        N ∣ 2 * n := fun hq hd => by
      rw [qnum_natCast, Units.val_pow_eq_pow_val, geom_sum_mul, ← pow_mul] at hq
      have := (isUnit_aeval_rootQ_iff hζ (f := Polynomial.X ^ (2 * n) - 1)).1 (by simpa using hq)
      exact this (by simp [(hζ.pow_eq_one_iff_dvd _).2 hd])
    exact h1 (h.mul (isUnit_rootQ_pow_sub_one (N := N) h2)) ((hiff n).2 dvd_rfl)
  have hv' : (f ((rootA N)⁻¹ : (rootRing N)ˣ) ^ n) ^ 2 ≠ 1 := fun h => by
    refine rootA_pow_ne_one (Nat.mul_pos hn two_pos) ?_
    have e := congrArg (· * (AQField.a : AQField) ^ (n * 2)) h
    have ha : f ((rootA N)⁻¹ : (rootRing N)ˣ) * (AQField.a : AQField) = 1 := by
      rw [show (AQField.a : AQField) = f (rootA N) from rfl, ← map_mul, Units.inv_mul, map_one]
    simp only [← pow_mul, ← mul_pow, ha, one_pow, one_mul] at e
    exact e.symm
  obtain ⟨X, hX, ys, ym, ya, ya', yf, yf', hL⟩ := exists_localSetting_hasLocal hinj ht hs' hv
  refine ⟨localSetting (rootQ N) (rootA N)⁻¹ n (ε : rootRing N) X, ε, ht', rfl, rfl, rfl,
    isRootSetting_localSetting hinj hs' hv ht ht' he hv'
      (exists_pow_mul_eq N he hu) hX,
    hasKhatBounds_of_hasLocal hn (isStandard_localSetting hs' hv) hef hv' hL⟩

end RootRing

end LMOV.Assembly

end
