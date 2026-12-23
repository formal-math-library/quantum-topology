import Canon.Lemmas.Links2.Proofs.QuantumAffine.LogDerivative
import Canon.Lemmas.Links2.Proofs.QuantumLoop.Action
import Canon.Lemmas.QuantumAffine.RankOne.Modules
import Canon.QuantumGroup.CartanSlTwo

/-!
# The relations of the quantum loop algebra of `sl₂`

`QuantumAffine.RankOne.SlTwoRelations` lists the relations of the quantum loop algebra of `sl₂`
between the modes of the two currents `x^±(z)`, the modes of the two Cartan series `ψ^±(z)` and
elements `h r`. The official relations `Published2.QuantumLoop.CurrentRelations` are between the
currents and the Cartan series. Over a field of characteristic zero and for `q` different from its
inverse the relations of the proofs hold for some elements `h r` exactly when the official ones do,
and then the `h r` with `r ≠ 0` are unique: they are the coefficients of the logarithms of the two
Cartan series.

## Main results

* `exists_slTwoRelations_iff`: the two systems of relations.
* `imag_unique`: the elements `h r`.
-/

open Finset QuantumAffine QuantumAffine.RankOne QuantumGroup Published2.QuantumLoop

namespace Published2.Links.SlTwoRelations

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The exchange relation of a series in one direction, read in that direction. -/
theorem exchange_direction {t : Kˣ} {ψ x : ℤ → A} (h : ExchangeRelation (t : K) ψ x) (ε : ℤˣ)
    (hψ : ∀ k, (ε : ℤ) * k < 0 → ψ k = 0) :
    (∀ l : ℤ, ψ 0 * x (ε * l) = ((t ^ (ε : ℤ) : Kˣ) : K) • (x (ε * l) * ψ 0)) ∧
      ∀ (n : ℕ) (l : ℤ), ψ (ε * (n + 1 : ℕ)) * x (ε * l) -
        ((t ^ (ε : ℤ) : Kˣ) : K) • (ψ (ε * n) * x (ε * (l + 1))) =
          ((t ^ (ε : ℤ) : Kˣ) : K) • (x (ε * l) * ψ (ε * (n + 1 : ℕ))) -
            x (ε * (l + 1)) * ψ (ε * n) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_mul, zpow_one, Nat.cast_succ] at hψ ⊢
    refine ⟨fun l => ?_, fun n l => ?_⟩
    · have := h (-1) l
      rw [neg_add_cancel, hψ (-1) (by decide), zero_mul, mul_zero, smul_zero, sub_zero,
        sub_eq_zero] at this
      exact this
    · have := h n l
      linear_combination (norm := module) this
  · have ht : ((t ^ (-1 : ℤ) : Kˣ) : K) * t = 1 := by
      rw [← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
    simp only [Units.val_neg, Units.val_one, neg_one_mul, Nat.cast_succ] at hψ ⊢
    set Q := ((t ^ (-1 : ℤ) : Kˣ) : K)
    refine ⟨fun l => ?_, fun n l => ?_⟩
    · have := congrArg (Q • ·) (h 0 (-l - 1))
      simp only [zero_add, hψ 1 (by decide), zero_mul, mul_zero, smul_zero, sub_zero,
        sub_add_cancel, smul_sub, smul_smul, ht, one_smul] at this
      linear_combination (norm := module) -this
    · have := congrArg (Q • ·) (h (-(n + 1)) (-(l + 1)))
      simp only [smul_sub, smul_smul, ht, one_smul] at this
      rw [show -((n : ℤ) + 1) + 1 = -n by ring, show -(l + 1) + 1 = -l by ring] at this
      linear_combination (norm := module) -this

/-- The Cartan currents with the given modes. The coefficients that have no mode are zero. -/
def cartan (ψp ψm : ℕ → A) (s : ℤˣ) (_ : Fin 1) (k : ℤ) : A :=
  if s = 1 then if 0 ≤ k then ψp k.toNat else 0 else if k ≤ 0 then ψm (-k).toNat else 0

/-- The raising and the lowering current. -/
def root (xp xm : ℤ → A) (s : ℤˣ) (_ : Fin 1) : ℤ → A := if s = 1 then xp else xm

variable {q : Kˣ} {xp xm h : ℤ → A} {ψp ψm : ℕ → A}

/-- The modes of the first Cartan series. -/
theorem cartan_one (i : Fin 1) (n : ℕ) : cartan ψp ψm 1 i n = ψp n := by
  rw [cartan, if_pos rfl, if_pos n.cast_nonneg, Int.toNat_natCast]

/-- The modes of the second Cartan series. -/
theorem cartan_neg_one (i : Fin 1) (n : ℕ) : cartan ψp ψm (-1) i (-n) = ψm n := by
  rw [cartan, if_neg (by decide), if_pos (neg_nonpos.2 n.cast_nonneg), neg_neg, Int.toNat_natCast]

/-- The zero mode of the first Cartan series. -/
theorem cartan_one_zero (i : Fin 1) : cartan ψp ψm 1 i 0 = ψp 0 := cartan_one i 0

/-- The zero mode of the second Cartan series. -/
theorem cartan_neg_one_zero (i : Fin 1) : cartan ψp ψm (-1) i 0 = ψm 0 := cartan_neg_one i 0

/-- The scalars of the exchange relations for `sl₂`. -/
theorem scalar_eq (s : ℤˣ) (i j : Fin 1) :
    (q ^ CartanDatum.slTwo.d i) ^ ((s : ℤ) * CartanDatum.slTwo.cartan i j) =
      q ^ (2 * (s : ℤ)) := by
  obtain rfl := Subsingleton.elim i j
  rw [CartanDatum.slTwo.cartan_diag, mul_comm, show CartanDatum.slTwo.d i = 1 from rfl, pow_one]

/-- The logarithms of the Cartan series complete the official relations to those of the proofs. -/
theorem exists_slTwoRelations [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (H : CurrentRelations CartanDatum.slTwo q (cartan ψp ψm) (root xp xm)) :
    ∃ h, SlTwoRelations (q : K) xp xm h ψp ψm := by
  have hunit : ∀ ε : ℤˣ, IsUnit (cartan ψp ψm ε 0 (ε * (0 : ℕ))) := fun ε => by
    rw [Nat.cast_zero, mul_zero]
    exact ⟨⟨_, _, H.psi_zero_mul ε 0, by simpa using H.psi_zero_mul (-ε) 0⟩, rfl⟩
  choose a ha using fun ε : ℤˣ => exists_logDeriv (K := K)
    (S := fun n : ℕ => cartan ψp ψm ε 0 (ε * n)) (hunit ε)
  set b : ℤ → A := fun r => a (if 0 < r then 1 else -1) (r.natAbs - 1) with hb
  have hb1 : ∀ n : ℕ, b ((n + 1 : ℕ) : ℤ) = a 1 n := fun n => by
    simp only [hb]
    rw [if_pos (by positivity)]
    rfl
  have hb2 : ∀ n : ℕ, b (-((n + 1 : ℕ) : ℤ)) = a (-1) n := fun n => by
    simp only [hb]
    rw [if_neg (by omega), Int.natAbs_neg]
    rfl
  have hbε : ∀ (ε : ℤˣ) (n : ℕ), b (ε * (n + 1 : ℕ)) = a ε n := fun ε n => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, one_mul, hb1]
    · rw [Units.val_neg, Units.val_one, neg_one_mul, hb2]
  -- the modes commute with everything that commutes with the Cartan modes
  have hcomm : ∀ {y : A} (hy : ∀ ε k, Commute y (cartan ψp ψm ε 0 k)) (r : ℤ), Commute y (b r) :=
    fun hy r => commute_logDeriv (hunit _) (ha _) (fun n => hy _ _) _
  have hbψ : ∀ r ε k, Commute (b r) (cartan ψp ψm ε 0 k) := fun r ε k =>
    (hcomm (fun δ l => H.psi_comm ε δ 0 0 k l) r).symm
  have hbb : ∀ r t, Commute (b r) (b t) := fun r t => hcomm (hbψ r) t
  have hbx : ∀ (s : ℤˣ) (r l : ℤ), r ≠ 0 → b r * root xp xm s 0 l - root xp xm s 0 l * b r =
      ((((q ^ (2 * (s : ℤ))) ^ r : Kˣ) : K) - (((q ^ (2 * (s : ℤ))) ^ r : Kˣ) : K)⁻¹) •
        root xp xm s 0 (l + r) := by
    intro s r l hr
    obtain ⟨ε, n, rfl⟩ : ∃ (ε : ℤˣ) (n : ℕ), r = ε * (n + 1 : ℕ) := by
      rcases lt_or_gt_of_ne hr with h | h
      · exact ⟨-1, (-r - 1).toNat, by rw [Units.val_neg, Units.val_one]; omega⟩
      · exact ⟨1, (r - 1).toNat, by rw [Units.val_one]; omega⟩
    obtain ⟨h0, h1⟩ := exchange_direction (H.psi_x ε s 0 0) ε fun k hk => H.psi_eq_zero 0 hk
    have hεε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have key := commutator_of_exchange (S := fun n : ℕ => cartan ψp ψm ε 0 (ε * n))
      (X := fun l => root xp xm s 0 (ε * l)) (by simpa using h0) h1 (Units.ne_zero _) (hunit ε)
      (ha ε) n (ε * l)
    rw [hbε]
    simp only [mul_add, ← mul_assoc, hεε, one_mul, scalar_eq] at key
    rw [key]
    rw [zpow_mul _ (ε : ℤ), zpow_natCast, Units.val_pow_eq_pow_val]
  have hr0 : ∀ r : ℤ, r ≠ 0 → ((q : K) - (q : K)⁻¹) * r ≠ 0 := fun r hr =>
    mul_ne_zero hq (Int.cast_ne_zero.2 hr)
  refine ⟨fun r => (((q : K) - (q : K)⁻¹) * r)⁻¹ • b r,
    { plus_comm := fun s t => ?_
      minus_comm := fun s t => ?_
      plus_minus_comm := fun s t => ?_
      imag_comm := fun r s => ((hbb r s).smul_left _).smul_right _
      imag_plus_comm := fun r s => ?_
      imag_minus_comm := fun r s => ?_
      minus_zero_mul_plus_zero := ?_
      plus_zero_lowering := fun l => ?_
      plus_zero_raising := fun l => ?_
      natCast_smul_plus := fun s => ?_
      natCast_smul_minus := fun s => ?_
      imag_lowering := fun r l hr => ?_
      imag_raising := fun r l hr => ?_
      lowering_exchange := fun a l => ?_
      raising_exchange := fun a l => ?_
      commutator := fun a b => ?_ }⟩
  · simpa only [cartan_one] using H.psi_comm 1 1 0 0 s t
  · simpa only [cartan_neg_one] using H.psi_comm (-1) (-1) 0 0 (-s) (-t)
  · simpa only [cartan_one, cartan_neg_one] using H.psi_comm 1 (-1) 0 0 s (-t)
  · simpa only [cartan_one] using (hbψ r 1 s).smul_left _
  · simpa only [cartan_neg_one] using (hbψ r (-1) (-s)).smul_left _
  · simpa only [neg_neg, cartan_one_zero, cartan_neg_one_zero] using H.psi_zero_mul (-1) 0
  · have := (exchange_direction (H.psi_x 1 (-1) 0 0) 1 fun k hk => H.psi_eq_zero 0 hk).1 l
    rw [scalar_eq] at this
    simpa [cartan_one_zero, root, zpow_neg] using this
  · have := (exchange_direction (H.psi_x 1 1 0 0) 1 fun k hk => H.psi_eq_zero 0 hk).1 l
    rw [scalar_eq] at this
    simpa [cartan_one_zero, root] using this
  · have := ha 1 s
    simp only [Units.val_one, one_mul, cartan_one] at this
    rw [this]
    refine sum_congr rfl fun t _ => ?_
    rw [hb1, smul_mul_assoc, smul_smul, Int.cast_natCast, mul_inv_cancel₀, one_smul]
    exact mod_cast hr0 (t + 1 : ℕ) (by omega)
  · have := ha (-1) s
    simp only [Units.val_neg, Units.val_one, neg_one_mul, cartan_neg_one] at this
    rw [this]
    refine sum_congr rfl fun t _ => ?_
    rw [hb2, smul_mul_assoc, smul_smul, Int.cast_neg, Int.cast_natCast, mul_neg, ← neg_mul, neg_sub,
      mul_inv_cancel₀, one_smul]
    have := hr0 (-(t + 1 : ℕ)) (by omega)
    rwa [Int.cast_neg, Int.cast_natCast, mul_neg, ← neg_mul, neg_sub] at this
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    refine (congrArg _ (hbx (-1) r l hr)).trans ?_
    rw [smul_smul]
    refine congrArg (· • xm (l + r)) ?_
    simp only [Units.val_neg, Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, mul_neg, mul_one, zpow_neg, zpow_ofNat, inv_zpow, inv_inv]
    ring
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    refine (congrArg _ (hbx 1 r l hr)).trans ?_
    rw [smul_smul]
    refine congrArg (· • xp (l + r)) ?_
    simp only [Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, mul_one,
      zpow_ofNat, inv_zpow]
    ring
  · have := H.x_x (-1) 0 0 a l
    rw [scalar_eq] at this
    simpa [root, zpow_neg] using this
  · have := H.x_x 1 0 0 a l
    rw [scalar_eq] at this
    simpa [root] using this
  · have := H.commutator 0 a b
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, pow_one, Units.val_inv_eq_inv_val] at this
    exact this

/-- The exchange relations of the Cartan currents with the lowering current. -/
theorem exchange_lowering [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (H : SlTwoRelations (q : K) xp xm h ψp ψm) (s : ℤˣ) (i : Fin 1) :
    ExchangeRelation (((q ^ 2)⁻¹ : Kˣ) : K) (cartan ψp ψm s i) xm := by
  have hinv : ψp 0 * ψm 0 = 1 := (H.plus_minus_comm 0 0).eq.trans H.minus_zero_mul_plus_zero
  let f := Algebra.lmul K A
  have hf : Function.Injective f := Algebra.lmul_injective
  have e := (Links.QuantumLoop.exchangeRelations_iff_of_inverse _
    (fun _ => (map_mul f _ _).symm.trans ((congrArg f hinv).trans (map_one f)))
    (fun _ => (map_mul f _ _).symm.trans
      ((congrArg f H.minus_zero_mul_plus_zero).trans (map_one f))) _ _).1
    ((H.map f).exchangeRelations (by rw [← map_mul, hinv, map_one]) hq) s ()
  have hc : ∀ k, Links.QuantumLoop.cartanCurrent (Sum.elim (fun x : Unit × ℕ => f (ψp x.2))
      fun x => f (ψm x.2)) s () k = f (cartan ψp ψm s i k) := fun k => by
    simp only [Links.QuantumLoop.cartanCurrent, cartan, apply_ite f, map_zero]
    rfl
  have ht : q ^ (-((slTwoSymmetriser () : ℤ) * slTwoCartan () ())) = (q ^ 2)⁻¹ := by
    rw [zpow_neg]
    rfl
  intro k l
  have := e k l
  rw [hc, hc, ht] at this
  exact hf (by simpa only [map_sub, map_smul, map_mul] using this)

/-- The exchange relations of the Cartan currents with the raising current. -/
theorem exchange_raising [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (H : SlTwoRelations (q : K) xp xm h ψp ψm) (s : ℤˣ) (i : Fin 1) :
    ExchangeRelation ((q ^ 2 : Kˣ) : K) (cartan ψp ψm s i) xp := by
  have H' : SlTwoRelations ((q⁻¹ : Kˣ) : K) xm xp (fun r => -h r) ψp ψm := by
    rw [Units.val_inv_eq_inv_val]
    exact H.dual
  have := exchange_lowering (q := q⁻¹) (by
    rw [Units.val_inv_eq_inv_val, inv_inv, ← neg_sub]
    exact neg_ne_zero.2 hq) H' s i
  rwa [inv_pow, inv_inv] at this

/-- The relations of the proofs contain the official ones. -/
theorem currentRelations [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (H : SlTwoRelations (q : K) xp xm h ψp ψm) :
    CurrentRelations CartanDatum.slTwo q (cartan ψp ψm) (root xp xm) where
  psi_eq_zero {s k} i hk := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (if_pos rfl).trans (if_neg (by simpa using hk))
    · exact (if_neg (by decide)).trans (if_neg (by simpa using hk))
  psi_zero_mul s i := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [cartan_one_zero, cartan_neg_one_zero, (H.plus_minus_comm 0 0).eq,
        H.minus_zero_mul_plus_zero]
    · rw [neg_neg, cartan_one_zero, cartan_neg_one_zero, H.minus_zero_mul_plus_zero]
  psi_comm s t i j k l := by
    unfold cartan
    split_ifs <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ |
      exact H.plus_comm _ _ | exact H.minus_comm _ _ | exact H.plus_minus_comm _ _ |
      exact (H.plus_minus_comm _ _).symm
  psi_x ε s i j := by
    rw [scalar_eq]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact exchange_raising hq H ε i
    · rw [Units.val_neg, Units.val_one, mul_neg, mul_one, zpow_neg]
      exact exchange_lowering hq H ε i
  x_x s i j k l := by
    rw [scalar_eq]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [root] using H.raising_exchange k l
    · simpa [root, zpow_neg] using H.lowering_exchange k l
  commutator i k l := by
    rw [show CartanDatum.slTwo.d i = 1 from rfl, pow_one, Units.val_inv_eq_inv_val]
    exact H.commutator k l
  commute_of_ne {i j} hij := absurd (Subsingleton.elim i j) hij
  serre s i j hij := absurd (Subsingleton.elim i j) hij

/-- **The relations of the quantum loop algebra of `sl₂`.** The relations of the proofs hold for
some elements `h r` exactly when the currents satisfy the official relations. -/
theorem exists_slTwoRelations_iff [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0) :
    (∃ h, SlTwoRelations (q : K) xp xm h ψp ψm) ↔
      CurrentRelations CartanDatum.slTwo q (cartan ψp ψm) (root xp xm) :=
  ⟨fun ⟨_, H⟩ => currentRelations hq H, exists_slTwoRelations hq⟩

/-- The elements `h r` with `r ≠ 0` are determined by the Cartan series. -/
theorem imag_unique [CharZero K] (hq : (q : K) - (q : K)⁻¹ ≠ 0) {h' : ℤ → A}
    (H : SlTwoRelations (q : K) xp xm h ψp ψm) (H' : SlTwoRelations (q : K) xp xm h' ψp ψm) {r : ℤ}
    (hr : r ≠ 0) : h r = h' r := by
  have hinv : ψp 0 * ψm 0 = 1 := (H.plus_minus_comm 0 0).eq.trans H.minus_zero_mul_plus_zero
  have hinv' := H.minus_zero_mul_plus_zero
  have hsmul : ∀ {h : ℤ → A} {ψ : ℕ → A} {w : K} {g : ℕ → ℤ},
      (∀ s : ℕ, (s : K) • ψ s = ∑ t ∈ range s, (w * (t + 1 : ℕ)) • (h (g t) * ψ (s - 1 - t))) →
        ∀ s : ℕ, (s : K) • ψ s =
          ∑ t ∈ range s, ((w * (t + 1 : ℕ)) • h (g t)) * ψ (s - 1 - t) := fun h s =>
    (h s).trans (sum_congr rfl fun t _ => (smul_mul_assoc _ _ _).symm)
  have hn : ∀ n : ℕ, ((n + 1 : ℕ) : K) ≠ 0 := fun n => Nat.cast_ne_zero.2 n.succ_ne_zero
  rcases lt_or_gt_of_ne hr with hr | hr
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = -(n + 1 : ℕ) := ⟨(-r - 1).toNat, by omega⟩
    refine smul_right_injective A (mul_ne_zero ?_ (hn n)) (logDeriv_unique (S := ψm)
      ⟨⟨_, _, hinv', hinv⟩, rfl⟩ (hsmul H.natCast_smul_minus) (hsmul H'.natCast_smul_minus) n)
    rw [← neg_sub]
    exact neg_ne_zero.2 hq
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n + 1 : ℕ) := ⟨(r - 1).toNat, by omega⟩
    exact smul_right_injective A (mul_ne_zero hq (hn n)) (logDeriv_unique (S := ψp)
      ⟨⟨_, _, hinv, hinv'⟩, rfl⟩ (hsmul H.natCast_smul_plus) (hsmul H'.natCast_smul_plus) n)

end Published2.Links.SlTwoRelations
