/-
The quantum loop algebra is presented by the relations between currents.
-/
import Canon.Published2.QuantumLoop.Currents
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ExponentialExchange
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Hom
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# The relations between currents present the quantum loop algebra

* `Published2.QuantumLoop.CurrentRelations.map`: algebra maps preserve the relations.
* `Published2.QuantumLoop.currentRelations_phiGen_xgen`: the elements `φ^±_{i,k}` and `x^±_{i,k}` of
  the quantum loop algebra satisfy them.
* `Published2.QuantumLoop.CurrentRelations.existsUnique_algHom`: families with the relations come
  from exactly one algebra map out of the quantum loop algebra, for `q_i` of infinite order.
-/

namespace Published2.QuantumLoop

open QuantumGroup

section Map

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- Algebra maps preserve the exchange relation. -/
theorem ExchangeRelation.map {t : K} {ψ x : ℤ → A} (h : ExchangeRelation t ψ x) (f : A →ₐ[K] B) :
    ExchangeRelation t (fun k => f (ψ k)) fun k => f (x k) := fun k l => by
  simpa only [map_sub, map_mul, map_smul] using congrArg f (h k l)

/-- Algebra maps preserve the commutator relation. -/
theorem CommutatorRelation.map {v : Kˣ} {ψ x : ℤˣ → ℤ → A} (h : CommutatorRelation v ψ x)
    (f : A →ₐ[K] B) : CommutatorRelation v (fun s k => f (ψ s k)) fun s k => f (x s k) :=
  fun k l => by simpa only [map_sub, map_mul, map_smul] using congrArg f (h k l)

/-- Algebra maps preserve the Drinfeld–Serre sum. -/
theorem map_serreSum (f : A →ₐ[K] B) (v : Kˣ) (x y : ℤ → A) {m : ℕ} (k : Fin m → ℤ) (l : ℤ) :
    f (serreSum v x y k l) = serreSum v (fun r => f (x r)) (fun r => f (y r)) k l := by
  simp only [serreSum, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def]

/-- **Algebra maps preserve the relations of the quantum loop algebra.** -/
theorem CurrentRelations.map {I : Type*} {C : CartanDatum I} {q : Kˣ} {ψ x : ℤˣ → I → ℤ → A}
    (h : CurrentRelations C q ψ x) (f : A →ₐ[K] B) :
    CurrentRelations C q (fun s i k => f (ψ s i k)) fun s i k => f (x s i k) where
  psi_eq_zero i hk := by rw [h.psi_eq_zero i hk, map_zero]
  psi_zero_mul s i := by rw [← map_mul, h.psi_zero_mul, map_one]
  psi_comm s t i j k l := (h.psi_comm s t i j k l).map f
  psi_x ε s i j := (h.psi_x ε s i j).map f
  x_x s i j := (h.x_x s i j).map f
  commutator i := (h.commutator i).map f
  commute_of_ne hij k l := (h.commute_of_ne hij k l).map f
  serre s i j hij k l := by rw [← map_serreSum, h.serre s hij, map_zero]

end Map

open QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- **The generators of the quantum loop algebra satisfy its relations.** -/
theorem currentRelations_phiGen_xgen : CurrentRelations C q (phiGen C q) (xgen C q) := by
  have h := StatementNotions.MeromorphicTensor.loopRelations_algHom (C := C) (q := q) toLoop_cHalf
  refine ⟨fun i hk => phiGen_eq_zero i hk, fun s i => ?_, phiGen_comm, fun ε s i j k l => ?_,
    fun s i j k l => xgen_exchange s i j k l, fun i k l => xgen_commutator i k l,
    fun hij k l => xgen_commute_of_ne hij k l, fun s i j hij k l => serreExpr_xgen s hij k l⟩
  · rw [phiGen_zero, phiGen_zero, ← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel,
      zpow_zero, Units.val_one]
  · have e := h.exchange ε s i j k l
    simp only [qPow] at e
    unfold phiGen xgen
    linear_combination (norm := module) e

variable {ψ x : ℤˣ → I → ℤ → A}

/-- The unit `ψ^+_{i,0}`. -/
def CurrentRelations.unit (h : CurrentRelations C q ψ x) (i : I) : Aˣ where
  val := ψ 1 i 0
  inv := ψ (-1) i 0
  val_inv := h.psi_zero_mul 1 i
  inv_val := by simpa using h.psi_zero_mul (-1) i

/-- The powers of the unit `ψ^+_{i,0}` with exponents `1` and `-1`. -/
theorem CurrentRelations.unit_zpow (h : CurrentRelations C q ψ x) (u : ℤˣ) (i : I) :
    ((h.unit i ^ (u : ℤ) : Aˣ) : A) = ψ u i 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, zpow_one]; rfl
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl

/-- The families have the relations from which the Cartan generators are obtained. -/
theorem CurrentRelations.loopRelations (h : CurrentRelations C q ψ x) :
    LoopRelations C q h.unit x ψ where
  k_comm i j := Units.ext (h.psi_comm 1 1 i j 0 0).eq
  k_x s i j r := by
    have e := h.psi_x 1 s i j (-1) r
    rw [neg_add_cancel, h.psi_eq_zero (s := 1) (k := -1) i (by simp), zero_mul, mul_zero, smul_zero,
      sub_zero, sub_eq_zero] at e
    exact e
  φ_zero u i := (h.unit_zpow u i).symm
  φ_eq_zero u i n hn := h.psi_eq_zero i hn
  k_φ u i j n := h.psi_comm 1 u i j 0 n
  φ_comm u u' i j n m := h.psi_comm u u' i j n m
  exchange u s i j n l := by
    have e := h.psi_x u s i j n l
    simp only [qPow]
    linear_combination (norm := module) e
  x_comm i r l := h.commutator i r l
  x_ne i j hij r l := h.commute_of_ne hij r l
  x_exchange s i j r l := h.x_x s i j r l
  serre s i j hij := by
    have e := h.serre s hij (fun _ => 0) 0
    simp only [serreSum, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero,
      false_or] at e
    refine (quantizedEnveloping.sum_range_serre_eq_zero_iff _ _ _ _).1 ((Finset.sum_congr rfl
      fun t ht => ?_).trans e)
    rw [min_eq_left (Finset.mem_range_succ_iff.1 ht)]
    rfl

/-- Commuting exponents are determined by the coefficients of the exponential. -/
theorem eq_of_expCoeff_eq {b c : ℕ → A} (hb : ∀ i j, Commute (b i) (b j))
    (hc : ∀ i j, Commute (c i) (c j)) (h : ∀ n, expCoeff b n = expCoeff c n) {n : ℕ} (hn : n ≠ 0) :
    b n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ a : ℕ → A, (∀ i j, Commute (a i) (a j)) → (n : ℂ) • expCoeff a n =
        (n : ℂ) • a n + ∑ p ∈ Finset.range n, (p : ℂ) • (a p * expCoeff a (n - p)) := fun a ha => by
      rw [StatementNotions.MeromorphicTensor.natCast_smul_expCoeff ha,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, add_comm]
      simp [expCoeff]
    have e := (key b hb).symm.trans ((congrArg ((n : ℂ) • ·) (h n)).trans (key c hc))
    rw [Finset.sum_congr rfl fun p hp => ?_, add_left_inj] at e
    · exact smul_right_injective A (Nat.cast_ne_zero.2 hn) e
    · rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · rw [ih p (Finset.mem_range.1 hp) hp0, h]

/-- An algebra map out of the quantum loop algebra is determined by the elements `φ^±_{i,k}` and
`x^±_{i,k}`, for `q_i ≠ q_i⁻¹`. -/
theorem algHom_ext_phiGen (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {f g : QuantumLoop C q →ₐ[ℂ] A} (hφ : ∀ s i k, f (phiGen C q s i k) = g (phiGen C q s i k))
    (hx : ∀ s i k, f (xgen C q s i k) = g (xgen C q s i k)) : f = g := by
  have hk : ∀ (s : ℤˣ) i, f ((kgen C q i ^ (s : ℤ) : (QuantumLoop C q)ˣ) : QuantumLoop C q) =
      g ((kgen C q i ^ (s : ℤ) : (QuantumLoop C q)ˣ) : QuantumLoop C q) := fun s i => by
    rw [← phiGen_zero, hφ]
  refine algHom_ext hx (fun i r => ?_) fun i => by simpa using hk 1 i
  obtain ⟨s, m, rfl⟩ : ∃ (s : ℤˣ) (m : ℕ), r = (s : ℤ) * m := by
    rcases Int.eq_nat_or_neg r with ⟨m, rfl | rfl⟩
    exacts [⟨1, m, by simp⟩, ⟨-1, m, by simp⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  set δ := ((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) with hδ
  have hδ0 : δ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) (hq i)
  have hc : ∀ (u : QuantumLoop C q →ₐ[ℂ] A) (a b : ℕ),
      Commute (u (δ • hgen C q i ((s : ℤ) * a))) (u (δ • hgen C q i ((s : ℤ) * b))) := fun u a b =>
    (((hgen_comm i i _ _).smul_left δ).smul_right δ).map u
  have h := eq_of_expCoeff_eq (hc f) (hc g) (fun n => ?_) hm
  · rw [map_smul, map_smul] at h
    exact smul_right_injective A hδ0 h
  · have e := hφ s i ((s : ℤ) * n)
    have hs : (s : ℤ) * ((s : ℤ) * n) = n := by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rw [phiGen_eq_expCoeff s i (by omega), map_mul, map_mul, map_expCoeff, map_expCoeff, hk, hs,
      Int.toNat_natCast] at e
    exact ((Units.isUnit (kgen C q i ^ (s : ℤ))).map g).mul_left_cancel e

/-- **The relations between currents present the quantum loop algebra.**  For `q_i` of infinite
order, families with the relations are the images of `φ^±_{i,k}` and `x^±_{i,k}` under exactly one
algebra map. -/
theorem CurrentRelations.existsUnique_algHom (h : CurrentRelations C q ψ x)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    ∃! ρ : QuantumLoop C q →ₐ[ℂ] A, (∀ s i k, ρ (toLoop C q (phi C q s i k)) = ψ s i k) ∧
      ∀ s i k, ρ (toLoop C q (QuantumAffine.x C q s i k)) = x s i k := by
  obtain ⟨H, hHH, hkH, hφH, hHx⟩ := h.loopRelations.exists_cartanMode hq
  have hphi : ∀ s i n, realPhi C q h.unit H s i n = ψ s i n := fun s i n => by
    unfold realPhi
    split_ifs with hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (s : ℤ) * m := ⟨((s : ℤ) * n).toNat, by
        rw [Int.toNat_of_nonneg hn, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_mul]⟩
      rw [hφH s i m, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul,
        Int.toNat_natCast]
      congr 1
      unfold expCoeff
      refine Finset.sum_congr rfl fun l _ => congrArg _ (congrArg _ (congrArg (· ^ l) ?_))
      ext p
      by_cases hp : p = 0 <;> simp [hp]
    · exact (h.psi_eq_zero i (not_le.1 hn)).symm
  let R : Realisation C q A :=
    { x := x, h := H, k := h.unit
      k_comm := h.loopRelations.k_comm
      k_h := fun i j r _ => hkH i j r
      h_h := fun i j r t _ _ => hHH i j r t
      k_x := h.loopRelations.k_x
      h_x := fun s i j r l hr => by
        rw [← Ring.lie_def, hHx s i j r hr l, hCoeff, mul_assoc]
      exchange := h.x_x
      commutator := fun i r l => by rw [hphi, hphi]; exact h.commutator i r l
      commute_of_ne := fun i j r l hij => h.commute_of_ne hij r l
      serre := fun s i j r l hij => h.serre s hij r l }
  refine ⟨R.hom, ⟨fun s i k => (R.hom_phiGen s i k).trans (hphi s i k), R.hom_xgen⟩,
    fun ρ hρ => algHom_ext_phiGen (fun i => ?_) (fun s i k => ?_) fun s i k => ?_⟩
  · rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  · exact (hρ.1 s i k).trans ((R.hom_phiGen s i k).trans (hphi s i k)).symm
  · exact (hρ.2 s i k).trans (R.hom_xgen s i k).symm

end Published2.QuantumLoop
