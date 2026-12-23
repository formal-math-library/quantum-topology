/-
The positive modes of the Borel algebra and the monomials in the Cartan generators.
-/
import Canon.Lemmas.QuantumAffine.Borel.Universal
import Canon.Lemmas.QuantumAffine.CategoryO.Highest

/-!
# The positive modes and the monomials in the `k_i`

Let `C` be an indecomposable Cartan datum of finite type and `q` not a root of unity.  In the Borel
algebra the polynomials in the `x⁺_{i,r}`, `r ≥ 0`, are independent of the monomials in the `k_i`:
the maps that rescale the `k_i` and fix the raising generators of the affine diagram fix the
`x⁺_{i,r}`.

## Main statements

* `FurtherNotions.exists_twist`: these maps.
* `FurtherNotions.eq_of_sum_kmono`: the independence.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop
open QuantumGroup.QuantumAffine.CategoryO

namespace FurtherNotions

/-- A vector that is a combination of others with coefficients any values of distinct characters is
the one of the trivial character. -/
theorem eq_of_sum_character {G ι V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {χ : ι → G →* ℂ} (hχ : Function.Injective χ) {i₀ : ι} (h₀ : χ i₀ = 1) {S : Finset ι}
    (hS : i₀ ∈ S) {a : ι → V} {v : V} (h : ∀ g, ∑ i ∈ S, χ i g • a i = v) : v = a i₀ := by
  classical
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_)
  have hind := (linearIndependent_monoidHom G ℂ).comp χ hχ
  have h1 := linearIndependent_iff'.1 hind S (fun i => (if i = i₀ then L v else 0) - L (a i)) ?_ i₀
    hS
  · simpa using h1
  · funext g
    have h2 := congrArg L (h g)
    simp only [map_sum, map_smul, smul_eq_mul] at h2
    simp [mul_sub, Finset.sum_sub_distrib, hS, h₀, h2, mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A weight `λ` rescales the generators `k_μ` by `q^{(λ, μ)}` and the `x⁺_{i,r}`, `r ≥ 0`, by
`q^{(λ, α_i)}`. -/
theorem exists_rescaling (lam : I → ℤ) : ∃ ρ : borel C q →ₐ[ℂ] QuantumLoop C q,
    (∀ μ, ρ (kBorel C q μ) =
      ((q ^ C.form lam (C.toWeight μ) : ℂˣ) : ℂ) • (kmono C q μ : QuantumLoop C q)) ∧
    ∀ (i : I) (r : ℕ) (h : xgen C q 1 i r ∈ borel C q),
      ρ ⟨_, h⟩ = ((q ^ C.form lam (C.toWeight (Pi.single i 1)) : ℂˣ) : ℂ) • xgen C q 1 i r := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := borelModes hqi hC hind
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind hqi
  obtain ⟨e₀, f₀, hpair, c, hc⟩ := exists_isNodeZeroPair_of_path hC hind hq hpath
  set χ : (I → ℤ) → ℂˣ := fun μ => q ^ C.form lam (C.toWeight μ) with hχ
  have hχ0 : χ 0 = 1 := by simp [hχ, C.toWeight_zero, C.form_zero_right]
  have hχadd : ∀ μ ν, χ (μ + ν) = χ μ * χ ν := fun μ ν => by
    simp [hχ, C.toWeight_add, C.form_add_right, zpow_add]
  obtain ⟨ρ, hρk, hρe⟩ := exists_borelHom hC hind hpair hq
    (fun o => (χ (nodeRoot C o) : ℂ) • (nodeE C q e₀ o : QuantumLoop C q))
    (fun μ => (χ μ : ℂ) • (kmono C q μ : QuantumLoop C q)) (by simp [hχ0])
    (fun μ ν => by rw [hχadd, kmono_add, Units.val_mul, Units.val_mul, smul_mul_smul])
    (fun μ o => by
      rw [smul_mul_smul, smul_mul_smul, kmono_mul_of_mem μ (nodeE_mem_piece hpair o), smul_comm,
        mul_comm (χ μ : ℂ)])
    (fun x hx => by
      rw [eval_smul_family, ← map_zero (borel C q).val,
        ← eval_nodeE_eq_zero hC hind hpair hq (Words.scale_mem_radical q _ _ hx), Words.map_eval]
      rfl)
  refine ⟨ρ, hρk, ?_⟩
  set S := (LinearMap.eqLocus ρ.toLinearMap (borel C q).val.toLinearMap).map
    (borel C q).val.toLinearMap
  have hS : ∀ y (h : y ∈ borel C q), y ∈ S → ρ ⟨y, h⟩ = y := by
    rintro _ h ⟨b, hb, rfl⟩
    exact hb
  have hρE : ∀ i, ρ (Borel.e C q i) = (χ (Pi.single i 1) : ℂ) • (Borel.e C q i : QuantumLoop C q) :=
    fun i => hρe (some i)
  have hχneg : ∀ μ, χ (-μ) = (χ μ)⁻¹ := fun μ =>
    eq_inv_of_mul_eq_one_left (by rw [← hχadd, neg_add_cancel, hχ0])
  have hρK : ∀ i, ρ (Borel.k C q (-1) i) =
      (((χ (Pi.single i 1))⁻¹ : ℂˣ) : ℂ) • (Borel.k C q (-1) i : QuantumLoop C q) := fun i => by
    have h := hρk (((-1 : ℤˣ) : ℤ) • Pi.single i 1)
    rwa [← coe_kBorel, kBorel_single, Units.val_neg, Units.val_one, neg_one_smul, hχneg] at h
  have hraise : ∀ i, ∀ y ∈ S, _root_.QuantumAffine.adRaise (toLoop C q (x C q 1 i 0))
      (kImage (toLoop C q) i) y ∈ S := by
    rintro i _ ⟨b, hb, rfl⟩
    refine ⟨(Borel.e C q i * b - b * Borel.e C q i) * Borel.k C q (-1) i, ?_, rfl⟩
    have hb' : ρ b = b := hb
    show ρ _ = _
    rw [map_mul, map_sub, map_mul, map_mul, hb', hρE, hρK, smul_mul_assoc,
      mul_smul_comm _ (b : QuantumLoop C q), ← smul_sub, smul_mul_smul, Units.mul_inv, one_smul]
    rfl
  have hX : ∀ i, toLoop C q (x C q (-1) i 1) ∈ S := fun i =>
    lowersInto_xNeg hC hind hqi hraise (fun l' j' h' => by
      obtain ⟨c', hc'⟩ := eZero_proportional hC hq hpath h'
      have h1 : (e₀ : QuantumLoop C q) * kmono C q C.highestRoot ∈ S := by
        refine ⟨e₀ * kBorel C q C.highestRoot, ?_, rfl⟩
        have h2 := hρe none
        rw [nodeRoot, hχneg] at h2
        show ρ _ = _
        rw [map_mul, show ρ e₀ = _ from h2, hρk, smul_mul_smul, Units.inv_mul, one_smul]
        rfl
      have h2 : toLoop C q (eZero C q l' j' * kTheta C q l' j' 1) = (c' * (c⁻¹ : ℂˣ)) •
          ((e₀ : QuantumLoop C q) * kmono C q C.highestRoot) := by
        rw [map_mul, hc', hc, ← smul_mul_assoc, smul_smul, mul_assoc, Units.inv_mul, mul_one,
          kTheta_one, h'.2]
        rfl
      exact h2 ▸ S.smul_mem _ h1) i []
  have hH : ∀ i, toLoop C q (h C q i ⟨1, one_ne_zero⟩) ∈ S := fun i => by
    rw [← adRaise_lowering toLoop_cHalf hqi i]
    exact hraise i _ (hX i)
  intro i r
  induction r with
  | zero =>
    intro h
    refine Eq.trans (congrArg ρ (Subtype.ext ?_)) (hρE i)
    show xgen C q 1 i ((0 : ℕ) : ℤ) = xgen C q 1 i 0
    rw [Nat.cast_zero]
  | succ r ih =>
    intro h
    have hne : hCoeff C q i i 1 ≠ 0 := by
      simpa [hCoeff, C.cartan_diag] using qInt_two_ne_zero (hqi i)
    let H : borel C q := ⟨hgen C q i 1, by
      rw [hgen_of_ne i one_ne_zero]; exact hB.h_mem i 0⟩
    let X : borel C q := ⟨xgen C q 1 i r, hB.x_mem i r⟩
    have hcom : H * X - X * H = hCoeff C q i i 1 • (⟨_, h⟩ : borel C q) := Subtype.ext <| by
      have h := hgen_commutator_xgen (C := C) (q := q) 1 i i 1 r
      rw [Units.val_one, Int.cast_one, one_mul, add_comm (1 : ℤ)] at h
      exact h
    have hρH : ρ H = hgen C q i 1 := hS _ _ (by rw [hgen_of_ne i one_ne_zero]; exact hH i)
    have hρ := congrArg ρ hcom
    rw [map_sub, map_mul, map_mul, hρH, show ρ X = _ from ih _, map_smul, mul_smul_comm,
      smul_mul_assoc, ← smul_sub] at hρ
    refine smul_right_injective _ hne (hρ.symm.trans ?_)
    rw [show hgen C q i 1 * xgen C q 1 i r - xgen C q 1 i r * hgen C q i 1 =
      hCoeff C q i i 1 • xgen C q 1 i ((r + 1 : ℕ) : ℤ) from congrArg Subtype.val hcom]
    exact smul_comm _ _ _

/-- A weight `λ` rescales the `k_μ` by `q^{(λ, μ)}` and keeps the polynomials in the `x⁺_{i,r}`,
`r ≥ 0`. -/
theorem exists_twist (lam : I → ℤ) : ∃ φ : borel C q →ₗ[ℂ] QuantumLoop C q,
    ∀ (μ : I → ℤ) (p : borel C q), (p : QuantumLoop C q) ∈ positive (toLoop C q) →
      φ (kBorel C q μ * p) = ((q ^ C.form lam (C.toWeight μ) : ℂˣ) : ℂ) • (kmono C q μ * p) := by
  have hB := borelModes (not_isOfFinOrder_qPow (C := C) hq) hC hind
  obtain ⟨ρ, hρk, hρx⟩ := exists_rescaling hC hind hq lam
  have hρ : ∀ (p : QuantumLoop C q), p ∈ positive (toLoop C q) → ∀ h : p ∈ borel C q,
      ρ ⟨p, h⟩ * kmono C q lam = kmono C q lam * p := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨⟨i, r⟩, rfl⟩ := hp
      intro h
      have h1 := kmono_mul_of_mem lam (xgen_mem_piece (C := C) (q := q) 1 i r)
      rw [Units.val_one, one_smul] at h1
      refine Eq.trans ?_ h1.symm
      exact (congrArg (· * _) (hρx i r h)).trans (smul_mul_assoc _ _ _)
    | algebraMap c =>
      intro h
      rw [show (⟨_, h⟩ : borel C q) = algebraMap ℂ _ c from rfl, AlgHom.commutes,
        Algebra.commutes]
    | add a b ha hb iha ihb =>
      intro h
      rw [show (⟨_, h⟩ : borel C q) = ⟨a, positive_le_borel hB ha⟩ + ⟨b, positive_le_borel hB hb⟩
        from rfl, map_add, add_mul, iha, ihb, mul_add]
    | mul a b ha hb iha ihb =>
      intro h
      rw [show (⟨_, h⟩ : borel C q) = ⟨a, positive_le_borel hB ha⟩ * ⟨b, positive_le_borel hB hb⟩
        from rfl, map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
  refine ⟨LinearMap.mulLeft ℂ ((kmono C q lam)⁻¹ : (QuantumLoop C q)ˣ) ∘ₗ
    LinearMap.mulRight ℂ (kmono C q lam : QuantumLoop C q) ∘ₗ ρ.toLinearMap, fun μ p hp => ?_⟩
  have hcomm : Commute (kmono C q lam) (kmono C q μ) := by
    rw [Commute, SemiconjBy, ← kmono_add, ← kmono_add, add_comm]
  show ((kmono C q lam)⁻¹ : (QuantumLoop C q)ˣ) * (ρ (kBorel C q μ * p) * kmono C q lam) = _
  rw [map_mul, hρk, mul_assoc, hρ p hp p.2, smul_mul_assoc, mul_smul_comm]
  refine congrArg _ ?_
  rw [← mul_assoc (kmono C q μ : QuantumLoop C q), ← Units.val_mul, ← hcomm.eq, Units.val_mul,
    mul_assoc, Units.inv_mul_cancel_left]

/-- **The positive modes and the monomials in the `k_i` are independent.** -/
theorem eq_of_sum_kmono {S : Finset (I → ℤ)} (hS : 0 ∈ S) {f : (I → ℤ) → QuantumLoop C q}
    (hf : ∀ μ, f μ ∈ positive (toLoop C q))
    (h : ∑ μ ∈ S, (kmono C q μ : QuantumLoop C q) * f μ ∈ positive (toLoop C q)) :
    ∑ μ ∈ S, (kmono C q μ : QuantumLoop C q) * f μ = f 0 := by
  have hB := borelModes (not_isOfFinOrder_qPow (C := C) hq) hC hind
  have hle := positive_le_borel hB
  let χ : (I → ℤ) → Multiplicative (I → ℤ) →* ℂ := fun μ =>
    { toFun := fun lam => ((q ^ C.form lam.toAdd (C.toWeight μ) : ℂˣ) : ℂ)
      map_one' := by simp [C.form_zero_left]
      map_mul' := fun a b => by simp [C.form_add_left, zpow_add] }
  have hχ : Function.Injective χ := fun μ ν h => by
    refine hC.toWeight_injective (funext fun i => ?_)
    have h1 := injective_zpow_iff_not_isOfFinOrder.2 hq
      (Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))))
    rw [toAdd_ofAdd, C.form_single_left, C.form_single_left] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') h1
  have h0 : χ 0 = 1 := by
    ext lam
    simp [χ, C.toWeight_zero, C.form_zero_right]
  refine (eq_of_sum_character hχ h0 hS (a := fun μ => kmono C q μ * f μ) fun lam => ?_).trans
    (by simp)
  obtain ⟨φ, hφ⟩ := exists_twist hC hind hq lam.toAdd
  have h1 := hφ 0 ⟨_, hle h⟩ h
  have h2 : (⟨_, hle h⟩ : borel C q) = ∑ μ ∈ S, kBorel C q μ * ⟨f μ, hle (hf μ)⟩ :=
    Subtype.ext (by simp)
  rw [kBorel_zero, one_mul, h2, map_sum, C.toWeight_zero, C.form_zero_right, zpow_zero,
    Units.val_one, one_smul, kmono_zero, Units.val_one, one_mul] at h1
  rw [show ∑ μ ∈ S, (kmono C q μ : QuantumLoop C q) * f μ = _ from congrArg Subtype.val h2, ← h1]
  exact Finset.sum_congr rfl fun μ _ => (hφ μ ⟨f μ, hle (hf μ)⟩ (hf μ)).symm

end FurtherNotions
