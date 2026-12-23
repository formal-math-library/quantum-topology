/-
The relations of the quotient of the form over the local ring by the multiples of `q - 1` and
the `K_i - 1`.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.SerreEnvelopingChevalley
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm

/-!
# Chevalley families from `U_A` at `q = 1`

A homomorphism of rings on `U_A` that evaluates the scalars at `1` and sends every `K_i` and
`K_i⁻¹` to `1` sends `E_i`, `F_i`, `(K_i - 1) / (q_i - 1)` to a Chevalley family, so it factors
through `U(𝔤)`.

* `FurtherTheory.ClassicalLimit.Uq.isChevalleyFamily_of_classicalForm`
* `FurtherTheory.ClassicalLimit.Uq.exists_algHom_of_classicalForm`
* `FurtherTheory.ClassicalLimit.Uq.exists_mul_K_sub_K_mul_eq`: `U_A` commutes with the `K_μ`
  modulo `q - 1`.
-/

noncomputable section

namespace FurtherTheory.ClassicalLimit

open QuantumGroup

open Finsupp

open RootDatum (rootLattice)

open RatFunc (X)

/-- The variable, as a unit of the local ring at `1`, with the value `1`. -/
theorem exists_unit_classicalRing :
    ∃ v : classicalRingˣ,
      Units.map ((algebraMap classicalRing (RatFunc ℂ) : _ →+* RatFunc ℂ) :
        classicalRing →* RatFunc ℂ) v = genericParameter ℂ ∧
      Units.map ((classicalEval : classicalRing →+* ℂ) :
        classicalRing →* ℂ) v = 1 := by
  obtain ⟨x, hx, hx1⟩ := X_mem_classicalRing_one
  obtain ⟨y, hy, -⟩ := exists_zpow_classicalRing (-1)
  have h : x * y = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, hx, hy, zpow_neg_one, mul_inv_cancel₀ RatFunc.X_ne_zero]
    rfl)
  exact ⟨⟨x, y, h, (mul_comm y x).trans h⟩, Units.ext hx, Units.ext hx1⟩

namespace Uq

open QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I}

/-- `U_A` commutes with every `K_μ` modulo `q - 1`. -/
theorem exists_mul_K_sub_K_mul_eq (μ : I →₀ ℤ)
    {x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)} (hx : x ∈ classicalForm C) :
    ∃ y ∈ classicalForm C,
      x * K _ (genericParameter ℂ) (rootLattice C) μ -
        K _ (genericParameter ℂ) (rootLattice C) μ * x = ((X : RatFunc ℂ) - 1) • y := by
  have hgen : ∀ {g : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)} {p : ℤ},
      g ∈ classicalForm C →
      g * K _ (genericParameter ℂ) (rootLattice C) μ =
        (X : RatFunc ℂ) ^ p • (K _ (genericParameter ℂ) (rootLattice C) μ * g) →
      ∃ y ∈ classicalForm C,
        g * K _ (genericParameter ℂ) (rootLattice C) μ -
          K _ (genericParameter ℂ) (rootLattice C) μ * g = ((X : RatFunc ℂ) - 1) • y := by
    intro g p hg h
    obtain ⟨a, ha, -⟩ := exists_geom_classicalRing p
    refine ⟨(a : RatFunc ℂ) • (K _ (genericParameter ℂ) (rootLattice C) μ * g),
      smul_mem_of_regular _ a.2 (mul_mem (K_mem_classicalForm μ) hg), ?_⟩
    rw [h, smul_smul, ha, sub_smul, one_smul]
  have hcomm : ∀ ν, K _ (genericParameter ℂ) (rootLattice C) ν *
      K _ (genericParameter ℂ) (rootLattice C) μ =
        K _ (genericParameter ℂ) (rootLattice C) μ * K _ (genericParameter ℂ) (rootLattice C) ν :=
    fun ν => by rw [K_mul_K, K_mul_K, add_comm]
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl | rfl | rfl | rfl | rfl⟩
    · exact hgen (E_mem_classicalForm i) (E_mul_K μ i)
    · exact hgen (F_mem_classicalForm i) (F_mul_K μ i)
    · exact ⟨0, zero_mem _, by rw [hcomm, sub_self, smul_zero]⟩
    · exact ⟨0, zero_mem _, by rw [hcomm, sub_self, smul_zero]⟩
    · exact ⟨0, zero_mem _, by
        rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hcomm, one_mul, mul_one, sub_self,
          smul_zero]⟩
  | algebraMap a =>
    exact ⟨0, zero_mem _, by rw [Algebra.commutes, sub_self, smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, hya⟩ := ha
    obtain ⟨z, hz, hzb⟩ := hb
    refine ⟨y + z, add_mem hy hz, ?_⟩
    rw [smul_add, ← hya, ← hzb, add_mul, mul_add]
    abel
  | mul a b ha' hb' ha hb =>
    obtain ⟨y, hy, hya⟩ := ha
    obtain ⟨z, hz, hzb⟩ := hb
    refine ⟨y * b + a * z, add_mem (mul_mem hy hb') (mul_mem ha' hz), ?_⟩
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hya, ← hzb]
    noncomm_ring

variable {Q : Type*} [Ring Q] [Algebra ℂ Q] {m : classicalForm C →+* Q}

/-- A homomorphism that evaluates the scalars at `1` is semilinear over the evaluation. -/
theorem map_smul_of_classical
    (hs : ∀ a, m (algebraMap _ (classicalForm C) a) = algebraMap ℂ Q (classicalEval a))
    (a : classicalRing) (x : classicalForm C) : m (a • x) = classicalEval a • m x := by
  rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def]

/-- **The classical relations.**  A homomorphism of rings on `U_A` that evaluates the scalars at
`1` and sends every `K_μ` to `1` sends `E_i`, `F_i`, `(K_i - 1) / (q_i - 1)` to a Chevalley
family. -/
theorem isChevalleyFamily_of_classicalForm
    (hs : ∀ a, m (algebraMap _ (classicalForm C) a) = algebraMap ℂ Q (classicalEval a))
    (hK : ∀ μ, m ⟨_, K_mem_classicalForm μ⟩ = 1) :
    Classical.IsChevalleyFamily ℂ C (fun i => m ⟨_, E_mem_classicalForm i⟩)
      (fun i => m ⟨_, F_mem_classicalForm i⟩)
      (fun i => m ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩) := by
  have hsm := map_smul_of_classical hs
  -- the commutation with `(K_i - 1) / (q_i - 1)`
  have hmove : ∀ (i : I) (p : ℤ) (g : classicalForm C),
      (g : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) *
          K _ (genericParameter ℂ) (rootLattice C) (single i 1) =
        (X : RatFunc ℂ) ^ p •
          (K _ (genericParameter ℂ) (rootLattice C) (single i 1) * g) →
      m g * m ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ -
          m ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ * m g =
        ((p : ℂ) / (C.d i : ℕ)) • m g := by
    intro i p g hg
    obtain ⟨a, ha, hag⟩ := exists_mul_smul_K_sub_one (C.d_pos i).ne' hg
    obtain ⟨z, hz, hz1⟩ := exists_zpow_classicalRing p
    have h1 : g * ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ =
        (z • ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ + a • 1) * g := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hag, ← hz]
      rfl)
    rw [← map_mul, h1, map_mul, map_add, hsm, hsm, hz1, one_smul, map_one, add_mul,
      add_sub_cancel_left, ha, smul_mul_assoc, one_mul]
  have hd : ∀ i, ((C.d i : ℕ) : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_,
    fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [← map_mul, ← map_mul]
    refine congrArg m (Subtype.ext ?_)
    simp only [MulMemClass.coe_mul, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
      mul_one, smul_sub, smul_smul, K_mul_K, mul_comm ((X ^ C.d j - 1 : RatFunc ℂ)⁻¹),
      add_comm (single j (1 : ℤ))]
    abel
  · have h := hmove i (-(rootLattice C).pairing j (single i 1)) ⟨_, E_mem_classicalForm j⟩
      (E_mul_K _ j)
    rw [rootLattice_pairing_single, one_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
      neg_div, mul_div_cancel_left₀ _ (hd i), neg_smul, Int.cast_smul_eq_zsmul] at h
    rw [← neg_sub, h, neg_neg]
  · have h := hmove i ((rootLattice C).pairing j (single i 1)) ⟨_, F_mem_classicalForm j⟩
      (F_mul_K _ j)
    rw [rootLattice_pairing_single, one_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (hd i), Int.cast_smul_eq_zsmul] at h
    rw [← neg_sub, h]
  · obtain ⟨b, hb, hb1⟩ := exists_zpow_classicalRing (C.d i)
    obtain ⟨c, hc, hc1⟩ := exists_inv_classicalRing (b + 1) (by
      rw [map_add, hb1, map_one]; norm_num)
    rw [AddMemClass.coe_add, OneMemClass.coe_one, hb, zpow_natCast] at hc
    have hne := X_pow_sub_one_ne_zero (C.d_pos i).ne'
    have hne' : (X : RatFunc ℂ) ^ C.d i + 1 ≠ 0 := by
      intro h
      have h1 : b + 1 = 0 := Subtype.ext (by
        rw [AddMemClass.coe_add, OneMemClass.coe_one, hb, zpow_natCast, h]
        rfl)
      have h2 := congrArg classicalEval h1
      rw [map_add, hb1, map_one, map_zero] at h2
      norm_num at h2
    have hfac : ((((genericParameter ℂ ^ C.d i : (RatFunc ℂ)ˣ) : RatFunc ℂ) -
        ((genericParameter ℂ ^ C.d i)⁻¹ : (RatFunc ℂ)ˣ)))⁻¹ =
        ((b * c : classicalRing) : RatFunc ℂ) * ((X : RatFunc ℂ) ^ C.d i - 1)⁻¹ := by
      rw [MulMemClass.coe_mul, hb, hc, zpow_natCast, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mk0]
      have h0 : (X : RatFunc ℂ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      rw [show (X : RatFunc ℂ) ^ C.d i - (X ^ C.d i)⁻¹ =
          (X ^ C.d i - 1) * (X ^ C.d i + 1) / X ^ C.d i by field_simp; ring,
        inv_div, div_eq_mul_inv, mul_inv]
      ring
    have hK2 : K _ (genericParameter ℂ) (rootLattice C) (single i 1) -
        K _ (genericParameter ℂ) (rootLattice C) (-single i 1) =
          K _ (genericParameter ℂ) (rootLattice C) (-single i 1) *
            ((K _ (genericParameter ℂ) (rootLattice C) (single i 1) + 1) *
              (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1)) := by
      simp only [mul_add, add_mul, mul_sub, mul_one, one_mul, K_mul_K]
      rw [← add_assoc, neg_add_cancel, zero_add, K_zero]
      abel
    have h1 : (⟨_, E_mem_classicalForm i⟩ * ⟨_, F_mem_classicalForm i⟩ -
        ⟨_, F_mem_classicalForm i⟩ * ⟨_, E_mem_classicalForm i⟩ : classicalForm C) =
        (b * c) • (⟨_, K_mem_classicalForm (-single i 1)⟩ *
          ((⟨_, K_mem_classicalForm (single i 1)⟩ + 1) *
            ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩)) := by
      refine Subtype.ext ((E_mul_F_sub i).trans ?_)
      rw [hfac, show (rootLattice C).root i = single i 1 from rfl, hK2, mul_smul]
      simp only [← mul_smul_comm]
      rfl
    rw [← map_mul, ← map_mul, ← map_sub, h1, hsm, map_mul m, map_mul m, map_add m, hK, hK,
      map_one m, map_mul classicalEval, hb1, hc1, map_add, hb1, map_one, one_mul, one_mul,
      show (1 : Q) + 1 = (2 : ℂ) • (1 : Q) by rw [two_smul], smul_mul_assoc, one_mul, smul_smul]
    norm_num
  · rw [← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext (E_mul_F_comm hij))
  all_goals
    obtain ⟨v, hv, hv1⟩ := exists_unit_classicalRing
    rw [show (1 : ℂˣ) = Units.map ((classicalEval : classicalRing →+* ℂ) :
      classicalRing →* ℂ) (v ^ C.d i) by rw [map_pow, hv1, one_pow],
      ← map_qSerre_of_semilinear (classicalEval : classicalRing →+* ℂ) m hsm]
    refine (congrArg m (Subtype.ext ?_)).trans (map_zero m)
    refine (map_qSerre_of_semilinear (algebraMap classicalRing (RatFunc ℂ))
      (classicalForm C).val.toRingHom (fun _ _ => rfl) (v ^ C.d i) _ _ _).trans ?_
    rw [map_pow, hv]
  exacts [qSerre_E hij, qSerre_F hij]

/-- A homomorphism of rings on `U_A` that evaluates the scalars at `1` and sends every `K_μ` to
`1` factors through `U(𝔤)` on the generators. -/
theorem exists_algHom_of_classicalForm [DecidableEq I]
    (hs : ∀ a, m (algebraMap _ (classicalForm C) a) = algebraMap ℂ Q (classicalEval a))
    (hK : ∀ μ, m ⟨_, K_mem_classicalForm μ⟩ = 1) :
    ∃ φ : C.Enveloping →ₐ[ℂ] Q,
      (∀ i, φ (CartanDatum.Enveloping.e C i) = m ⟨_, E_mem_classicalForm i⟩) ∧
      (∀ i, φ (CartanDatum.Enveloping.f C i) = m ⟨_, F_mem_classicalForm i⟩) ∧
      ∀ i, φ (CartanDatum.Enveloping.h C i) =
        m ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ := by
  have hfam := isChevalleyFamily_of_classicalForm hs hK
  obtain ⟨φ, h1, h2, h3⟩ := CartanDatum.Enveloping.exists_lift C
    (fun i => m ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩)
    (fun i => m ⟨_, E_mem_classicalForm i⟩) (fun i => m ⟨_, F_mem_classicalForm i⟩)
    (fun i j => sub_eq_zero.2 (hfam.h_mul_h i j))
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, hfam.e_mul_f]
      · rw [if_neg hij, hfam.e_mul_f_of_ne i j hij, sub_self])
    hfam.h_mul_e hfam.h_mul_f
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rw [sub_self]
        exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
      · rw [CartanDatum.Enveloping.iterate_commutator_eq_qSerre C hij]
        exact hfam.serre_e i j hij)
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rw [sub_self]
        exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
      · rw [CartanDatum.Enveloping.iterate_commutator_eq_qSerre C hij]
        exact hfam.serre_f i j hij)
  exact ⟨φ, h2, h3, h1⟩

end Uq

end FurtherTheory.ClassicalLimit
