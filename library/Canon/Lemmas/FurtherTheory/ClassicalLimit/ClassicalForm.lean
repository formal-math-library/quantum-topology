/-
Scalars and torus elements of the form of a quantum group over the local ring at `q = 1`.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Ring
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.QuantumGroup.SymmetricPairClassical

/-!
# The local ring at `q = 1` and the torus part of `U_A`

Let `A` be the ring of the rational functions over `ℂ` regular at `q = 1`.

## Main definitions

* `FurtherTheory.ClassicalLimit.Uq.IsQuotientSpecialisation`,
  `FurtherTheory.ClassicalLimit.IsWordInvolution`: the specialisation and the involution in terms
  of elements and words.

## Main results

* `FurtherTheory.ClassicalLimit.exists_geom_classicalRing`: `(q ^ m - 1) / (q - 1)` lies in `A`,
  with the value `m`.
* `FurtherTheory.ClassicalLimit.exists_zpow_sub_one_div`: `(q ^ m - 1) / (q ^ d - 1)`
  lies in `A`, with the value `m / d`.
* `FurtherTheory.ClassicalLimit.exists_eq_sub_one_mul`: a function of value `0` is a
  multiple of `q - 1`.
* `FurtherTheory.ClassicalLimit.mem_classicalRing_or_inv_mem`: `A` is a valuation ring of `ℂ(q)`.
* `FurtherTheory.ClassicalLimit.Uq.K_mem_classicalForm`,
  `FurtherTheory.ClassicalLimit.Uq.smul_K_sub_one_mem_classicalForm`:
  every `K_β` and every `(K_β - 1) / (q - 1)` lies in `U_A`.
-/

noncomputable section

namespace FurtherTheory.ClassicalLimit

open QuantumGroup

open Finsupp


/-- The variable is regular at `1`, with the value `1`. -/
theorem X_mem_classicalRing_one :
    ∃ a : classicalRing, (a : RatFunc ℂ) = RatFunc.X ∧ classicalEval a = 1 :=
  ⟨⟨_, algebraMap_mem_classicalRing Polynomial.X⟩, RatFunc.algebraMap_X,
    by rw [classicalEval_algebraMap, Polynomial.eval_X]⟩

/-- The inverse of a regular function with nonzero value is regular, with the inverse value. -/
theorem exists_inv_classicalRing (a : classicalRing) (ha : classicalEval a ≠ 0) :
    ∃ b : classicalRing,
      (b : RatFunc ℂ) = (a : RatFunc ℂ)⁻¹ ∧ classicalEval b = (classicalEval a)⁻¹ := by
  have h0 : (a : RatFunc ℂ) ≠ 0 := by
    intro h
    exact ha (by rw [show a = 0 from Subtype.ext h, map_zero])
  refine ⟨⟨_, inv_mem_classicalRing a.2 ha⟩, rfl, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul]
  exact (congrArg _ (Subtype.ext (inv_mul_cancel₀ h0))).trans (map_one classicalEval)

/-- The integer powers of the variable are regular at `1`, with the value `1`. -/
theorem exists_zpow_classicalRing (m : ℤ) :
    ∃ a : classicalRing, (a : RatFunc ℂ) = RatFunc.X ^ m ∧ classicalEval a = 1 := by
  obtain ⟨x, hx, hx1⟩ := X_mem_classicalRing_one
  obtain ⟨y, hy, hy1⟩ := exists_inv_classicalRing x (by rw [hx1]; exact one_ne_zero)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact ⟨x ^ n, by rw [SubmonoidClass.coe_pow, hx, zpow_natCast],
      by rw [map_pow, hx1, one_pow]⟩
  · exact ⟨y ^ n, by rw [SubmonoidClass.coe_pow, hy, hx, zpow_neg, zpow_natCast, inv_pow],
      by rw [map_pow, hy1, hx1, inv_one, one_pow]⟩

/-- The variable is not `1`. -/
theorem X_sub_one_ne_zero : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)), ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℂ))

/-- The geometric quotient `(q ^ m - 1) / (q - 1)` is regular at `1`, with the value `m`. -/
theorem exists_geom_classicalRing (m : ℤ) :
    ∃ a : classicalRing,
      ((RatFunc.X : RatFunc ℂ) - 1) * (a : RatFunc ℂ) = RatFunc.X ^ m - 1 ∧
        classicalEval a = m := by
  obtain ⟨x, hx, hx1⟩ := X_mem_classicalRing_one
  obtain ⟨y, hy, hy1⟩ := exists_zpow_classicalRing (-1)
  induction m using Int.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, ha1⟩ := ih
    refine ⟨x * a + 1, ?_, by simp [hx1, ha1]⟩
    rw [AddMemClass.coe_add, MulMemClass.coe_mul, OneMemClass.coe_one, hx,
      zpow_add_one₀ RatFunc.X_ne_zero, mul_add, mul_left_comm, ha]
    ring
  | pred n ih =>
    obtain ⟨a, ha, ha1⟩ := ih
    refine ⟨y * (a - 1), ?_, by simp [hy1, ha1]⟩
    rw [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, hy,
      zpow_sub_one₀ RatFunc.X_ne_zero, mul_left_comm, mul_sub, ha, zpow_neg_one]
    field_simp [RatFunc.X_ne_zero]
    ring

/-- `q ^ d` is not `1` for `d ≠ 0`. -/
theorem X_pow_sub_one_ne_zero {d : ℕ} (hd : d ≠ 0) :
    (RatFunc.X : RatFunc ℂ) ^ d - 1 ≠ 0 := by
  obtain ⟨a, ha, ha1⟩ := exists_geom_classicalRing d
  rw [← zpow_natCast, ← ha]
  refine mul_ne_zero X_sub_one_ne_zero fun h => hd ?_
  rw [show a = 0 from Subtype.ext h, map_zero] at ha1
  exact_mod_cast ha1.symm

/-- The quotient `(q ^ m - 1) / (q ^ d - 1)` is regular at `1`, with the value `m / d`. -/
theorem exists_zpow_sub_one_div (m : ℤ) {d : ℕ} (hd : d ≠ 0) :
    ∃ a : classicalRing,
      (a : RatFunc ℂ) = (RatFunc.X ^ m - 1) / (RatFunc.X ^ d - 1) ∧
      classicalEval a = (m : ℂ) / d := by
  obtain ⟨a, ha, ha1⟩ := exists_geom_classicalRing m
  obtain ⟨b, hb, hb1⟩ := exists_geom_classicalRing d
  rw [zpow_natCast] at hb
  obtain ⟨c, hc, hc1⟩ := exists_inv_classicalRing b (by
    rw [hb1, Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hd)
  refine ⟨a * c, ?_, by rw [map_mul, ha1, hc1, hb1, Int.cast_natCast, div_eq_mul_inv]⟩
  rw [MulMemClass.coe_mul, hc, ← ha, ← hb, mul_div_mul_left _ _ X_sub_one_ne_zero,
    div_eq_mul_inv]

/-- A regular function of value `0` at `1` is a multiple of `q - 1`. -/
theorem exists_eq_sub_one_mul {a : classicalRing} (ha : classicalEval a = 0) :
    ∃ b : classicalRing, (a : RatFunc ℂ) = (RatFunc.X - 1) * (b : RatFunc ℂ) := by
  have hden : (a : RatFunc ℂ).denom.eval 1 ≠ 0 := mem_classicalRing.mp a.2
  have hnum : (a : RatFunc ℂ).num.eval 1 = 0 := by
    have h' : (a : RatFunc ℂ).eval (RingHom.id ℂ) 1 = 0 := ha
    rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_zero_iff] at h'
    exact h'.resolve_right hden
  obtain ⟨p, hp⟩ := Polynomial.dvd_iff_isRoot.mpr hnum
  refine ⟨⟨_, div_mem_classicalRing p hden⟩, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom (a : RatFunc ℂ), hp]
  rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one, mul_div_assoc]

/-- Every rational function or its inverse is regular at `1`. -/
theorem mem_classicalRing_or_inv_mem (f : RatFunc ℂ) :
    f ∈ classicalRing ∨ f⁻¹ ∈ classicalRing := by
  rw [mem_classicalRing]
  by_cases h : f.denom.eval 1 = 0
  · refine Or.inr ?_
    have hnum : f.num.eval 1 ≠ 0 := by
      intro h1
      obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
      simpa [h, h1] using congrArg (Polynomial.eval 1) hab
    rw [← RatFunc.num_div_denom f, inv_div]
    exact div_mem_classicalRing _ hnum
  · exact Or.inl h

open RootDatum (rootLattice)

open RatFunc (X)

namespace Uq

open QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I}

omit C in
/-- The powers of the generic parameter in the field. -/
theorem val_genericParameter_zpow (m : ℤ) :
    ((genericParameter ℂ ^ m : (RatFunc ℂ)ˣ) : RatFunc ℂ) = X ^ m := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- A regular scalar keeps a subalgebra over the local ring stable. -/
theorem smul_mem_of_regular
    (S : Subalgebra classicalRing (Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)))
    {c : RatFunc ℂ} {x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)}
    (hc : c ∈ classicalRing) (hx : x ∈ S) : c • x ∈ S :=
  S.smul_mem hx (⟨c, hc⟩ : classicalRing)

/-- `F_i K_μ = q ^ (pairing i μ) K_μ F_i`. -/
theorem F_mul_K (μ : I →₀ ℤ) (i : I) :
    F _ (genericParameter ℂ) (rootLattice C) i * K _ (genericParameter ℂ) (rootLattice C) μ =
      (X : RatFunc ℂ) ^ (rootLattice C).pairing i μ •
        (K _ (genericParameter ℂ) (rootLattice C) μ *
          F _ (genericParameter ℂ) (rootLattice C) i) := by
  rw [K_mul_F, smul_smul, val_genericParameter_zpow, ← zpow_add₀ RatFunc.X_ne_zero,
    add_neg_cancel, zpow_zero, one_smul]

/-- `E_i K_μ = q ^ (-pairing i μ) K_μ E_i`. -/
theorem E_mul_K (μ : I →₀ ℤ) (i : I) :
    E _ (genericParameter ℂ) (rootLattice C) i * K _ (genericParameter ℂ) (rootLattice C) μ =
      (X : RatFunc ℂ) ^ (-(rootLattice C).pairing i μ) •
        (K _ (genericParameter ℂ) (rootLattice C) μ *
          E _ (genericParameter ℂ) (rootLattice C) i) := by
  rw [K_mul_E, smul_smul, val_genericParameter_zpow, ← zpow_add₀ RatFunc.X_ne_zero,
    neg_add_cancel, zpow_zero, one_smul]

/-- An element commuting with `K_μ` up to a power of `q` commutes with
`(K_μ - 1) / (q ^ d - 1)` up to that power and a regular scalar. -/
theorem exists_mul_smul_K_sub_one
    {x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)} {μ : I →₀ ℤ} {p : ℤ} {d : ℕ}
    (hd : d ≠ 0)
    (h : x * K _ (genericParameter ℂ) (rootLattice C) μ =
      (X : RatFunc ℂ) ^ p • (K _ (genericParameter ℂ) (rootLattice C) μ * x)) :
    ∃ a : classicalRing, classicalEval a = (p : ℂ) / d ∧
      x * (((X : RatFunc ℂ) ^ d - 1)⁻¹ •
          (K _ (genericParameter ℂ) (rootLattice C) μ - 1)) =
        ((X : RatFunc ℂ) ^ p • ((X : RatFunc ℂ) ^ d - 1)⁻¹ •
          (K _ (genericParameter ℂ) (rootLattice C) μ - 1) + (a : RatFunc ℂ) • 1) * x := by
  obtain ⟨a, ha, ha1⟩ := exists_zpow_sub_one_div p hd
  refine ⟨a, ha1, ?_⟩
  rw [mul_smul_comm, mul_sub, h, mul_one, add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul,
    one_mul, smul_mul_assoc, one_mul, ha]
  rw [show ((X : RatFunc ℂ) ^ p - 1) / (X ^ d - 1) = (X ^ d - 1)⁻¹ * (X ^ p - 1) from
    div_eq_inv_mul _ _, mul_smul, sub_smul, one_smul]
  simp only [smul_sub, smul_smul, mul_comm ((X : RatFunc ℂ) ^ p)]
  abel

/-- A subalgebra over the local ring with the `K_i`, the `K_i⁻¹` and the `(K_i - 1) / (q_i - 1)`
contains every `K_β` and every `(K_β - 1) / (q - 1)`. -/
theorem K_mem_and_smul_K_sub_one_mem
    (S : Subalgebra classicalRing (Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)))
    (hK : ∀ i, K _ (genericParameter ℂ) (rootLattice C) (single i 1) ∈ S)
    (hK' : ∀ i, K _ (genericParameter ℂ) (rootLattice C) (single i (-1)) ∈ S)
    (hh : ∀ i, ((X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
      (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1) ∈ S)
    (β : I →₀ ℤ) :
    K _ (genericParameter ℂ) (rootLattice C) β ∈ S ∧
      ((X : RatFunc ℂ) - 1)⁻¹ • (K _ (genericParameter ℂ) (rootLattice C) β - 1) ∈ S := by
  obtain ⟨u, hu⟩ : ∃ u : (I →₀ ℤ) → Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C),
      ∀ β, u β = K _ (genericParameter ℂ) (rootLattice C) β := ⟨_, fun _ => rfl⟩
  simp only [← hu] at hK hK' hh ⊢
  have hadd : ∀ β γ : I →₀ ℤ, u (β + γ) = u β * u γ := fun β γ => by
    rw [hu, hu, hu, K_mul_K]
  have hu0 : u 0 = 1 := by rw [hu, K_zero]
  have key : ∀ β γ : I →₀ ℤ, (u β ∈ S ∧ ((X : RatFunc ℂ) - 1)⁻¹ • (u β - 1) ∈ S) →
      (u γ ∈ S ∧ ((X : RatFunc ℂ) - 1)⁻¹ • (u γ - 1) ∈ S) →
      (u (β + γ) ∈ S ∧ ((X : RatFunc ℂ) - 1)⁻¹ • (u (β + γ) - 1) ∈ S) := by
    intro β γ hβ hγ
    rw [hadd]
    refine ⟨mul_mem hβ.1 hγ.1, ?_⟩
    have e : ((X : RatFunc ℂ) - 1)⁻¹ • (u β * u γ - 1) =
        (((X : RatFunc ℂ) - 1)⁻¹ • (u β - 1)) * u γ + ((X : RatFunc ℂ) - 1)⁻¹ • (u γ - 1) := by
      rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]
    rw [e]
    exact add_mem (mul_mem hβ.2 hγ.1) hγ.2
  induction β using Finsupp.induction_linear with
  | zero => rw [hu0, sub_self, smul_zero]; exact ⟨one_mem S, zero_mem S⟩
  | add β γ hβ hγ => exact key β γ hβ hγ
  | single i n =>
    have h1 : ((X : RatFunc ℂ) - 1)⁻¹ • (u (single i 1) - 1) ∈ S := by
      obtain ⟨b, hb, -⟩ := exists_geom_classicalRing (C.d i)
      rw [zpow_natCast] at hb
      have hne := X_pow_sub_one_ne_zero (C.d_pos i).ne'
      rw [show ((X : RatFunc ℂ) - 1)⁻¹ • (u (single i 1) - 1) =
          (b : RatFunc ℂ) • ((X : RatFunc ℂ) ^ C.d i - 1)⁻¹ • (u (single i 1) - 1) by
        rw [smul_smul, ← hb, mul_inv, ← mul_assoc, mul_comm (b : RatFunc ℂ), mul_assoc,
          mul_inv_cancel₀ (fun h => hne (by rw [← hb, h, mul_zero])), mul_one]]
      exact smul_mem_of_regular S b.2 (hh i)
    have h2 : ((X : RatFunc ℂ) - 1)⁻¹ • (u (single i (-1)) - 1) ∈ S := by
      have e : ((X : RatFunc ℂ) - 1)⁻¹ • (u (single i (-1)) - 1) =
          -(u (single i (-1)) * (((X : RatFunc ℂ) - 1)⁻¹ • (u (single i 1) - 1))) := by
        rw [mul_smul_comm, mul_sub, mul_one, ← hadd, ← single_add, neg_add_cancel, single_zero,
          hu0, ← smul_neg, neg_sub]
      rw [e]
      exact neg_mem (mul_mem (hK' i) h1)
    induction n using Int.induction_on with
    | zero => rw [single_zero, hu0, sub_self, smul_zero]; exact ⟨one_mem S, zero_mem S⟩
    | succ n ih => rw [single_add]; exact key _ _ ih ⟨hK i, h1⟩
    | pred n ih => rw [sub_eq_add_neg, single_add]; exact key _ _ ih ⟨hK' i, h2⟩

/-- `E_i` lies in `U_A`. -/
theorem E_mem_classicalForm (i : I) :
    E _ (genericParameter ℂ) (rootLattice C) i ∈ classicalForm C :=
  Algebra.subset_adjoin ⟨i, Or.inl rfl⟩

/-- `F_i` lies in `U_A`. -/
theorem F_mem_classicalForm (i : I) :
    F _ (genericParameter ℂ) (rootLattice C) i ∈ classicalForm C :=
  Algebra.subset_adjoin ⟨i, Or.inr (Or.inl rfl)⟩

/-- `(K_i - 1) / (q_i - 1)` lies in `U_A`. -/
theorem smul_K_single_sub_one_mem_classicalForm (i : I) :
    ((X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
      (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1) ∈ classicalForm C :=
  Algebra.subset_adjoin ⟨i, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Every `K_β` and every `(K_β - 1) / (q - 1)` lies in `U_A`. -/
theorem K_mem_and_smul_K_sub_one_mem_classicalForm (β : I →₀ ℤ) :
    K _ (genericParameter ℂ) (rootLattice C) β ∈ classicalForm C ∧
      ((X : RatFunc ℂ) - 1)⁻¹ • (K _ (genericParameter ℂ) (rootLattice C) β - 1) ∈
        classicalForm C :=
  K_mem_and_smul_K_sub_one_mem (classicalForm C)
    (fun i => Algebra.subset_adjoin ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
    (fun i => Algebra.subset_adjoin ⟨i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
    smul_K_single_sub_one_mem_classicalForm β

/-- Every `K_β` lies in `U_A`. -/
theorem K_mem_classicalForm (β : I →₀ ℤ) :
    K _ (genericParameter ℂ) (rootLattice C) β ∈ classicalForm C :=
  (K_mem_and_smul_K_sub_one_mem_classicalForm β).1

/-- Every `(K_β - 1) / (q - 1)` lies in `U_A`. -/
theorem smul_K_sub_one_mem_classicalForm (β : I →₀ ℤ) :
    ((X : RatFunc ℂ) - 1)⁻¹ • (K _ (genericParameter ℂ) (rootLattice C) β - 1) ∈
      classicalForm C :=
  (K_mem_and_smul_K_sub_one_mem_classicalForm β).2

end Uq

namespace Uq

open QuantumGroup.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The specialisation at `q = 1` in terms of elements: surjective, evaluating the scalars at `1`,
with the values on the generators, and with kernel `(q - 1) U_A + ∑ (K_i - 1) U_A`. -/
def IsQuotientSpecialisation (sp : classicalForm C →+* C.Enveloping) : Prop :=
  Function.Surjective sp ∧
    (∀ a : classicalRing,
      sp (algebraMap _ (classicalForm C) a) = algebraMap ℂ C.Enveloping (classicalEval a)) ∧
    (∀ (i : I) (x : classicalForm C),
      ((x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
          E (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i →
        sp x = CartanDatum.Enveloping.e C i) ∧
      ((x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
          F (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i →
        sp x = CartanDatum.Enveloping.f C i) ∧
      ((x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
          ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
            (K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) (Finsupp.single i 1) - 1) →
        sp x = CartanDatum.Enveloping.h C i)) ∧
    ∀ x : classicalForm C, sp x = 0 ↔ ∃ (y : classicalForm C) (z : I → classicalForm C),
      (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
        ((RatFunc.X : RatFunc ℂ) - 1) •
            (y : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C)) +
          ∑ i, (K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C)
              (Finsupp.single i 1) - 1) *
            (z i : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C))

end Uq

open CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The involution in terms of a word `w` for `w_X` and of the specialisation: the value at `f_i`
is a multiple of the specialisation of `T_w (E_(τ i))`. -/
def IsWordInvolution (X : Set I) (τ : Equiv.Perm I) (w : List I) (s : I → ℂ)
    (sp : Uq.classicalForm C →+* C.Enveloping)
    (θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan) : Prop :=
  (∀ x, θ (θ x) = x) ∧
    (∀ j ∈ X, θ (C.serreGenerator (.E j)) = C.serreGenerator (.E j) ∧
      θ (C.serreGenerator (.F j)) = C.serreGenerator (.F j)) ∧
    (∀ i, (C.d i : ℂ) • θ (C.serreGenerator (.H i)) =
      ∑ j, ((C.thetaWord τ w (Finsupp.single i 1) j : ℂ) * (C.d j : ℂ)) •
        C.serreGenerator (.H j)) ∧
    ∀ i ∉ X, ∃ h : Uq.braidImageE (RatFunc ℂ)
        (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C w (τ i) ∈ Uq.classicalForm C,
      (UniversalEnvelopingAlgebra.ι ℂ (θ (C.serreGenerator (.F i))) : C.Enveloping) =
        -s (τ i) • sp ⟨_, h⟩


end FurtherTheory.ClassicalLimit
