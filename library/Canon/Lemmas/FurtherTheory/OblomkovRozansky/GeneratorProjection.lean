/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.SimpleChange

/-!
# Products with and contractions by one generator

On an exterior algebra let `E` be the product with a generator `θ` and `I` the contraction by it.
Then `I E + E I = 1`, so the algebra is the sum of the part without `θ`, the image of `I E`, and of
its product with `θ`, the image of `E I`.

## Main definitions

* `FurtherTheory.genMul`: the product with a generator.
* `FurtherTheory.genContract`: the contraction by a generator.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {ι : Type} [DecidableEq ι]

/-- The product with a generator. -/
def genMul (q : ι) : ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single q 1))

/-- The contraction by a generator. -/
def genContract {ι : Type} (q : ι) : ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  CliffordAlgebra.contractLeft (LinearMap.proj q : (ι → ℂ) →ₗ[ℂ] ℂ)

variable {p q : ι} (v : ExteriorAlgebra ℂ (ι → ℂ))

theorem genMul_ι_mul (m : ι → ℂ) :
    genMul q (ExteriorAlgebra.ι ℂ m * v) = -(ExteriorAlgebra.ι ℂ m * genMul q v) := by
  have h := eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single q 1 : ι → ℂ) m)
  show ExteriorAlgebra.ι ℂ _ * (ExteriorAlgebra.ι ℂ m * v) = -(_ * (ExteriorAlgebra.ι ℂ _ * v))
  rw [← mul_assoc, h, neg_mul, mul_assoc]

omit [DecidableEq ι] in
theorem genContract_ι_mul (m : ι → ℂ) :
    genContract q (ExteriorAlgebra.ι ℂ m * v) =
      m q • v - ExteriorAlgebra.ι ℂ m * genContract q v :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

@[simp] theorem genMul_genMul : genMul q (genMul q v) = 0 := by
  show ExteriorAlgebra.ι ℂ _ * (ExteriorAlgebra.ι ℂ _ * v) = 0
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

omit [DecidableEq ι] in
@[simp] theorem genContract_genContract : genContract q (genContract q v) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

@[simp] theorem genContract_genMul :
    genContract q (genMul q v) = v - genMul q (genContract q v) :=
  (genContract_ι_mul v _).trans (by rw [Pi.single_eq_same, one_smul]; rfl)

theorem genContract_genMul_of_ne (h : p ≠ q) :
    genContract p (genMul q v) = -genMul q (genContract p v) :=
  (genContract_ι_mul v _).trans (by rw [Pi.single_eq_of_ne h, zero_smul, zero_sub]; rfl)

theorem generatorChange_eq : generatorChange p q v = genMul q (genContract p v) :=
  rfl

theorem involute_genMul :
    CliffordAlgebra.involute (genMul q v) = -genMul q (CliffordAlgebra.involute v) := by
  have h : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ)) =
      -ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) := CliffordAlgebra.involute_ι _
  show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) * v) = _
  rw [map_mul, h, neg_mul]
  rfl

omit [DecidableEq ι] in
theorem involute_genContract :
    CliffordAlgebra.involute (genContract q v) = -genContract q (CliffordAlgebra.involute v) :=
  involute_contractLeft _ v

/-- A scaling of one generator scales the part with this generator. -/
theorem map_mulLeft_update (t : ℂ) :
    ExteriorAlgebra.map (LinearMap.mulLeft ℂ (Function.update (1 : ι → ℂ) q t)) v =
      genContract q (genMul q v) + t • genMul q (genContract q v) := by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : genContract q (algebraMap ℂ (ExteriorAlgebra ℂ (ι → ℂ)) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [AlgHom.commutes]
    simp [h]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel
  | ι_mul x m hx =>
    have h1 : LinearMap.mulLeft ℂ (Function.update (1 : ι → ℂ) q t) m =
        m + ((t - 1) * m q) • Pi.single q 1 := by
      funext k
      rcases eq_or_ne k q with rfl | hk
      · simp; ring
      · simp [hk]
    have h2 : genMul q (genContract q (genMul q x) + t • genMul q (genContract q x)) =
      genMul q x := by simp
    have h3 : ExteriorAlgebra.map (LinearMap.mulLeft ℂ (Function.update (1 : ι → ℂ) q t))
        (ExteriorAlgebra.ι ℂ m * x) =
          ExteriorAlgebra.ι ℂ m * (genContract q (genMul q x) + t • genMul q (genContract q x)) +
            ((t - 1) * m q) • genMul q x := by
      rw [map_mul, ExteriorAlgebra.map_apply_ι, h1, map_add, add_mul, map_smul, smul_mul_assoc, hx]
      exact congrArg _ (congrArg _ h2)
    refine h3.trans ?_
    rw [show CliffordAlgebra.ι _ m = ExteriorAlgebra.ι ℂ m from rfl, genMul_ι_mul, map_neg,
      genContract_ι_mul, genContract_ι_mul, map_sub, map_smul, genMul_ι_mul]
    simp only [mul_add, mul_smul_comm, smul_sub, smul_neg, sub_smul, mul_smul, sub_mul, one_mul]
    abel

section Koszul

variable [Fintype ι] (a b : ι → ℂ)

/-- The Koszul differential anticommutes with products up to the second column. -/
theorem koszulMap_genMul :
    koszulMap a b (genMul q v) = b q • v - genMul q (koszulMap a b v) := by
  let β : Module.Dual ℂ (ι → ℂ) := ∑ k, b k • LinearMap.proj k
  have h : CliffordAlgebra.contractLeft β (ExteriorAlgebra.ι ℂ (Pi.single q 1) * v) =
      b q • v - genMul q (CliffordAlgebra.contractLeft β v) :=
    (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans (by
      rw [show β (Pi.single q 1) = b q by simp [β, Pi.single_apply]]
      rfl)
  show ExteriorAlgebra.ι ℂ a * genMul q v + CliffordAlgebra.contractLeft β _ =
    b q • v - genMul q (ExteriorAlgebra.ι ℂ a * v + CliffordAlgebra.contractLeft β v)
  rw [map_add, genMul_ι_mul, show genMul q v = ExteriorAlgebra.ι ℂ (Pi.single q 1) * v from rfl, h]
  abel

omit [DecidableEq ι] in
/-- The Koszul differential anticommutes with contractions up to the first column. -/
theorem koszulMap_genContract :
    koszulMap a b (genContract q v) = a q • v - genContract q (koszulMap a b v) := by
  let β : Module.Dual ℂ (ι → ℂ) := ∑ k, b k • LinearMap.proj k
  have h : CliffordAlgebra.contractLeft β (genContract q v) =
    -genContract q (CliffordAlgebra.contractLeft β v) := CliffordAlgebra.contractLeft_comm _ _ _
  show ExteriorAlgebra.ι ℂ a * genContract q v + CliffordAlgebra.contractLeft β _ =
    a q • v - genContract q (ExteriorAlgebra.ι ℂ a * v + CliffordAlgebra.contractLeft β v)
  rw [map_add, genContract_ι_mul, h]
  abel

/-- One row of a Koszul matrix is the sum of a product and a contraction. -/
theorem koszulMap_update (x y : ℂ) :
    koszulMap (Function.update a q x) (Function.update b q y) v =
      koszulMap (Function.update a q 0) (Function.update b q 0) v + x • genMul q v +
        y • genContract q v := by
  have h : ∀ (c : ι → ℂ) (t : ℂ),
      Function.update c q t = Function.update c q 0 + t • Pi.single q 1 := fun c t => by
      funext k
      rcases eq_or_ne k q with rfl | hk
      · simp
      · simp [hk]
  have h' : (∑ k, Function.update b q y k • LinearMap.proj k : Module.Dual ℂ (ι → ℂ)) =
      ∑ k, Function.update b q 0 k • LinearMap.proj k + y • LinearMap.proj q := by
    rw [h b y]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]
  show ExteriorAlgebra.ι ℂ _ * v + CliffordAlgebra.contractLeft _ v =
    ExteriorAlgebra.ι ℂ _ * v + CliffordAlgebra.contractLeft _ v + x • (ExteriorAlgebra.ι ℂ _ * v) +
      y • CliffordAlgebra.contractLeft _ v
  rw [h', h a x, map_add, map_smul, add_mul, smul_mul_assoc, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply]
  abel

end Koszul

section Action

variable {G : Type} [Group G] {n ℓ : ℕ} {c c' : ι → EquivGroup G n ℓ →* ℂˣ} {h : EquivGroup G n ℓ}

theorem exteriorRep_eq (hc : ∀ k ≠ q, c k h = c' k h) :
    exteriorRep c h v = exteriorRep c' h (genContract q (genMul q v) +
      (c q h / c' q h : ℂ) • genMul q (genContract q v)) := by
  have e : characterAction c h = characterAction c' h ∘ₗ
      LinearMap.mulLeft ℂ (Function.update (1 : ι → ℂ) q (c q h / c' q h)) := by
    refine LinearMap.ext fun m => funext fun k => ?_
    rcases eq_or_ne k q with rfl | hk
    · simp [characterAction]
      field_simp
    · simp [characterAction, hk, hc k hk]
  rw [← map_mulLeft_update]
  show ExteriorAlgebra.map _ v = ExteriorAlgebra.map _ (ExteriorAlgebra.map _ v)
  rw [e, ← ExteriorAlgebra.map_comp_map]
  rfl

/-- Products with a generator, between two actions that agree on the others. -/
theorem genMul_exteriorRep (hc : ∀ k ≠ q, c k h = c' k h) :
    (c' q h : ℂ) • genMul q (exteriorRep c h v) = exteriorRep c' h (genMul q v) := by
  have e : characterAction c' h (Pi.single q 1) = (c' q h : ℂ) • Pi.single q 1 := by
    funext k
    rcases eq_or_ne k q with rfl | hk
    · simp [characterAction]
    · simp [characterAction, hk]
  have h1 : ∀ w, exteriorRep c' h (genMul q w) = (c' q h : ℂ) • genMul q (exteriorRep c' h w) :=
    fun w => by
      show ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ _ * w) = _
      rw [map_mul, ExteriorAlgebra.map_apply_ι, e, map_smul, smul_mul_assoc]
      rfl
  rw [exteriorRep_eq v hc, ← h1]
  simp

/-- Contractions by a generator, between two actions that agree on the others. -/
theorem genContract_exteriorRep (hc : ∀ k ≠ q, c k h = c' k h) :
    genContract q (exteriorRep c h v) = (c q h : ℂ) • exteriorRep c' h (genContract q v) := by
  have h1 : ∀ w, genContract q (exteriorRep c' h w) =
      (c' q h : ℂ) • exteriorRep c' h (genContract q w) := fun w => by
    have e : (LinearMap.proj q : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ characterAction c' h =
        (c' q h : ℂ) • LinearMap.proj q := LinearMap.ext fun x => rfl
    refine (contractLeft_map _ _ w).trans ?_
    rw [e, map_smul, LinearMap.smul_apply, map_smul]
    rfl
  rw [exteriorRep_eq v hc, h1, map_add, map_smul, genContract_genContract, zero_add,
    genContract_genMul, genContract_genContract, map_zero, sub_zero, map_smul, smul_smul]
  congr 1
  field_simp

/-- The part without a generator, between two actions that agree on the others. -/
theorem genContract_genMul_exteriorRep (hc : ∀ k ≠ q, c k h = c' k h) :
    genContract q (genMul q (exteriorRep c h v)) =
      exteriorRep c' h (genContract q (genMul q v)) := by
  have h1 := congrArg (genContract q) (genMul_exteriorRep v hc)
  rw [map_smul, genContract_exteriorRep _ fun k _ => rfl] at h1
  exact (smul_right_inj (Units.ne_zero (c' q h))).1 h1

/-- The part with a generator, between two actions that agree on the others. -/
theorem genMul_genContract_exteriorRep (hc : ∀ k ≠ q, c k h = c' k h) :
    genMul q (genContract q (exteriorRep c h v)) =
      (c q h / c' q h : ℂ) • exteriorRep c' h (genMul q (genContract q v)) := by
  rw [genContract_exteriorRep v hc, map_smul, ← genMul_exteriorRep _ fun k _ => rfl, smul_smul,
    div_mul_cancel₀ _ (Units.ne_zero _)]

end Action

end FurtherTheory
