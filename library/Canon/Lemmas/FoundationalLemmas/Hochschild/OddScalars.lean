import Canon.Lemmas.FoundationalLemmas.Hochschild.FreeFlat
import Canon.Lemmas.FoundationalLemmas.Hochschild.ScalarRelations
import Canon.Lemmas.FoundationalLemmas.Hochschild.TwoOddGenerators
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# An algebra over a ground ring with odd scalars

The exterior algebra on `i` and `j` is a free algebra, with basis `1` and `j`, over the exterior
algebra on `ε`, which acts through `ε ↦ i`.  The odd scalar commutes with `j` up to the Koszul
sign and not on the nose.  In `HH_{1,2}` the class of `j ⊗ j` has infinite order, while `i ⊗ i`
is zero, for `i` is a scalar and `i i = 0`.  The chain `i ⊗ i ⊗ j` is zero in the tensors over
the scalars and so a cycle, although its boundary over the integers is not zero.
-/

open Algebra Algebra.GradedHochschildHomology FoundationalLemmas.HochschildKoszul
  FoundationalLemmas.OddGenerator
open scoped DualNumber Quaternion

namespace FoundationalLemmas.TwoOddGenerators

attribute [local instance] gradedRing
attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- The map `ℤ[ε] → ℍ[ℤ,0,0,0]` with `ε ↦ i`. -/
def epsHom : ℤ[ε] →+* Ext2 where
  toFun x := ⟨TrivSqZeroExt.fst x, TrivSqZeroExt.snd x, 0, 0⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_comm]

/-- The algebra on `i` and `j` as a module over `ℤ[ε]`, with `ε` acting as `i`; to be used as a
local instance. -/
@[instance_reducible]
def epsModule : Module ℤ[ε] Ext2 :=
  Module.compHom Ext2 epsHom

attribute [local instance] epsModule

/-- A scalar acts by multiplication with its image. -/
theorem eps_smul_eq (r : ℤ[ε]) (x : Ext2) : r • x = epsHom r * x :=
  rfl

/-- The scalars act through the left factor of a product. -/
theorem isScalarTower_eps : IsScalarTower ℤ[ε] Ext2 Ext2 :=
  ⟨fun r a b => by simp only [eps_smul_eq, smul_eq_mul, mul_assoc]⟩

/-- The inclusion keeps the degree. -/
theorem epsHom_mem {n : ℤ} {r : ℤ[ε]} (hr : r ∈ epsGrading ℤ 1 n) : epsHom r ∈ extGrading n :=
  ⟨hr.1, fun h => ⟨hr.2 h, rfl⟩, fun _ => rfl⟩

/-- The scalars add degrees. -/
theorem gradedSMul_eps : SetLike.GradedSMul (epsGrading ℤ 1) extGrading where
  smul_mem := by
    intro m n r a hr ha
    exact gradedMonoid_extGrading.mul_mem (epsHom_mem hr) ha

/-- The algebra on `i` and `j` is a graded algebra over `ℤ[ε]`: the scalars commute with it up
to the Koszul sign. -/
theorem mul_eps_smul_one ⦃m n : ℤ⦄ ⦃r : ℤ[ε]⦄ ⦃a : Ext2⦄ (hr : r ∈ epsGrading ℤ 1 m)
    (ha : a ∈ extGrading n) : a * (r • 1) = Int.negOnePow (m * n) • (r • a) := by
  rw [eps_smul_eq, eps_smul_eq, mul_one, extGrading_comm ha (epsHom_mem hr), mul_comm n m]

/-- The algebra on `i` and `j` is a graded bimodule over itself relative to `ℤ[ε]`. -/
theorem eps_smul_one_smul ⦃m n : ℤ⦄ ⦃r : ℤ[ε]⦄ ⦃x : Ext2⦄ (hr : r ∈ epsGrading ℤ 1 m)
    (hx : x ∈ extGrading n) :
    (r • (1 : Ext2)) • x = Int.negOnePow (m * n) • (MulOpposite.op (r • (1 : Ext2)) • x) := by
  rw [eps_smul_eq, mul_one, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  exact extGrading_comm (epsHom_mem hr) hx

/-- The odd scalar does not commute with `j` without the sign. -/
theorem mul_eps_smul_one_ne :
    (⟨0, 0, 1, 0⟩ : Ext2) * ((ε : ℤ[ε]) • 1) ≠ (ε : ℤ[ε]) • (⟨0, 0, 1, 0⟩ : Ext2) := by
  intro h
  simpa [eps_smul_eq, epsHom] using congrArg QuaternionAlgebra.imK h

/-- The coordinates in `1` and `j`. -/
def epsCoordinates : Ext2 ≃ₗ[ℤ[ε]] ℤ[ε] × ℤ[ε] where
  toFun x := (TrivSqZeroExt.inl x.re + TrivSqZeroExt.inr x.imI,
    TrivSqZeroExt.inl x.imJ + TrivSqZeroExt.inr x.imK)
  invFun p := ⟨TrivSqZeroExt.fst p.1, TrivSqZeroExt.snd p.1, TrivSqZeroExt.fst p.2,
    TrivSqZeroExt.snd p.2⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp [eps_smul_eq, epsHom, mul_comm]
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The algebra on `i` and `j` is free, so flat by equations, over `ℤ[ε]`. -/
theorem isFlatByEquations_eps : IsFlatByEquations ℤ[ε] Ext2 :=
  isFlatByEquations_of_basis ((Module.Basis.finTwoProd ℤ[ε]).map epsCoordinates.symm)

/-- The coefficient of `j` as an additive map. -/
def imJHom : Ext2 →+ ℤ where
  toFun := QuaternionAlgebra.imJ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The product of the coefficients of `j` in all factors of a chain. -/
noncomputable def jPairing (p : ℕ) : chains ℤ Ext2 Ext2 p →+ ℤ :=
  (chainPairing imJHom imJHom p).toAddMonoidHom

/-- The pairing of a tensor. -/
theorem jPairing_tmul (m a : Ext2) :
    jPairing 1 (tmul ℤ Ext2 Ext2 0 m a) = m.imJ * a.imJ :=
  rfl

/-- The boundary of a homogeneous tensor of degree two, face by face. -/
theorem koszulBoundary_one_tmul {i k n : ℤ} {m a b : Ext2} (hm : m ∈ extGrading i)
    (ha : a ∈ extGrading k) (hb : b ∈ extGrading n) :
    koszulBoundary extGrading extGrading 1
        (tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 m a) b) =
      tmul ℤ Ext2 Ext2 0 (m * a : Ext2) b + (-1 : ℤ) • tmul ℤ Ext2 Ext2 0 m (a * b) +
        ((Int.negOnePow ((i + k) * n) : ℤˣ) : ℤ) • tmul ℤ Ext2 Ext2 0 (b * m : Ext2) a := by
  have h1 : ∀ x : chains ℤ Ext2 Ext2 0,
      innerBoundary ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 x a) b) =
        tmul ℤ Ext2 Ext2 0 (innerBoundary ℤ Ext2 Ext2 0 (tmul ℤ Ext2 Ext2 0 x a)) b +
          (-1 : ℤ) • tmul ℤ Ext2 Ext2 0 x (a * b) := by
    intro x
    rw [innerBoundary_succ_tmul, rightMul_succ_tmul, chains_zsmul]
    simp
  refine (koszulBoundary_tmul 1 (tmul_mem_degree (p := 0) hm ha) hb).trans ?_
  refine congrArg₂ (· + ·) (h1 m) ?_
  rw [show (1 : ℕ) + 1 = 2 from rfl, neg_one_sq, one_mul]
  rfl

/-- The pairing vanishes on the relations over `ℤ[ε]`: a scalar has no component at `j`. -/
theorem jPairing_scalarRelations {z : chains ℤ Ext2 Ext2 1}
    (hz : z ∈ scalarRelations extGrading extGrading (epsGrading ℤ 1) 1) : jPairing 1 z = 0 := by
  refine AddSubgroup.mem_bot.1 (map_mem_of_mem_scalarRelations (jPairing 1) ⊥ ?_ ?_ hz)
  · intro y hy a
    obtain rfl : y = 0 := AddSubgroup.mem_bot.1 hy
    simp
  · intro i j k x _ r _ a _
    revert x
    intro (x : Ext2) _
    rw [AddSubgroup.mem_bot, map_sub, sub_eq_zero]
    show (MulOpposite.op (r • (1 : Ext2)) • x).imJ * a.imJ = x.imJ * (r • a).imJ
    simp [eps_smul_eq, epsHom, mul_assoc]

/-- The pairing vanishes on the boundary of a homogeneous tensor of degree two. -/
theorem jPairing_koszulBoundary_tmul {i k n : ℤ} {m a b : Ext2} (hm : m ∈ extGrading i)
    (ha : a ∈ extGrading k) (hb : b ∈ extGrading n) :
    jPairing 1 (koszulBoundary extGrading extGrading 1
      (tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 m a) b)) = 0 := by
  rw [koszulBoundary_one_tmul hm ha hb, map_add, map_add, map_zsmul, map_zsmul, jPairing_tmul,
    jPairing_tmul, jPairing_tmul]
  have e : ∀ x y : Ext2, (x * y).imJ = x.re * y.imJ + x.imJ * y.re := fun x y => by simp
  simp only [e, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(hb.2.1 zero_ne_one).2]
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one]
    ring
  rw [hb.1 hn]
  rcases eq_or_ne n 1 with rfl | hn1
  · rcases eq_or_ne k 1 with rfl | hk
    · rcases eq_or_ne i 0 with rfl | hi
      · simp only [zero_add, mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one]
        ring
      · rw [hm.1 hi]
        ring
    · rw [(ha.2.1 hk).2]
      ring
  · rw [(hb.2.1 hn1).2]
    ring

/-- The pairing vanishes on all boundaries. -/
theorem jPairing_koszulBoundaries {q : ℤ} {z : chains ℤ Ext2 Ext2 1}
    (hz : z ∈ koszulBoundaries extGrading extGrading (epsGrading ℤ 1) 1 q) : jPairing 1 z = 0 := by
  obtain ⟨y, ⟨w, hw, rfl⟩, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hz
  rw [map_add, jPairing_scalarRelations hs, add_zero]
  let g : chains ℤ Ext2 Ext2 2 →+ ℤ :=
    (jPairing 1).comp (koszulBoundary extGrading extGrading 1).toAddMonoidHom
  refine AddSubgroup.mem_bot.1 (map_mem_of_mem_degree g ⊥ ?_ hw)
  intro i n _ y hy b hb
  let g' : chains ℤ Ext2 Ext2 1 →+ ℤ :=
    g.comp (AddMonoidHom.mk' (fun u => tmul ℤ Ext2 Ext2 1 u b) fun u v => by
      rw [map_add, LinearMap.add_apply])
  refine map_mem_of_mem_degree g' ⊥ ?_ hy
  intro i k _ m hm a ha
  exact AddSubgroup.mem_bot.2 (jPairing_koszulBoundary_tmul hm ha hb)

/-- The chain `j ⊗ j` is a cycle of degree one and internal degree two. -/
theorem j_tmul_j_mem_koszulCycles :
    tmul ℤ Ext2 Ext2 0 (⟨0, 0, 1, 0⟩ : Ext2) ⟨0, 0, 1, 0⟩ ∈
      koszulCycles extGrading extGrading (epsGrading ℤ 1) 1 2 :=
  ⟨tmul_mem_degree_of_eq (R := ℤ) (p := 0) (by norm_num) i_mul_j_mem_extGrading.2.1
      i_mul_j_mem_extGrading.2.1,
    AddSubgroup.mem_bot.2 (koszulBoundary_zero_eq_zero extGrading extGrading_comm _)⟩

attribute [local instance] isScalarTower_eps gradedSMul_eps

/-- Over odd scalars, in `HH_{1,2}` the class of `j ⊗ j` has infinite order. -/
theorem zsmul_classOf_j_tmul_j_ne_zero [SetLike.GradedSMul (opGrading extGrading) extGrading]
    {c : ℤ} (hc : c ≠ 0) :
    c • classOf (epsGrading ℤ 1) extGrading extGrading
      (fun _ _ _ _ hr hs => epsGrading_comm hr hs) mul_eps_smul_one eps_smul_one_smul
      isFlatByEquations_eps 1 2 ⟨_, j_tmul_j_mem_koszulCycles⟩ ≠ 0 := by
  intro h
  rw [← map_zsmul] at h
  have hb := jPairing_koszulBoundaries (AddSubgroup.mem_addSubgroupOf.1
    ((QuotientAddGroup.eq_zero_iff _).1 h))
  rw [AddSubgroup.coe_zsmul, map_zsmul, jPairing_tmul] at hb
  simp at hb
  exact hc hb

/-- The chain `i ⊗ i` is zero in the tensors over `ℤ[ε]`, the scalar `i` moving across. -/
theorem i_tmul_i_mem_scalarRelations :
    tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩ ∈
      scalarRelations extGrading extGrading (epsGrading ℤ 1) 1 := by
  have h := balance_mem_scalarRelations (p := 0) (𝒜 := extGrading) (ℳ := extGrading)
    (show (⟨0, 1, 0, 0⟩ : Ext2) ∈ degree ℤ extGrading extGrading 0 1 from
      i_mul_j_mem_extGrading.1) (eps_mem_epsGrading (R := ℤ) 1)
    (SetLike.GradedOne.one_mem (A := extGrading))
  have e : (ε : ℤ[ε]) • (1 : Ext2) = ⟨0, 1, 0, 0⟩ := by ext <;> simp [eps_smul_eq, epsHom]
  have e2 : rightMul ℤ Ext2 Ext2 0
      (tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩) = 0 := by
    show (⟨0, 1, 0, 0⟩ : Ext2) * ⟨0, 1, 0, 0⟩ = (0 : Ext2)
    ext <;> simp
  rw [e, e2, map_zero, LinearMap.zero_apply, zero_sub] at h
  exact neg_mem_iff.1 h

/-- The chain `i ⊗ i ⊗ j` is a cycle in the tensors over `ℤ[ε]`, for it is zero there, and its
boundary over the integers is not zero. -/
theorem i_i_j_mem_koszulCycles [SetLike.GradedSMul (opGrading extGrading) extGrading] :
    tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩ ∈
        koszulCycles extGrading extGrading (epsGrading ℤ 1) 2 3 ∧
      koszulBoundary extGrading extGrading 1
        (tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩)
          ⟨0, 0, 1, 0⟩) ≠ 0 := by
  obtain ⟨hi, hj, -, -⟩ := i_mul_j_mem_extGrading
  have hd := tmul_mem_degree (R := ℤ) (p := 0) (𝒜 := extGrading) (ℳ := extGrading) hi hi
  refine ⟨⟨tmul_mem_degree_of_eq (R := ℤ) (by norm_num) hd hj, AddSubgroup.mem_comap.2
    (koszulBoundary_mem_scalarRelations mul_eps_smul_one eps_smul_one_smul 1
      (tmul_mem_scalarRelations 1 i_tmul_i_mem_scalarRelations _))⟩, fun h => ?_⟩
  let f : Ext2 →+ ℤ := ⟨⟨QuaternionAlgebra.imI, rfl⟩, fun _ _ => rfl⟩
  let g : Ext2 →+ ℤ := ⟨⟨QuaternionAlgebra.imK, rfl⟩, fun _ _ => rfl⟩
  have h' := congrArg (chainPairing f g 1) h
  rw [koszulBoundary_one_tmul hi hi hj, map_add, map_add, map_zsmul, map_zsmul, map_zero] at h'
  change ((⟨0, 1, 0, 0⟩ : Ext2) * ⟨0, 1, 0, 0⟩).imI * (⟨0, 0, 1, 0⟩ : Ext2).imK +
      (-1 : ℤ) • ((⟨0, 1, 0, 0⟩ : Ext2).imI *
        ((⟨0, 1, 0, 0⟩ : Ext2) * ⟨0, 0, 1, 0⟩).imK) +
      ((Int.negOnePow ((1 + 1) * 1) : ℤˣ) : ℤ) •
        (((⟨0, 0, 1, 0⟩ : Ext2) * ⟨0, 1, 0, 0⟩).imI * (⟨0, 1, 0, 0⟩ : Ext2).imK) = 0 at h'
  simp at h'

end FoundationalLemmas.TwoOddGenerators
