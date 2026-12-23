import Canon.Lemmas.Links2.BorderedKnot.ShiftProducts
import Canon.Published2.BorderedKnot.InverseModule

/-!
# The inverse module is a complex

The differential of the inverse module of the canonical type `DD` bimodule is the sum of the
differentials of the two algebras and of terms that multiply by one algebra before a map and by the
other algebra after it.  Its square is therefore given by products in the two algebras.

## Main statements

* `Published2.BorderedKnot.inverseDifferential_inverseDifferential`: the differential squares to
  zero on the inverse module.
* `Published2.BorderedKnot.inverseDifferential_mem`: it preserves the inverse module.
* `Published2.BorderedKnot.inverseDifferential_idempotent`: the pair of complementary idempotents
  is a cycle.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot SliceAlgebra SliceState

variable {m k : ℕ} {S : Finset ℕ}

/-- The linear maps from the dual algebra to the algebra. -/
abbrev DualMaps (m k : ℕ) (S : Finset ℕ) : Type :=
  SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S

/-- Multiplication by an element of the dual algebra before a map and by an element of the algebra
after it. -/
noncomputable def twist (u : SliceAlgebra m k S)
    (v : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) :
    Module.End SliceField (DualMaps m k S) where
  toFun φ := mulHom u ∘ₗ φ ∘ₗ mulHom.flip v
  map_add' φ ψ := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c φ := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

theorem twist_apply (u : SliceAlgebra m k S) (v) (φ : DualMaps m k S) (ξ) :
    twist u v φ ξ = u * φ (ξ * v) :=
  rfl

theorem twist_mul_twist (u u' : SliceAlgebra m k S) (v v') :
    twist u v * twist u' v' = twist (u * u') (v * v') := by
  refine LinearMap.ext fun φ => LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, twist_apply, mul_assoc]

/-- The differentials of the two algebras. -/
noncomputable def bothDifferentials : Module.End SliceField (DualMaps m k S) where
  toFun φ := differential ∘ₗ φ + φ ∘ₗ differential
  map_add' φ ψ := by simp only [LinearMap.add_comp, LinearMap.comp_add]; abel
  map_smul' c φ := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

theorem bothDifferentials_apply (φ : DualMaps m k S) (ξ) :
    bothDifferentials φ ξ = differential (φ ξ) + φ (differential ξ) :=
  rfl

theorem add_self_end (f : Module.End SliceField (DualMaps m k S)) : f + f = 0 :=
  ZModModule.add_self f

theorem add_self_slice (a : SliceAlgebra m k S) : a + a = 0 :=
  ZModModule.add_self a

theorem bothDifferentials_mul_self :
    (bothDifferentials : Module.End SliceField (DualMaps m k S)) * bothDifferentials = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, bothDifferentials_apply, map_add, differential_differential,
    map_zero, zero_add, add_zero, LinearMap.zero_apply, add_self_slice]

theorem bothDifferentials_mul_twist (u : SliceAlgebra m k S) (v) :
    bothDifferentials * twist u v + twist u v * bothDifferentials =
      twist (differential u) v + twist u (differential v) := by
  refine LinearMap.ext fun φ => LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, bothDifferentials_apply, twist_apply,
    differential_mul, map_add, mul_add]
  refine Eq.trans (b := differential u * φ (ξ * v) + u * φ (ξ * differential v) +
    (u * differential (φ (ξ * v)) + u * differential (φ (ξ * v))) +
      (u * φ (differential ξ * v) + u * φ (differential ξ * v))) (by abel) ?_
  rw [add_self_slice, add_self_slice, add_zero, add_zero]

/-- The terms of the shifts at one point. -/
noncomputable def shiftTwist (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    Module.End SliceField (DualMaps m k S) :=
  twist (leftShift i) (rightShift i) + twist (rightShift i) (leftShift i)

open Classical in
/-- The terms of the variable and of the exterior generator at one point. -/
noncomputable def pointTwist (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    Module.End SliceField (DualMaps m k S) :=
  if i ∈ S then twist (genC i) (varU i) else twist (varU i) (genC i)

theorem inverseDifferential_eq (φ : DualMaps m k S) :
    inverseDifferential φ = (bothDifferentials + ∑ i ∈ Finset.Icc 1 m, shiftTwist m k S i +
      ∑ i ∈ Finset.Icc 1 m, pointTwist m k S i : Module.End SliceField (DualMaps m k S)) φ := by
  classical
  refine LinearMap.ext fun ξ => ?_
  have e : ∑ i ∈ Finset.Icc 1 m, pointTwist m k S i φ ξ =
      ∑ i ∈ Finset.Icc 1 m ∩ S, genC i * φ (ξ * varU i) +
        ∑ i ∈ Finset.Icc 1 m \ S, varU i * φ (ξ * genC i) := by
    rw [← Finset.sum_inter_add_sum_sdiff (Finset.Icc 1 m) S]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · rw [pointTwist, if_pos (Finset.mem_inter.1 hi).2]
      rfl
    · rw [pointTwist, if_neg (Finset.mem_sdiff.1 hi).2]
      rfl
  simp only [LinearMap.add_apply, LinearMap.sum_apply, e, ← add_assoc]
  rfl

theorem differential_monomial (x y : IdemState m k) (W : ℕ → ℕ) :
    differential (monomial S x y W) = 0 := by
  rw [monomial, differential_ofOption _ ∅ fun p hp => ?_, Finset.sum_empty]
  rw [(PureElement.states_of_ofData hp).2.2]

theorem differential_leftShift (i : ℕ) : differential (leftShift i : SliceAlgebra m k S) = 0 := by
  classical
  rw [leftShift_eq, map_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs
  · exact differential_monomial u v _
  · exact map_zero _

theorem differential_rightShift (i : ℕ) : differential (rightShift i : SliceAlgebra m k S) = 0 := by
  classical
  rw [rightShift_eq, map_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs
  · exact differential_monomial u v _
  · exact map_zero _

theorem differential_varU (i : ℕ) : differential (varU i : SliceAlgebra m k S) = 0 := by
  rw [varU_eq_sum, map_sum]
  exact Finset.sum_eq_zero fun u _ => differential_monomial u u _

theorem twist_zero_left (v) : twist (0 : SliceAlgebra m k S) v = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun ξ => ?_
  simp [twist_apply]

theorem twist_zero_right (u : SliceAlgebra m k S) : twist u 0 = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun ξ => ?_
  simp [twist_apply]

theorem bothDifferentials_mul_shiftTwist (i : ℕ) :
    bothDifferentials * shiftTwist m k S i + shiftTwist m k S i * bothDifferentials = 0 := by
  rw [shiftTwist, mul_add, add_mul, add_add_add_comm, bothDifferentials_mul_twist,
    bothDifferentials_mul_twist]
  simp only [differential_leftShift, differential_rightShift, twist_zero_left, twist_zero_right,
    add_zero]

theorem bothDifferentials_mul_pointTwist {i : ℕ} (hi : i ∈ Finset.Icc 1 m) :
    bothDifferentials * pointTwist m k S i + pointTwist m k S i * bothDifferentials =
      twist (varU i) (varU i) := by
  unfold pointTwist
  split_ifs with h
  · rw [bothDifferentials_mul_twist, differential_genC i h hi, differential_varU, twist_zero_right,
      add_zero]
  · rw [bothDifferentials_mul_twist, differential_genC i (Finset.mem_sdiff.2 ⟨hi, h⟩) hi,
      differential_varU, twist_zero_left, zero_add]

theorem pointTwist_mul_twist {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (u : SliceAlgebra m k S) (v) :
    pointTwist m k S i * twist u v = twist u v * pointTwist m k S i := by
  unfold pointTwist
  split_ifs with h <;>
    rw [twist_mul_twist, twist_mul_twist, genC_mul_comm, varU_mul_comm i hi]

theorem pointTwist_mul_self (i : ℕ) : pointTwist m k S i * pointTwist m k S i = 0 := by
  unfold pointTwist
  split_ifs with h <;> rw [twist_mul_twist, genC_mul_self]
  · exact twist_zero_left _
  · exact twist_zero_right _

/-- A double sum of terms that are symmetric in the two indices is the sum over the diagonal. -/
theorem sum_sum_of_symm {V : Type*} [AddCommGroup V] [Module SliceField V] {s : Finset ℕ}
    {f : ℕ → ℕ → V} (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = ∑ i ∈ s, f i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih fun i hi j hj => hf i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    have e : ∑ i ∈ s, ∑ j ∈ insert a s, f i j = ∑ i ∈ s, f a i + ∑ i ∈ s, ∑ j ∈ s, f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, hf i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)]
    rw [e, add_assoc, ← add_assoc (∑ i ∈ s, f a i), ZModModule.add_self, zero_add]

/-- The linear form `a` on the dual algebra and the element `b` of the algebra have complementary
left idempotents, the one of `b` being `x`. -/
structure IsPair (x : IdemState m k)
    (a : Module.Dual SliceField (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)))
    (b : SliceAlgebra m k S) : Prop where
  left : ∀ ξ, a (ξ * idempotent (complement x)) = a ξ
  right : idempotent x * b = b

variable {x y : IdemState m k}
  {a : Module.Dual SliceField (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S))}
  {b : SliceAlgebra m k S}

theorem mul_smul_slice (c : SliceField) (u v : SliceAlgebra m k S) : u * c • v = c • (u * v) :=
  map_smul (mulHom u) c v

theorem smul_mul_slice (c : SliceField) (u v : SliceAlgebra m k S) : c • u * v = c • (u * v) := by
  rw [mul_def, map_smul]
  rfl

theorem IsPair.twist_apply (h : IsPair x a b) (u : SliceAlgebra m k S) (v) (ξ) :
    twist u v (a.smulRight b) ξ =
      a (ξ * (v * idempotent (complement x))) • (u * idempotent x * b) := by
  rw [Published2.BorderedKnot.twist_apply, LinearMap.smulRight_apply, mul_smul_slice, mul_assoc,
    h.right, ← mul_assoc, h.left]

theorem IsPair.shiftTwist_apply {i : ℕ} (h : IsPair x a b) (hy : IsStep i x y) (ξ) :
    shiftTwist m k S i (a.smulRight b) ξ =
      a (ξ * monomial _ (complement y) (complement x) (Pi.single i 1)) •
        (monomial S y x (Pi.single i 1) * b) := by
  rw [shiftTwist, LinearMap.add_apply, LinearMap.add_apply, h.twist_apply, h.twist_apply]
  rcases hy with hy | hy
  · rw [leftShift_mul_idempotent hy, rightShift_mul_idempotent hy.complement,
      rightShift_mul_idempotent_eq_zero fun z hz => hy.2.2.1 (isRightStep_iff.1 hz).2.2.1.2,
      zero_mul, smul_zero, add_zero]
  · rw [rightShift_mul_idempotent hy, leftShift_mul_idempotent hy.complement,
      leftShift_mul_idempotent_eq_zero fun z hz => hz.2.2.1 (isRightStep_iff.1 hy).2.2.1.2,
      zero_mul, smul_zero, zero_add]

theorem IsPair.shiftTwist_eq_zero {i : ℕ} (h : IsPair x a b) (hy : ∀ y, ¬ IsStep i x y) :
    shiftTwist m k S i (a.smulRight b) = 0 := by
  refine LinearMap.ext fun ξ => ?_
  rw [shiftTwist, LinearMap.add_apply, LinearMap.add_apply, h.twist_apply, h.twist_apply,
    leftShift_mul_idempotent_eq_zero fun z hz => hy z (Or.inl hz),
    rightShift_mul_idempotent_eq_zero fun z hz => hy z (Or.inr hz)]
  simp

theorem isPair_step {i : ℕ} (hy : IsStep i x y) :
    IsPair y (a ∘ₗ mulHom.flip (monomial _ (complement y) (complement x) (Pi.single i 1)))
      (monomial S y x (Pi.single i 1) * b) := by
  constructor
  · intro ξ
    show a (ξ * idempotent (complement y) * monomial _ _ _ _) = a (ξ * monomial _ _ _ _)
    rw [mul_assoc, idempotent_eq, monomial_mul (isWeight_zero _) hy.complement.symm.isWeight]
    simp only [zero_add]
  · rw [← mul_assoc, idempotent_eq, monomial_mul (isWeight_zero _) hy.symm.isWeight]
    simp only [zero_add]

theorem IsPair.shiftTwist_eq {i : ℕ} (h : IsPair x a b) (hy : IsStep i x y) :
    shiftTwist m k S i (a.smulRight b) =
      (a ∘ₗ mulHom.flip (monomial _ (complement y) (complement x) (Pi.single i 1))).smulRight
        (monomial S y x (Pi.single i 1) * b) :=
  LinearMap.ext fun ξ => h.shiftTwist_apply hy ξ

theorem IsPair.shiftTwist_shiftTwist {i j : ℕ} {z : IdemState m k} (h : IsPair x a b)
    (hy : IsStep i x y) (hz : IsStep j y z) (ξ) :
    shiftTwist m k S j (shiftTwist m k S i (a.smulRight b)) ξ =
      a (ξ * monomial _ (complement z) (complement x)
        fun t => (Pi.single j 1 : ℕ → ℕ) t + (Pi.single i 1 : ℕ → ℕ) t) •
        (monomial S z x (fun t => (Pi.single j 1 : ℕ → ℕ) t + (Pi.single i 1 : ℕ → ℕ) t) * b) := by
  have e1 := monomial_mul (S := S) hz.symm.isWeight hy.symm.isWeight
  have e2 := monomial_mul (S := Finset.Icc 1 m \ S) hz.complement.symm.isWeight
    hy.complement.symm.isWeight
  rw [h.shiftTwist_eq hy, ← e1, ← e2, mul_assoc, ← mul_assoc ξ]
  exact (isPair_step hy).shiftTwist_apply hz ξ

theorem IsPair.shiftTwist_shiftTwist_eq_zero {i j : ℕ} (h : IsPair x a b)
    (hn : ∀ y z, IsStep i x y → ¬ IsStep j y z) :
    shiftTwist m k S j (shiftTwist m k S i (a.smulRight b)) = 0 := by
  by_cases hy : ∃ y, IsStep i x y
  · obtain ⟨y, hy⟩ := hy
    rw [h.shiftTwist_eq hy]
    exact (isPair_step hy).shiftTwist_eq_zero fun z => hn y z hy
  · rw [h.shiftTwist_eq_zero fun y hy' => hy ⟨y, hy'⟩, map_zero]

theorem IsPair.shiftTwist_near {i j : ℕ} (h : IsPair x a b) (hij : i + 1 = j ∨ j + 1 = i) :
    shiftTwist m k S j (shiftTwist m k S i (a.smulRight b)) = 0 := by
  by_cases hs : ∃ y z, IsStep i x y ∧ IsStep j y z
  · obtain ⟨y, z, hy, hz⟩ := hs
    refine LinearMap.ext fun ξ => ?_
    rw [h.shiftTwist_shiftTwist hy hz]
    rcases hy.far hij hz with hf | hf <;> simp [monomial_eq_zero _ hf]
  · exact h.shiftTwist_shiftTwist_eq_zero fun y z hy hz => hs ⟨y, z, hy, hz⟩

theorem IsPair.shiftTwist_comm {i j : ℕ} (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m)
    (h : IsPair x a b) : shiftTwist m k S j (shiftTwist m k S i (a.smulRight b)) =
      shiftTwist m k S i (shiftTwist m k S j (a.smulRight b)) := by
  by_cases h1 : i = j
  · rw [h1]
  by_cases h2 : i + 1 = j ∨ j + 1 = i
  · rw [h.shiftTwist_near h2, h.shiftTwist_near h2.symm]
  have h3 : i + 1 < j ∨ j + 1 < i := by omega
  by_cases hs : ∃ y z, IsStep i x y ∧ IsStep j y z
  · obtain ⟨y, z, hy, hz⟩ := hs
    obtain ⟨w, hw, hw'⟩ := hy.comm h3 hj hz
    refine LinearMap.ext fun ξ => ?_
    rw [h.shiftTwist_shiftTwist hy hz, h.shiftTwist_shiftTwist hw hw']
    simp only [add_comm]
  · rw [h.shiftTwist_shiftTwist_eq_zero fun y z hy hz => hs ⟨y, z, hy, hz⟩,
      h.shiftTwist_shiftTwist_eq_zero fun w z hw hw' => ?_]
    obtain ⟨y, hy, hz⟩ := hw.comm h3.symm hi hw'
    exact hs ⟨y, z, hy, hz⟩

theorem IsPair.shiftTwist_self {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (h : IsPair x a b) :
    shiftTwist m k S i (shiftTwist m k S i (a.smulRight b)) =
      twist (varU i) (varU i) (a.smulRight b) := by
  refine LinearMap.ext fun ξ => ?_
  rw [h.twist_apply, varU_mul_idempotent hi, varU_mul_idempotent hi]
  by_cases hs : i - 1 ∈ x.1 ↔ i ∉ x.1
  · obtain ⟨y, hy⟩ := exists_isStep hi hs
    have e : (fun t => (Pi.single i 1 : ℕ → ℕ) t + (Pi.single i 1 : ℕ → ℕ) t) = Pi.single i 2 := by
      funext t
      by_cases ht : t = i <;> simp [ht]
    rw [h.shiftTwist_shiftTwist hy hy.symm, e]
  · rw [h.shiftTwist_eq_zero fun y hy => hs (isStep_iff.1 hy).2.1, map_zero, LinearMap.zero_apply]
    by_cases hi' : i ∈ x.1
    · rw [monomial_single_two_eq_zero (x := complement x) hi, mul_zero, map_zero, zero_smul]
      · exact fun hf => (Finset.mem_sdiff.1 hf).2 (by tauto)
      · exact fun hf => (Finset.mem_sdiff.1 hf).2 hi'
    · rw [monomial_single_two_eq_zero (x := x) hi (by tauto) hi', zero_mul, smul_zero]

theorem pointTwist_mul_pointTwist {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (j : ℕ) :
    pointTwist m k S i * pointTwist m k S j = pointTwist m k S j * pointTwist m k S i := by
  by_cases h : j ∈ S
  · rw [pointTwist.eq_def m k S j, if_pos h, pointTwist_mul_twist hi]
  · rw [pointTwist.eq_def m k S j, if_neg h, pointTwist_mul_twist hi]

theorem pointTwist_mul_shiftTwist {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (j : ℕ) :
    pointTwist m k S i * shiftTwist m k S j = shiftTwist m k S j * pointTwist m k S i := by
  rw [shiftTwist, mul_add, add_mul, pointTwist_mul_twist hi, pointTwist_mul_twist hi]

/-- The terms of the shifts at all points. -/
noncomputable def shiftTwists (m k : ℕ) (S : Finset ℕ) : Module.End SliceField (DualMaps m k S) :=
  ∑ i ∈ Finset.Icc 1 m, shiftTwist m k S i

/-- The terms of the variables and exterior generators at all points. -/
noncomputable def pointTwists (m k : ℕ) (S : Finset ℕ) : Module.End SliceField (DualMaps m k S) :=
  ∑ i ∈ Finset.Icc 1 m, pointTwist m k S i

theorem bothDifferentials_shiftTwists :
    bothDifferentials * shiftTwists m k S + shiftTwists m k S * bothDifferentials = 0 := by
  rw [shiftTwists, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => bothDifferentials_mul_shiftTwist i

theorem bothDifferentials_pointTwists :
    bothDifferentials * pointTwists m k S + pointTwists m k S * bothDifferentials =
      ∑ i ∈ Finset.Icc 1 m, twist (varU i) (varU i) := by
  rw [pointTwists, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => bothDifferentials_mul_pointTwist hi

theorem pointTwists_mul_self : pointTwists m k S * pointTwists m k S = 0 := by
  rw [pointTwists, Finset.sum_mul_sum,
    sum_sum_of_symm fun i hi j _ => pointTwist_mul_pointTwist hi j]
  exact Finset.sum_eq_zero fun i _ => pointTwist_mul_self i

theorem pointTwists_mul_shiftTwists :
    pointTwists m k S * shiftTwists m k S = shiftTwists m k S * pointTwists m k S := by
  rw [pointTwists, shiftTwists, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi =>
    pointTwist_mul_shiftTwist hi j

theorem IsPair.shiftTwists_shiftTwists (h : IsPair x a b) :
    shiftTwists m k S (shiftTwists m k S (a.smulRight b)) =
      (∑ i ∈ Finset.Icc 1 m, twist (varU i) (varU i) :
        Module.End SliceField (DualMaps m k S)) (a.smulRight b) := by
  simp only [shiftTwists, LinearMap.sum_apply, map_sum]
  rw [sum_sum_of_symm fun i hi j hj => h.shiftTwist_comm hi hj]
  exact Finset.sum_congr rfl fun i hi => h.shiftTwist_self hi

theorem sum_mul_sum_self {R : Type*} [Ring R] (D X K : R) (h : K * X = X * K) :
    (D + X + K) * (D + X + K) =
      D * D + (D * X + X * D) + (D * K + K * D) + X * X + K * K + (X * K + X * K) := by
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, h]
  abel

theorem IsPair.inverseDifferential_inverseDifferential (h : IsPair x a b) :
    inverseDifferential (inverseDifferential (a.smulRight b)) = 0 := by
  rw [inverseDifferential_eq, inverseDifferential_eq, ← Module.End.mul_apply]
  refine (DFunLike.congr_fun (sum_mul_sum_self bothDifferentials (shiftTwists m k S)
    (pointTwists m k S) pointTwists_mul_shiftTwists) _).trans ?_
  rw [bothDifferentials_mul_self, bothDifferentials_shiftTwists, bothDifferentials_pointTwists,
    pointTwists_mul_self, ZModModule.add_self (shiftTwists m k S * pointTwists m k S), zero_add,
    zero_add, add_zero, add_zero,
    LinearMap.add_apply, Module.End.mul_apply, h.shiftTwists_shiftTwists]
  exact ZModModule.add_self _

theorem mem_inverseModule (h : IsPair x a b) : a.smulRight b ∈ inverseModule m k S :=
  Submodule.subset_span ⟨x, a, b, h.left, h.right, rfl⟩

/-- Induction on the elements of the inverse module. -/
theorem inverseModule_induction {p : DualMaps m k S → Prop} (h0 : p 0)
    (hadd : ∀ φ ψ, p φ → p ψ → p (φ + ψ))
    (hpair : ∀ x a b, IsPair (m := m) (k := k) (S := S) x a b → p (a.smulRight b))
    {φ : DualMaps m k S} (hφ : φ ∈ inverseModule m k S) : p φ := by
  refine Submodule.span_induction (p := fun φ _ => p φ) ?_ h0 (fun φ ψ _ _ => hadd φ ψ)
    (fun c φ _ h => ?_) hφ
  · rintro _ ⟨x, a, b, h1, h2, rfl⟩
    exact hpair x a b ⟨h1, h2⟩
  · rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]

theorem inverseDifferential_zero : inverseDifferential (0 : DualMaps m k S) = 0 := by
  rw [inverseDifferential_eq, map_zero]

theorem inverseDifferential_add (φ ψ : DualMaps m k S) :
    inverseDifferential (φ + ψ) = inverseDifferential φ + inverseDifferential ψ := by
  simp only [inverseDifferential_eq, map_add]

/-- The differential of the inverse module squares to zero. -/
theorem inverseDifferential_inverseDifferential {φ : DualMaps m k S}
    (hφ : φ ∈ inverseModule m k S) : inverseDifferential (inverseDifferential φ) = 0 := by
  refine inverseModule_induction (p := fun φ => inverseDifferential (inverseDifferential φ) = 0)
    ?_ (fun φ ψ h1 h2 => ?_) (fun x a b h => h.inverseDifferential_inverseDifferential) hφ
  · rw [inverseDifferential_zero, inverseDifferential_zero]
  · rw [inverseDifferential_add, inverseDifferential_add, h1, h2, add_zero]

/-- The differential preserves the inverse module. -/
theorem inverseDifferential_mem {φ : DualMaps m k S} (hφ : φ ∈ inverseModule m k S) :
    inverseDifferential φ ∈ inverseModule m k S := by
  refine inverseModule_induction (p := fun φ => inverseDifferential φ ∈ inverseModule m k S)
    ?_ (fun φ ψ h1 h2 => ?_) (fun x a b h => ?_) hφ
  · rw [inverseDifferential_zero]
    exact zero_mem _
  · rw [inverseDifferential_add]
    exact add_mem h1 h2
  · rw [inverseDifferential_eq]
    refine add_mem (add_mem ?_ ?_) ?_
    · have h1 : IsPair x a (differential b) := by
        refine ⟨h.left, ?_⟩
        have := differential_mul (idempotent x) b
        rw [h.right, idempotent_eq, differential_monomial, zero_mul, zero_add] at this
        rw [idempotent_eq]
        exact this.symm
      have h2 : IsPair x (a ∘ₗ differential) b := by
        refine ⟨fun ξ => ?_, h.right⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply, differential_mul, idempotent_eq,
          differential_monomial, mul_zero, add_zero, ← idempotent_eq, h.left]
      have e : bothDifferentials (a.smulRight b) =
          a.smulRight (differential b) + (a ∘ₗ differential).smulRight b := by
        refine LinearMap.ext fun ξ => ?_
        rw [bothDifferentials_apply, LinearMap.smulRight_apply, map_smul]
        rfl
      rw [e]
      exact add_mem (mem_inverseModule h1) (mem_inverseModule h2)
    · rw [LinearMap.sum_apply]
      refine sum_mem fun i _ => ?_
      by_cases hy : ∃ y, IsStep i x y
      · obtain ⟨y, hy⟩ := hy
        rw [h.shiftTwist_eq hy]
        exact mem_inverseModule (isPair_step hy)
      · rw [h.shiftTwist_eq_zero fun y hy' => hy ⟨y, hy'⟩]
        exact zero_mem _
    · rw [LinearMap.sum_apply]
      refine sum_mem fun i hi => ?_
      have key : ∀ (u : SliceAlgebra m k S) (v), (∀ w, u * w = w * u) → (∀ w, v * w = w * v) →
          twist u v (a.smulRight b) ∈ inverseModule m k S := fun u v hu hv => by
        have h1 : IsPair x (a ∘ₗ mulHom.flip v) (u * b) := by
          refine ⟨fun ξ => ?_, by rw [← mul_assoc, ← hu, mul_assoc, h.right]⟩
          show a (ξ * idempotent (complement x) * v) = a (ξ * v)
          rw [mul_assoc, ← hv, ← mul_assoc, h.left]
        have e : twist u v (a.smulRight b) = (a ∘ₗ mulHom.flip v).smulRight (u * b) :=
          LinearMap.ext fun ξ => mul_smul_slice _ _ _
        rw [e]
        exact mem_inverseModule h1
      unfold pointTwist
      split_ifs
      · exact key _ _ (genC_mul_comm i) (varU_mul_comm i hi)
      · exact key _ _ (varU_mul_comm i hi) (genC_mul_comm i)

/-! ### The cycles of the idempotents -/

open Classical in
/-- The coefficient of the idempotent of a state. -/
noncomputable def idempotentForm (S : Finset ℕ) (y : IdemState m k) :
    Module.Dual SliceField (SliceAlgebra m k S) :=
  extend fun p => if p = PureElement.idem y then 1 else 0

open Classical in
theorem idempotentForm_basisElem (y : IdemState m k) (p : PureElement m k S) :
    idempotentForm S y (basisElem p) = if p = PureElement.idem y then 1 else 0 :=
  extend_basisElem _ _

/-- An element of the algebra all of whose terms have positive weight at some point. -/
def IsPositive (v : SliceAlgebra m k S) : Prop :=
  ∀ (y : IdemState m k) (ξ : SliceAlgebra m k S), idempotentForm S y (ξ * v) = 0

theorem IsPositive.sum {ι : Type*} {s : Finset ι} {f : ι → SliceAlgebra m k S}
    (h : ∀ i ∈ s, IsPositive (f i)) : IsPositive (∑ i ∈ s, f i) := fun y ξ => by
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi y ξ

theorem isPositive_zero : IsPositive (0 : SliceAlgebra m k S) := fun y ξ => by
  rw [mul_zero, map_zero]

theorem isPositive_ofOption {o : Option (PureElement m k S)}
    (h : ∀ q ∈ o, ∃ t, q.totalWeight t ≠ 0) : IsPositive (ofOption o) := fun y ξ => by
  cases o with
  | none => exact isPositive_zero y ξ
  | some q =>
    obtain ⟨t, ht⟩ := h q rfl
    induction ξ using induction_linear with
    | zero => rw [zero_mul, map_zero]
    | add ξ η h1 h2 => rw [add_mul, map_add, h1, h2, add_zero]
    | single p r =>
      rw [smul_mul_slice, map_smul, show ofOption (some q) = basisElem q from rfl, mul_def,
        mulHom_basisElem]
      cases hm : PureElement.mul p q with
      | none => exact (congrArg (r • ·) (map_zero _)).trans (smul_zero r)
      | some u =>
        rw [show ofOption (some u) = basisElem u from rfl, idempotentForm_basisElem, if_neg,
          smul_zero]
        rintro rfl
        have := PureElement.totalWeight_mul hm t
        rw [(PureElement.idem_gradings y).2.2 t] at this
        omega

theorem isPositive_monomial {x y : IdemState m k} {W : ℕ → ℕ} {t : ℕ} (ht : W t ≠ 0) :
    IsPositive (monomial S x y W) := by
  refine isPositive_ofOption fun q hq => ⟨t, ?_⟩
  unfold PureElement.ofData at hq
  split_ifs at hq
  · cases hq
    simpa [PureElement.totalWeight] using ht
  · cases hq

theorem isPositive_generators (i : ℕ) : IsPositive (leftShift i : SliceAlgebra m k S) ∧
    IsPositive (rightShift i : SliceAlgebra m k S) ∧ IsPositive (varU i : SliceAlgebra m k S) ∧
      IsPositive (genC i : SliceAlgebra m k S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [leftShift_eq]
    refine IsPositive.sum fun u _ => IsPositive.sum fun v _ => ?_
    split_ifs
    exacts [isPositive_monomial (t := i) (by simp), isPositive_zero]
  · rw [rightShift_eq]
    refine IsPositive.sum fun u _ => IsPositive.sum fun v _ => ?_
    split_ifs
    exacts [isPositive_monomial (t := i) (by simp), isPositive_zero]
  · rw [varU_eq_sum]
    exact IsPositive.sum fun u _ => isPositive_monomial (t := i) (by simp)
  · rw [genC_eq_sum]
    refine IsPositive.sum fun u _ => isPositive_ofOption fun q hq => ⟨i, ?_⟩
    simp [PureElement.totalWeight, (PureElement.states_of_ofData hq).2.2]

theorem idempotentForm_differential (y : IdemState m k) (ξ : SliceAlgebra m k S) :
    idempotentForm S y (differential ξ) = 0 := by
  induction ξ using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add ξ η h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
  | single p r =>
    rw [map_smul, map_smul, differential_basisElem, map_sum, Finset.sum_eq_zero, smul_zero]
    intro j _
    rw [← one_mul (ofOption _)]
    refine isPositive_ofOption (fun q hq => ⟨j, ?_⟩) y 1
    unfold PureElement.deriv PureElement.ofData at hq
    split_ifs at hq <;> cases hq
    simp [PureElement.totalWeight, SlicePure.raise]

theorem isPair_idempotent (x : IdemState m k) :
    IsPair x (idempotentForm (Finset.Icc 1 m \ S) (complement x)) (idempotent x) := by
  classical
  constructor
  · intro ξ
    induction ξ using induction_linear with
    | zero => rw [zero_mul]
    | add ξ η h1 h2 => rw [add_mul, map_add, map_add, h1, h2]
    | single p r =>
      rw [smul_mul_slice, map_smul, map_smul]
      congr 1
      rw [idempotent, mul_def, mulHom_basisElem, mul_idem]
      split_ifs with h
      · rfl
      · rw [idempotentForm_basisElem, if_neg]
        · exact map_zero _
        · rintro rfl
          exact h rfl
  · rw [idempotent_eq, monomial_mul (isWeight_zero x) (isWeight_zero x)]

/-- The pair of complementary idempotents is a cycle. -/
theorem inverseDifferential_idempotent (x : IdemState m k) :
    inverseDifferential ((idempotentForm (Finset.Icc 1 m \ S) (complement x)).smulRight
      (idempotent x : SliceAlgebra m k S)) = 0 := by
  rw [inverseDifferential_eq]
  refine LinearMap.ext fun ξ => ?_
  have key : ∀ (u : SliceAlgebra m k S) (v), IsPositive v →
      twist u v ((idempotentForm (Finset.Icc 1 m \ S) (complement x)).smulRight
        (idempotent x)) ξ = 0 := fun u v hv => by
    rw [twist_apply, LinearMap.smulRight_apply, hv, zero_smul, mul_zero]
  have hd : differential (idempotent x : SliceAlgebra m k S) = 0 := by
    rw [idempotent_eq, differential_monomial]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, bothDifferentials_apply]
  rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, hd,
    idempotentForm_differential, smul_zero, zero_smul, zero_add, zero_add, Finset.sum_eq_zero,
    Finset.sum_eq_zero, add_zero]
  · rfl
  · intro i _
    unfold pointTwist
    split_ifs
    exacts [key _ _ (isPositive_generators i).2.2.1, key _ _ (isPositive_generators i).2.2.2]
  · intro i _
    rw [shiftTwist, LinearMap.add_apply, LinearMap.add_apply, key _ _ (isPositive_generators i).1,
      key _ _ (isPositive_generators i).2.1, add_zero]

end Published2.BorderedKnot
